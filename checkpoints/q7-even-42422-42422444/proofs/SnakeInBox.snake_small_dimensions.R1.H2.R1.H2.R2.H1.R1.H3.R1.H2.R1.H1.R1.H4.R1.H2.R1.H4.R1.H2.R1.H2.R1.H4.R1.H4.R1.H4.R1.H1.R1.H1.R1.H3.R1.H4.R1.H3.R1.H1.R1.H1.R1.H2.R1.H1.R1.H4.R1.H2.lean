import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s20246 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008911881727639604) (lf 90117) (lf 90117)) (node (lf 127555161342116) (lf 138001997496390) (lf 127555161342116) (lf 127555161342116)) (lf 53332690018385) (lf 3441009)) (node (node (lf 352267) (lf 963880284305670216) (lf 352267) (lf 352267)) (node (lf 12282388627) (lf 765696604417376282) (lf 12282388627) (lf 12282388627)) (lf 16175145161) (lf 963880280748900424)) (node (node (lf 1482905) (lf 1026943867054456922) (lf 1482905) (lf 1482905)) (node (lf 127007083520195) (lf 13556711498) (lf 127007083520195) (lf 127007083520195)) (lf 16577781943) (lf 8412679151501408124952)) (node (node (lf 123705863954585) (lf 1130500273828397082) (lf 123705863954585) (lf 123705863954585)) (lf 12396716473473078771728) (lf 3211559) (lf 8855446047466539712540))) (node (node (node (lf 1335431) (lf 98963160776756) (lf 1335431) (lf 1335431)) (node (lf 26941055082509) (lf 138004682096728) (lf 26941055082509) (lf 26941055082509)) (lf 15369789603) (lf 3408255)) (node (node (lf 1187979) (lf 126456722931802) (lf 1187979) (lf 1187979)) (node (lf 172626681348122) (lf 909815091028377632) (lf 172626681348122) (lf 172626681348122)) (lf 7584211051) (lf 126450683035659)) (node (node (lf 7895918115861830975622) (lf 9150612004428334268512) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 48933703852101) (lf 1044957172628963398) (lf 48933703852101) (lf 48933703852101)) (lf 2105533) (lf 8264916049926136627228)) (node (node (lf 8265006124671490523280) (lf 137999447425056) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 103367511432038939215151126) (lf 3522869) (lf 9150395803058917769260))) (node (node (node (lf 9463472261) (lf 125357211959396) (lf 9463472261) (lf 9463472261)) (node (lf 11879702699) (lf 15570370568) (lf 11879702699) (lf 11879702699)) (lf 61029808136231) (lf 1035913683047514123)) (node (node (lf 3288473613) (lf 963880278534307912) (lf 3288473613) (lf 3288473613)) (node (lf 5033746499) (lf 108862791794726) (lf 5033746499) (lf 5033746499)) (lf 132507192074417) (lf 7379472332187444281368)) (node (node (lf 6107127827) (lf 16845438984) (lf 6107127827) (lf 6107127827)) (lf 12175328513094792527882) (lf 3350935) (lf 963870386285101084)) (node (node (lf 11611185315) (lf 1130514568285077542) (lf 11611185315) (lf 11611185315)) (lf 66526426882121) (lf 3195211) (lf 8855337969871575646252))) (node (node (node (lf 1368199) (lf 117659958853718) (lf 1368199) (lf 1368199)) (node (lf 12953460909) (lf 111060070252556) (lf 12953460909) (lf 12953460909)) (lf 136904835916005) (lf 12886392843)) (node (node (lf 1812127763) (lf 8855473093253559795784) (lf 1812127763) (lf 1812127763)) (node (lf 15369543875) (lf 108863462883376) (lf 15369543875) (lf 15369543875)) (lf 2056419) (lf 900819991233363992)) (node (node (lf 12684861581) (lf 1130491477466808342) (lf 12684861581) (lf 12684861581)) (lf 5302214727) (lf 3244303) (lf 900805694495195164)) (node (node (lf 161635054706694) (lf 16845766704) (lf 161635054706694) (lf 161635054706694)) (lf 1826911) (lf 3375461) (lf 1035922479409578028)))) (node (node (node (node (lf 548871) (lf 7896107282434980642868) (lf 548871) (lf 548871)) (node (lf 127555161325704) (lf 1130534361642156102) (lf 127555161325704) (lf 127555161325704)) (lf 141302345490593) (lf 3391859)) (node (node (lf 1400971) (lf 109964048547912) (lf 1400971) (lf 1400971)) (node (lf 169328347856932) (lf 15570518042) (lf 169328347856932) (lf 169328347856932)) (lf 1630363545429098570) (lf 1035937874786959432)) (node (node (lf 1482885) (lf 1117015860944044122) (lf 1482885) (lf 1482885)) (node (lf 7896134315035445444742) (lf 15972810832) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 25233924214) (lf 83569997987864)) (node (node (lf 123705863938201) (lf 137999044706330) (lf 123705863938201) (lf 123705863938201)) (lf 1761491) (lf 3326247) (lf 9150611967044938924060))) (node (node (node (lf 1597579) (lf 8486511179185817124916) (lf 1597579) (lf 1597579)) (node (lf 97318390292645) (lf 7305586267904576503816) (lf 97318390292645) (lf 97318390292645)) (lf 1876069) (lf 810731499300257799)) (node (node (lf 1302667) (lf 1035953271506518116) (lf 1302667) (lf 1302667)) (node (lf 12685058221) (lf 127554086961184) (lf 12685058221) (lf 12685058221)) (lf 132507192058063) (lf 1035951066443415563)) (node (node (lf 1253401) (lf 1117015860944126048) (lf 1253401) (lf 1253401)) (node (lf 128106595147973) (lf 127558247759952) (lf 128106595147973) (lf 128106595147973)) (lf 210014640652382) (lf 819754098697338908)) (node (node (lf 11208532131) (lf 1130494776941264932) (lf 11208532131) (lf 11208532131)) (lf 135804653068487) (lf 3522875) (lf 1008906383632629804))) (node (node (node (lf 1155205) (lf 963880283634581576) (lf 1155205) (lf 1155205)) (node (lf 16040452267) (lf 1044943974328483848) (lf 16040452267) (lf 16040452267)) (lf 131407277777095) (lf 100067101990956)) (node (node (lf 5435957257) (lf 1026930672914874440) (lf 5435957257) (lf 5435957257)) (node (lf 15235326147) (lf 122056931524646) (lf 15235326147) (lf 15235326147)) (lf 1153054011731837104) (lf 9150359763266782461976)) (node (node (lf 86871888846986) (lf 137997836746760) (lf 86871888846986) (lf 86871888846986)) (lf 13624713357) (lf 3227913) (lf 100066027978780)) (node (node (lf 125905692565667) (lf 138004279902246) (lf 125905692565667) (lf 125905692565667)) (lf 53332287234073) (lf 3244369) (lf 1008900880974168108))) (node (node (node (lf 79791760533807327459983364) (lf 12214681690) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 132503030833297) (lf 999876089399148556) (lf 132503030833297) (lf 132503030833297)) (lf 132506789404873) (lf 109963377180683)) (node (node (lf 1728659) (lf 1026938369496268886) (lf 1728659) (lf 1728659)) (node (lf 125907571875973) (lf 108864805060676) (lf 125907571875973) (lf 125907571875973)) (lf 1859763) (lf 1026920780799967256)) (node (node (lf 14966595743) (lf 16845553686) (lf 14966595743) (lf 14966595743)) (lf 7449731143) (lf 3162391) (lf 8265105201110486532124)) (node (node (lf 15503646887) (lf 138000521166896) (lf 15503646887) (lf 15503646887)) (lf 6376087639) (lf 3539301) (lf 105565331554356)))) (node (node (node (node (lf 286739) (lf 8855337974269622157364) (lf 286739) (lf 286739)) (node (lf 783720904639398026) (lf 138004280197194) (lf 783720904639398026) (lf 783720904639398026)) (lf 140752589668512) (lf 3424633)) (node (node (lf 9887580933094851559428) (lf 1008923977160851542) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 103366241173668) (lf 999883785980543002) (lf 103366241173668) (lf 103366241173668)) (lf 16175177957) (lf 117653784674315)) (node (node (lf 10256777027746147745798) (lf 126450951569498) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 8486466157489704943750) (lf 15571075166) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 140754200477928) (lf 9150593950447406153752)) (node (node (lf 123705863905425) (lf 1130494776672829472) (lf 123705863905425) (lf 123705863905425)) (lf 1728709) (lf 3522861) (lf 1116978477548781596))) (node (node (node (lf 7158066364012550996100) (lf 8855464075059188760628) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915460010125) (lf 87970057289736) (lf 103915460010125) (lf 103915460010125)) (lf 1603336999258325028) (lf 900803497686532120)) (node (node (lf 1695879) (lf 1080990367291932774) (lf 1695879) (lf 1695879)) (node (lf 140750441906352) (lf 96768029491236) (lf 140750441906352) (lf 140750441906352)) (lf 1080995317645164718) (lf 136347495776267)) (node (node (lf 48930482233353) (lf 1080989262411546724) (lf 48930482233353) (lf 48930482233353)) (node (lf 127556839325892) (lf 1071984269562069086) (lf 127556839325892) (lf 127556839325892)) (lf 17248952545) (lf 810733700873879580)) (node (node (lf 11476983971) (lf 1130525563267301412) (lf 11476983971) (lf 11476983971)) (lf 999917328870719638) (lf 3195205) (lf 1116992774689718316))) (node (node (node (lf 1613957) (lf 1035937877672640584) (lf 1613957) (lf 1613957)) (node (lf 1369155862660481040) (lf 127552476282888) (lf 1369155862660481040) (lf 1369155862660481040)) (lf 131407143297191) (lf 105565196288011)) (node (node (lf 9731940489) (lf 1008916274808094792) (lf 9731940489) (lf 9731940489)) (node (lf 14161633475) (lf 96768432144426) (lf 14161633475) (lf 14161633475)) (lf 974899) (lf 7896017195049270280216)) (node (node (lf 18143888236557) (lf 1130491476795719692) (lf 18143888236557) (lf 18143888236557)) (lf 15839346828) (lf 3178765) (lf 963875883843239964)) (node (node (lf 12148056197) (lf 1130511270018580522) (lf 12148056197) (lf 12148056197)) (lf 6376087627) (lf 3408215) (lf 1116987273641672748))) (node (node (node (lf 13490004101) (lf 1035951071812173920) (lf 13490004101) (lf 13490004101)) (node (lf 132504104607889) (lf 15570485270) (lf 132504104607889) (lf 132504104607889)) (lf 15638257865) (lf 109964048269319)) (node (node (lf 12013756563) (lf 8412724221582542372950) (lf 12013756563) (lf 12013756563)) (node (lf 15369543813) (lf 15570862148) (lf 15369543813) (lf 15369543813)) (lf 8121147495) (lf 7896107267041817853976)) (node (node (lf 999887088878043286) (lf 137998776336406) (lf 999887088878043286) (lf 999887088878043286)) (lf 16040714443) (lf 3326231) (lf 1008892084881145884)) (node (node (lf 15637733541) (lf 16845979722) (lf 15637733541) (lf 15637733541)) (lf 1008928926440472734) (lf 3359083) (lf 1008906384169500724)))) (node (node (node (node (lf 1138821) (lf 8855401024664405458996) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 16846225488) (lf 1417261) (lf 1417261)) (lf 7181475939) (lf 3219847)) (node (node (lf 11610988677) (lf 1080981571198910550) (lf 11610988677) (lf 11610988677)) (node (lf 1107986125593821334) (lf 108862389141536) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 15906676909) (lf 123151745499147)) (node (node (lf 118209782161559) (lf 136347495776346) (lf 118209782161559) (lf 118209782161559)) (node (lf 40136939708425) (lf 999907975236288582) (lf 40136939708425) (lf 40136939708425)) (lf 2105595) (lf 9150666008041444212760)) (node (node (lf 8264866511433774596240) (lf 1130511269347491872) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 52232775720983) (lf 3375413) (lf 810742496966901804))) (node (node (node (lf 4630585349) (lf 109964049170504) (lf 4630585349) (lf 4630585349)) (node (lf 8707655931444491223180) (lf 111059801817096) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1062977070778040484) (lf 1116976279800709144)) (node (node (lf 7600842271574581133446) (lf 963880277460566088) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1153027620096835744) (lf 15570599972) (lf 1153027620096835744) (lf 1153027620096835744)) (lf 1974385) (lf 7895909108658213191704)) (node (node (lf 10805780617) (lf 1130485978969063432) (lf 10805780617) (lf 10805780617)) (lf 127556839325832) (lf 3187075) (lf 8855247889082935050268)) (node (node (lf 15235113123) (lf 1130500274633703462) (lf 15235113123) (lf 15235113123)) (lf 9076798001593970114710) (lf 3227975) (lf 900814489514475564))) (node (node (node (lf 319495) (lf 117659958722646) (lf 319495) (lf 319495)) (node (lf 106114751783085) (lf 91268860657676) (lf 106114751783085) (lf 106114751783085)) (lf 9076843046387410583718) (lf 1008905281906409524)) (node (node (lf 11879456905) (lf 1026930673317609544) (lf 11879456905) (lf 11879456905)) (node (lf 13490495683) (lf 15570649130) (lf 13490495683) (lf 13490495683)) (lf 2056439) (lf 8486313005409049673752)) (node (node (lf 88521223397517) (lf 1130514566540247052) (lf 88521223397517) (lf 88521223397517)) (lf 5436465227) (lf 3293453) (lf 1116998271174115356)) (node (node (lf 8412526040113556504708) (lf 138000118513706) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 794715) (lf 3342681) (lf 8855446056262632734764))) (node (node (node (lf 7379382255801213173892) (lf 125356540248164) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12282405043) (lf 720660608143589402) (lf 12282405043) (lf 12282405043)) (lf 16712016101) (lf 126456722931723)) (node (node (lf 1286291) (lf 9150593984532266614870) (lf 1286291) (lf 1286291)) (node (lf 98530627489893313900199942) (lf 13288276038) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16712130791) (lf 8855337958876459368472)) (node (node (lf 10625756950164750401552) (lf 1130491477735243802) (lf 10625756950164750401552) (lf 10625756950164750401552)) (lf 1071978770998051014) (lf 3244321) (lf 1116978477548650524)) (node (node (lf 11879620745) (lf 16846274670) (lf 11879620745) (lf 11879620745)) (lf 122609909481630) (lf 3539307) (lf 1116992775226589236))))) (node (node (node (node (node (lf 155653) (lf 1026926280237154356) (lf 155653) (lf 155653)) (node (lf 1044931881714614408) (lf 138001997561926) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 53332690018337) (lf 3457393)) (node (node (lf 614411) (lf 1008916280579457096) (lf 614411) (lf 614411)) (node (lf 819754100241744018) (lf 108861986488346) (lf 819754100241744018) (lf 819754100241744018)) (lf 16712016073) (lf 1008916274136809479)) (node (node (lf 12147990661) (lf 1035951066443415642) (lf 12147990661) (lf 12147990661)) (node (lf 127008023060679) (lf 15570911306) (lf 127008023060679) (lf 127008023060679)) (lf 16577650871) (lf 963853890255241240)) (node (node (lf 123708011454623) (lf 16845586458) (lf 123708011454623) (lf 123708011454623)) (lf 101553901350691461298454544) (lf 3227943) (lf 9150593952646429409308))) (node (node (node (lf 1597575) (lf 1080962874132348980) (lf 1597575) (lf 1597575)) (node (lf 1351106279510458404) (lf 138004280361054) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 15504007363) (lf 3441023)) (node (node (lf 1302673) (lf 131954281152602) (lf 1302673) (lf 1302673)) (node (lf 12953559221) (lf 999887084515360800) (lf 12953559221) (lf 12953559221)) (lf 7584211047) (lf 9329000538)) (node (node (lf 7896026202252887867526) (lf 1035951066711900256) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 44535120437257) (lf 1071984267951456326) (lf 44535120437257) (lf 44535120437257)) (lf 1941693) (lf 774704904928591900)) (node (node (lf 1335331) (lf 1130525562998865952) (lf 1335331) (lf 1335331)) (lf 122609976631495) (lf 3359035) (lf 105565331488812))) (node (node (node (lf 1122437) (lf 126456723587174) (lf 1122437) (lf 1122437)) (node (lf 11879702695) (lf 882780299124572168) (lf 11879702695) (lf 11879702695)) (lf 13208400242012121219142) (lf 1116978477548142603)) (node (node (lf 5435957261) (lf 8855401035659521736776) (lf 5435957261) (lf 5435957261)) (node (lf 13356277955) (lf 111061815083046) (lf 13356277955) (lf 13356277955)) (lf 1153054011731837160) (lf 7895981166252251250712)) (node (node (lf 10404368996933625331722) (lf 1130511267736879112) (lf 10404368996933625331722) (lf 10404368996933625331722)) (lf 12175328519692063694858) (lf 3482023) (lf 100066027847708)) (node (node (lf 12148056227) (lf 137999850012710) (lf 12148056227) (lf 12148056227)) (lf 48934106505241) (lf 3244363) (lf 8265105209906579554348))) (node (node (node (lf 1630343) (lf 123157516910682) (lf 1630343) (lf 1630343)) (node (lf 11879686289) (lf 9395896332) (lf 11879686289) (lf 11879686289)) (lf 128108608659657) (lf 12886392971)) (node (node (lf 1237139) (lf 1080973869248757832) (lf 1237139) (lf 1237139)) (node (lf 1646789) (lf 11811815472) (lf 1646789) (lf 1646789)) (lf 2056403) (lf 963870386016665624)) (node (node (lf 846764701413228684) (lf 1130494776001740822) (lf 846764701413228684) (lf 846764701413228684)) (lf 6375989323) (lf 3260687) (lf 8855337961075482624028)) (node (node (lf 12282290339) (lf 1130512369932877872) (lf 12282290339) (lf 12282290339)) (lf 53332690034775) (lf 3391845) (lf 8855473077860397006892)))) (node (node (node (node (lf 155659) (lf 900818887560986676) (lf 155659) (lf 155659)) (node (lf 1400875) (lf 138002265931850) (lf 1400875) (lf 1400875)) (lf 17181712606) (lf 3252619)) (node (node (lf 1663115) (lf 1080973874617516104) (lf 1663115) (lf 1663115)) (node (lf 20669964324) (lf 909811792493494298) (lf 20669964324) (lf 20669964324)) (lf 1630363545429098538) (lf 1080973871060746312)) (node (node (lf 810733705035399300) (lf 125351439925338) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 8486430125394151096454) (lf 14898937944) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 206716307161176) (lf 1080947480969560088)) (node (node (lf 106113677893777) (lf 1130525562596212762) (lf 106113677893777) (lf 106113677893777)) (lf 1728707) (lf 3195179) (lf 1035913683316555804))) (node (node (node (lf 1335443) (lf 1008905279691817012) (lf 1335443) (lf 1335443)) (node (lf 97318390292621) (lf 5903651732698609958920) (lf 97318390292621) (lf 97318390292621)) (lf 55531981545509) (lf 810731499300257803)) (node (node (lf 1433739) (lf 125357211336804) (lf 1433739) (lf 1433739)) (node (lf 12685058205) (lf 1044957170078826528) (lf 12685058205) (lf 12685058205)) (lf 132507192058031) (lf 1117015860944044043)) (node (node (lf 18143619768329) (lf 9150666047623862812768) (lf 18143619768329) (lf 18143619768329)) (node (lf 110514274869385) (lf 127558247759960) (lf 110514274869385) (lf 110514274869385)) (lf 17249018097) (lf 864790094971043868)) (node (node (lf 11476967587) (lf 1130496975964553252) (lf 11476967587) (lf 11476967587)) (lf 122609976533143) (lf 3350935) (lf 1035927981396901932))) (node (node (node (lf 11074117765) (lf 109963377328200) (lf 11074117765) (lf 11074117765)) (node (lf 16040452263) (lf 909801897425715208) (lf 16040452263) (lf 16040452263)) (lf 131407277777063) (lf 94564040146951)) (node (node (lf 3288604689) (lf 109958277054536) (lf 3288604689) (lf 3288604689)) (node (lf 13624729795) (lf 15570616358) (lf 13624729795) (lf 13624729795)) (lf 1153054011731804336) (lf 819754098428903448)) (node (node (lf 85772310036618) (lf 137997836812296) (lf 85772310036618) (lf 85772310036618)) (lf 15906414733) (lf 3260681) (lf 1080963976596946972)) (node (node (lf 12148121765) (lf 1130534359494672422) (lf 12148121765) (lf 12148121765)) (lf 66526963769369) (lf 3260753) (lf 1026915279752085548))) (node (node (node (lf 9740205138888510980100) (lf 131953610063962) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12953460881) (lf 87970996813846) (lf 12953460881) (lf 12953460881)) (lf 16175145191) (lf 12214952026)) (node (node (lf 10403111059) (lf 117654858448982) (lf 10403111059) (lf 10403111059)) (node (lf 1876165) (lf 13153992772) (lf 1876165) (lf 1876165)) (lf 1728691) (lf 100065759543320)) (node (node (lf 10671579287) (lf 1130512368188047382) (lf 10671579287) (lf 10671579287)) (lf 7449862223) (lf 3227927) (lf 8412679153700431380508)) (node (node (lf 8486322024707295297670) (lf 1130525564072607792) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 12913153249393756520526) (lf 3359079) (lf 900819993112412212)))) (node (node (node (node (lf 548883) (lf 963869282344288308) (lf 548883) (lf 548883)) (node (lf 95669055742090) (lf 1130534361910591562) (lf 95669055742090) (lf 95669055742090)) (lf 17181712544) (lf 3449251)) (node (node (lf 9887652990688889487364) (lf 1026938375670366294) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 100617260679318) (lf 1071984264998666266) (lf 100617260679318) (lf 100617260679318)) (lf 1974509) (lf 1008923970718318603)) (node (node (lf 1252047977019793414) (lf 1080990361923141722) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 1646665) (lf 130856782774366) (lf 1646665) (lf 1646665)) (lf 17181909238) (lf 8855464059666025971736)) (node (node (lf 123708011454617) (lf 1130496975696117792) (lf 123708011454617) (lf 123708011454617)) (lf 1720516) (lf 3178801) (lf 9150666010240467468316))) (node (node (node (lf 1089541) (lf 8855473082258443518004) (lf 1089541) (lf 1089541)) (node (lf 130303739076749) (lf 91268592222216) (lf 130303739076749) (lf 130303739076749)) (lf 195719848296484) (lf 963853892469833752)) (node (node (lf 1433759) (lf 1117019164310962278) (lf 1433759) (lf 1433759)) (node (lf 140750441906336) (lf 108862657576996) (lf 140750441906336) (lf 140750441906336)) (lf 131957436039342) (lf 1117024657037197323)) (node (node (lf 10805780631) (lf 1117019159479009382) (lf 10805780631) (lf 10805780631)) (lf 110514207752328) (lf 17248952513) (lf 8264952078723155656732)) (node (node (lf 12013854883) (lf 138004279885860) (lf 12013854883) (lf 12013854883)) (lf 1108007568553951382) (lf 3227973) (lf 900825490133680172))) (node (node (node (lf 13221798021) (lf 109963377459272) (lf 13221798021) (lf 13221798021)) (node (lf 1369155862660481040) (lf 999873890375893000) (lf 1369155862660481040) (lf 1369155862660481040)) (lf 135805189808295) (lf 900818886352863239)) (node (node (lf 10805715085) (lf 8855446071655795523656) (lf 10805715085) (lf 10805715085)) (node (lf 15235375299) (lf 111062083518506) (lf 15235375299) (lf 15235375299)) (lf 811059) (lf 810731501850624024)) (node (node (lf 1946378253) (lf 1130494775330652172) (lf 1946378253) (lf 1946378253)) (lf 129755929673868) (lf 3195149) (lf 105563585986588)) (node (node (lf 15369412773) (lf 1130512369530224682) (lf 15369412773) (lf 15369412773)) (lf 6376087579) (lf 3178841) (lf 8412724198492798189612))) (node (node (node (lf 110511187435657) (lf 123157516992608) (lf 110511187435657) (lf 110511187435657)) (node (lf 8855301943827497320592) (lf 1044943975268007958) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 136905372803301) (lf 109964048785480)) (node (node (lf 14161240211) (lf 8486511197877514797142) (lf 14161240211) (lf 14161240211)) (node (lf 1630279) (lf 130855037943876) (lf 1630279) (lf 1630279)) (lf 8121147479) (lf 900803494398197784)) (node (node (lf 1318945) (lf 1130525562327777302) (lf 1318945) (lf 1318945)) (lf 14966972615) (lf 3195163) (lf 1026906483659063324)) (node (node (lf 11879637129) (lf 2056272) (lf 11879637129) (lf 11879637129)) (lf 123160269340830) (lf 3391851) (lf 1026920782679015476)))) (node (node (node (node (lf 1204357) (lf 1008905279020679220) (lf 1204357) (lf 1204357)) (node (lf 26941055131685) (lf 138004682096720) (lf 26941055131685) (lf 26941055131685)) (lf 7181492323) (lf 3416479)) (node (node (lf 11611119757) (lf 1117010368217940054) (lf 11611119757) (lf 11611119757)) (node (lf 135252212498582) (lf 10738073632) (lf 135252212498582) (lf 135252212498582)) (lf 1941677) (lf 125351037190151)) (node (node (lf 118209782145171) (lf 1117024657037197402) (lf 118209782145171) (lf 118209782145171)) (node (lf 48933703852103) (lf 127556637032518) (lf 48933703852103) (lf 48933703852103)) (lf 2056429) (lf 819749700650762268)) (node (node (lf 8265006124671624773784) (lf 1130512368859136032) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 48934106488855) (lf 3391797) (lf 8264952087519248678956))) (node (node (node (lf 2483134469) (lf 117660630564950) (lf 2483134469) (lf 2483134469)) (node (lf 8707709976289488486540) (lf 9127460872) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1062975421309026468) (lf 100066028249116)) (node (node (lf 1187857) (lf 8265105225299742343240) (lf 1187857) (lf 1187857)) (node (lf 1597507) (lf 93469628776486) (lf 1597507) (lf 1597507)) (lf 62129856716849) (lf 702645111867277336)) (node (node (lf 87971199107208) (lf 1130488177992351752) (lf 87971199107208) (lf 87971199107208)) (lf 127556839309448) (lf 3195139) (lf 9150395794262824747036)) (node (node (lf 8338730055520019054755) (lf 16845684774) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 53332287348809) (lf 3260743) (lf 8265042159511796252716))) (node (node (node (lf 581639) (lf 1008923976489762902) (lf 581639) (lf 581639)) (node (lf 12953460911) (lf 93467883945996) (lf 12953460911) (lf 12953460911)) (lf 9076870068535266164902) (lf 1026919677798285323)) (node (node (lf 11879587985) (lf 8855464086054305038408) (lf 11879587985) (lf 11879587985)) (node (lf 125907571876035) (lf 999892582073499690) (lf 125907571876035) (lf 125907571876035)) (lf 2023651) (lf 8855247886883911794712)) (node (node (lf 10537361549) (lf 137998105182220) (lf 10537361549) (lf 10537361549)) (lf 5436465223) (lf 3326221) (lf 7896107269240841109532)) (node (node (lf 1368103) (lf 1130525563669954602) (lf 1368103) (lf 1368103)) (lf 745501) (lf 3178845) (lf 9150593961442522431532))) (node (node (node (lf 1138699) (lf 1080989267109216356) (lf 1138699) (lf 1138699)) (node (lf 12148170915) (lf 720660608680460314) (lf 12148170915) (lf 12148170915)) (lf 15638241481) (lf 136352327884920)) (node (node (lf 1482899) (lf 8486529212276024311894) (lf 1482899) (lf 1482899)) (node (lf 98531217785703672605851654) (lf 122059079008326) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16712130775) (lf 9150485864056349065240)) (node (node (lf 1297089471455658000) (lf 1130493676758532122) (lf 1297089471455658000) (lf 1297089471455658000)) (lf 62128917192777) (lf 3277089) (lf 8412724189696705167388)) (node (node (lf 15637717129) (lf 1130525565414785092) (lf 15637717129) (lf 15637717129)) (lf 1843297) (lf 3285391) (lf 900825490670551092))))) (node (node (node (node (node (lf 286725) (lf 105565196730420) (lf 286725) (lf 286725)) (node (lf 127554490237064) (lf 1130525565549002822) (lf 127554490237064) (lf 127554490237064)) (lf 53332689952801) (lf 3482023)) (node (node (lf 1155211) (lf 1026930679088971848) (lf 1155211) (lf 1155211)) (node (lf 169328347856932) (lf 111061009776666) (lf 169328347856932) (lf 169328347856932)) (lf 9150666052579048063176) (lf 1008916274136809483)) (node (node (lf 1286277) (lf 123152416637018) (lf 1286277) (lf 1286277)) (node (lf 127008023044291) (lf 720976) (lf 127008023044291) (lf 127008023044291)) (lf 2039929) (lf 9150548914451132366872)) (node (node (lf 88521223381137) (lf 1130512368456482842) (lf 88521223381137) (lf 88521223381137)) (lf 1728595) (lf 3260711) (lf 1026906484061798428))) (node (node (node (lf 1204363) (lf 1116991671688183860) (lf 1204363) (lf 1204363)) (node (lf 1351106279510458380) (lf 1130534363252768862) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 15504007331) (lf 3473791)) (node (node (lf 1433745) (lf 136352327729242) (lf 1433745) (lf 1433745)) (node (lf 12953559213) (lf 127554086895648) (lf 12953559213) (lf 12953559213)) (lf 7449960551) (lf 136347495645195)) (node (node (lf 7896026205551489900678) (lf 9150621011627589025888) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 48933166948361) (lf 122052099637328) (lf 48933166948361) (lf 48933166948361)) (lf 140754267504828) (lf 8855211860285916020764)) (node (node (lf 2617548835) (lf 138004279853088) (lf 2617548835) (lf 2617548835)) (lf 122609976631447) (lf 3391803) (lf 900819992575541292))) (node (node (node (lf 11074084997) (lf 12886392938) (lf 11074084997) (lf 11074084997)) (node (lf 16040468655) (lf 882780299661443080) (lf 16040468655) (lf 16040468655)) (lf 13208400242012121219110) (lf 1116978478823964700)) (node (node (lf 2214731785) (lf 9150548940839411433544) (lf 2214731785) (lf 2214731785)) (node (lf 13624713411) (lf 11140726822) (lf 13624713411) (lf 13624713411)) (lf 9445818464107210014896) (lf 8264916047727113371672)) (node (node (lf 711654513434574986) (lf 1130512367248523272) (lf 711654513434574986) (lf 711654513434574986)) (lf 99740291233317385788735498) (lf 3178761) (lf 1008906382558887964)) (node (node (lf 15369281699) (lf 137999850078246) (lf 15369281699) (lf 15369281699)) (lf 66526426882073) (lf 3178833) (lf 8412679162496524402732))) (node (node (node (lf 1122313) (lf 125356540199002) (lf 1122313) (lf 1122313)) (node (lf 16174686381) (lf 9395961868) (lf 16174686381) (lf 16174686381)) (lf 15638257893) (lf 109963377180679)) (node (node (lf 1269907) (lf 9150666034429723279432) (lf 1269907) (lf 1269907)) (node (lf 15369576645) (lf 11811881008) (lf 15369576645) (lf 15369576645)) (lf 2056371) (lf 100065759412248)) (node (node (lf 10805829787) (lf 1130496975025029142) (lf 10805829787) (lf 10805829787)) (lf 7449731147) (lf 3293455) (lf 9150485866255372320796)) (node (node (lf 15503515811) (lf 1130514568956166192) (lf 15503515811) (lf 15503515811)) (lf 6510338139) (lf 3424613) (lf 1080958476085968940)))) (node (node (node (node (lf 286731) (lf 8265042163909842763828) (lf 286731) (lf 286731)) (node (lf 7181017131) (lf 138002265997386) (lf 7181017131) (lf 7181017131)) (lf 15101313184) (lf 3375481)) (node (node (lf 1155085) (lf 1117002671636545608) (lf 1155085) (lf 1155085)) (node (lf 12148170917) (lf 84668301574170) (lf 12148170917) (lf 12148170917)) (lf 1630363545428901930) (lf 1117002668079775816)) (node (node (lf 1237015) (lf 1080989262411497562) (lf 1237015) (lf 1237015)) (node (lf 8486466154191170060422) (lf 1900632) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 25233924184) (lf 1116976278525394968)) (node (node (lf 123705863938193) (lf 138004279803930) (lf 123705863938193) (lf 123705863938193)) (lf 1728659) (lf 3375405) (lf 9150620974244193681436))) (node (node (node (lf 1597587) (lf 8855446060660679245876) (lf 1597587) (lf 1597587)) (node (lf 95119232770189) (lf 84671522357256) (lf 95119232770189) (lf 95119232770189)) (lf 195719848542276) (lf 810731505138958360)) (node (node (lf 1695883) (lf 1117018064799334500) (lf 1695883) (lf 1695883)) (node (lf 12684992669) (lf 91270471270436) (lf 12684992669) (lf 12684992669)) (lf 131957436235982) (lf 1117015862219309152)) (node (node (lf 48930482233367) (lf 1035953265735155812) (lf 48930482233367) (lf 48930482233367)) (node (lf 128106595147913) (lf 1071978764487606360) (lf 128106595147913) (lf 128106595147913)) (lf 17249018081) (lf 7379508363183486566428)) (node (node (lf 12013838499) (lf 1130500274499485732) (lf 12013838499) (lf 12013838499)) (lf 135804653068439) (lf 3547567) (lf 100067101720620))) (node (node (node (lf 13221601413) (lf 1008916279908368456) (lf 13221601413) (lf 13221601413)) (node (lf 1450033) (lf 74772696924168) (lf 1450033) (lf 1450033)) (lf 135805324288199) (lf 1116987273641295883)) (node (node (lf 5436088337) (lf 1117002666804461640) (lf 5436088337) (lf 5436088337)) (node (lf 14161600707) (lf 130853024677926) (lf 14161600707) (lf 14161600707)) (lf 1153054011597586608) (lf 864790094702608408)) (node (node (lf 86871821664394) (lf 1130485979237498892) (lf 86871821664394) (lf 86871821664394)) (lf 15839346884) (lf 3293449) (lf 1116992773615976476)) (node (node (lf 11611185285) (lf 1130500274902138922) (lf 11611185285) (lf 11611185285)) (lf 66526426767385) (lf 3342673) (lf 94565114265644))) (node (node (node (lf 9740205143287027277830) (lf 136351656640602) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 16174817457) (lf 91269531746326) (lf 16174817457) (lf 16174817457)) (lf 136904835915977) (lf 123157517262944)) (node (node (lf 12013723795) (lf 1080981565830021206) (lf 12013723795) (lf 12013723795)) (node (lf 1613957) (lf 13154058308) (lf 1613957) (lf 1613957)) (lf 1126035161941164210) (lf 900825488791502872)) (node (node (lf 14966579355) (lf 1130514567211335702) (lf 14966579355) (lf 14966579355)) (lf 13893198023) (lf 3277079) (lf 963856089278496796)) (node (node (lf 11879637157) (lf 138004279984176) (lf 11879637157) (lf 11879637157)) (lf 123710025162911) (lf 3424615) (lf 963870387895713844)))) (node (node (node (node (lf 548899) (lf 8265105214304626065460) (lf 548899) (lf 548899)) (node (lf 94569476931722) (lf 16845045840) (lf 94569476931722) (lf 94569476931722)) (lf 1859683) (lf 3473785)) (node (node (lf 95118293082253) (lf 1035945574925123670) (lf 95118293082253) (lf 95118293082253)) (node (lf 135252212596902) (lf 91270202834976) (lf 135252212596902) (lf 135252212596902)) (lf 16175177901) (lf 1117010364661170262)) (node (node (lf 1252047976952643590) (lf 1117019159478976602) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 44535120453701) (lf 15973810286) (lf 44535120453701) (lf 44535120453701)) (lf 16712122600) (lf 9150611964845915668504)) (node (node (lf 123708011454609) (lf 1130500274231050272) (lf 123708011454609) (lf 123708011454609)) (lf 1761367) (lf 3244337) (lf 819754099771080748))) (node (node (node (lf 872488965) (lf 1116991671688314932) (lf 872488965) (lf 872488965)) (node (lf 6936768500368374268044) (lf 107761266884616) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 128108474179749) (lf 83568923705351)) (node (node (lf 1695903) (lf 131954281152618) (lf 1695903) (lf 1695903)) (node (lf 1153027620096835744) (lf 11006509092) (lf 1153027620096835744) (lf 1153027620096835744)) (lf 1080995317645164718) (lf 6641530511643681980440)) (node (node (lf 10268893321) (lf 9150666050922397696102) (lf 10268893321) (lf 10268893321)) (lf 1044945627757707400) (lf 17248821441) (lf 8486313007608072929308)) (node (node (lf 15235080355) (lf 1130534359360454692) (lf 15235080355) (lf 15235080355)) (lf 1108003719927611542) (lf 3162439) (lf 963875884916981804))) (node (node (node (lf 73735) (lf 1080973873946427464) (lf 73735) (lf 73735)) (node (lf 167133284016144) (lf 127552476348424) (lf 167133284016144) (lf 167133284016144)) (lf 9076870068535266394278) (lf 98962086723595)) (node (node (lf 11879456909) (lf 9150593976835685220424) (lf 11879456909) (lf 11879456909)) (node (lf 1613893) (lf 11409162282) (lf 1613893) (lf 1613893)) (lf 679987) (lf 8264952076524132401176)) (node (node (lf 1279039888305635340) (lf 1130496974353940492) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 15839297676) (lf 3244301) (lf 1008911880117026844)) (node (node (lf 15369281669) (lf 1130514568553513002) (lf 15369281669) (lf 15369281669)) (lf 6107521051) (lf 3227993) (lf 8486511174787770613804))) (node (node (node (lf 13490069641) (lf 1117015865104990304) (lf 13490069641) (lf 13490069641)) (node (lf 1466419) (lf 999881586957287446) (lf 1466419) (lf 1466419)) (lf 16175145189) (lf 117660630212694)) (node (node (lf 1253523) (lf 1008923971389489238) (lf 1253523) (lf 1253523)) (node (lf 56630687899719) (lf 111063962566726) (lf 56630687899719) (lf 56630687899719)) (lf 974951) (lf 8265042148516679974936)) (node (node (lf 53328528777241) (lf 138004279771158) (lf 53328528777241) (lf 53328528777241)) (lf 16040714439) (lf 3440925) (lf 85769021243420)) (node (node (lf 15637815463) (lf 16846143582) (lf 15637815463) (lf 15637815463)) (lf 123160269275294) (lf 3441003) (lf 1035927981933772852)))) (node (node (node (node (lf 1335429) (lf 1026919677798596660) (lf 1335429) (lf 1335429)) (node (lf 26941055131661) (lf 138003608223832) (lf 26941055131661) (lf 26941055131661)) (lf 15504023779) (lf 3359103)) (node (node (lf 6346382602072256233604) (lf 123158187999322) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1107986125593821334) (lf 10738139168) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1957999) (lf 125351037190155)) (node (node (lf 118209782210711) (lf 8486529217773582450784) (lf 118209782210711) (lf 118209782210711)) (node (lf 44535120453641) (lf 999907975236354118) (lf 44535120453641) (lf 44535120453641)) (lf 2056381) (lf 864785696924467228)) (node (node (lf 8265006124671624773776) (lf 1130514567882424352) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 52232641372183) (lf 3424565) (lf 8486313016404165951532))) (node (node (node (lf 4630618117) (lf 12886392922) (lf 4630618117) (lf 4630618117)) (node (lf 8707709974640019669132) (lf 9127526408) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1062977070777794724) (lf 85771235835932)) (node (node (lf 1140957193) (lf 8412679177889687191624) (lf 1140957193) (lf 1140957193)) (node (lf 4765294659) (lf 96768163708966) (lf 4765294659) (lf 4765294659)) (lf 202317723713616) (lf 9150287705672744402968)) (node (node (lf 1269787) (lf 1130491476527284232) (lf 1269787) (lf 1269787)) (lf 1663051) (lf 3252619) (lf 105565331357724)) (node (node (lf 1351717) (lf 1130511269750145062) (lf 1351717) (lf 1351717)) (lf 66526963769431) (lf 3342663) (lf 8412616112101741101100))) (node (node (node (lf 1122439) (lf 1026938374999277654) (lf 1122439) (lf 1122439)) (node (lf 16174686383) (lf 96766418878476) (lf 16174686383) (lf 16174686383)) (lf 9076870067985174806694) (lf 1035926877187244043)) (node (node (lf 792721505079361672) (lf 9150611991234194735176) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1614019) (lf 999892582073565226) (lf 1614019) (lf 1614019)) (lf 2023635) (lf 9150395792063801491480)) (node (node (lf 10805813389) (lf 1130534357749841932) (lf 10805813389) (lf 10805813389)) (lf 6376005711) (lf 3162383) (lf 900805693421453340)) (node (node (lf 161630826807302) (lf 138004279935018) (lf 161630826807302) (lf 161630826807302)) (lf 794653) (lf 3277151) (lf 1026915280154820652))) (node (node (node (lf 106507) (lf 1117018064128245860) (lf 106507) (lf 106507)) (node (lf 12148170899) (lf 91269800181786) (lf 12148170899) (lf 12148170899)) (lf 136905372803273) (lf 963880277192015879)) (node (node (lf 1286297) (lf 8855464093750886432854) (lf 1286297) (lf 1286297)) (node (lf 98531217821735768226848774) (lf 15570878534) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 16712130743) (lf 963853889181499416)) (node (node (lf 1297089471455625232) (lf 1130494776270176282) (lf 1297089471455625232) (lf 1297089471455625232)) (lf 12396644407632502259728) (lf 3326241) (lf 8486511165991677591580)) (node (node (lf 15637815433) (lf 1130534361507938372) (lf 15637815433) (lf 15637815433)) (lf 6510338137) (lf 3375473) (lf 963875885453852724))))) (node (node (node (node (node (lf 548869) (lf 1116998272784728116) (lf 548869) (lf 548869)) (node (lf 127555161342088) (lf 138004280164422) (lf 127555161342088) (lf 127555161342088)) (lf 53332287299617) (lf 3359091)) (node (node (lf 1269899) (lf 1035937878343729224) (lf 1269899) (lf 1269899)) (node (lf 20669964338) (lf 10335485978) (lf 20669964338) (lf 20669964338)) (lf 61030076604459) (lf 1026930675532202056)) (node (node (lf 1482909) (lf 1080987063388209242) (lf 1482909) (lf 1482909)) (node (lf 127008023109831) (lf 1900624) (lf 127008023109831) (lf 127008023109831)) (lf 206716307161176) (lf 1008889885857890328)) (node (node (lf 106113677893785) (lf 1130514567479771162) (lf 106113677893785) (lf 106113677893785)) (lf 6107619411) (lf 3309863) (lf 8855464061865049227292))) (node (node (node (lf 1335435) (lf 8412724202890844700724) (lf 1335435) (lf 1335435)) (node (lf 1351104630041640972) (lf 82472499068936) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 1035953273856082082) (lf 702645114081869848)) (node (node (lf 1695889) (lf 1117015865776078944) (lf 1695889) (lf 1695889)) (node (lf 12953559197) (lf 999887084515426336) (lf 12953559197) (lf 12953559197)) (lf 7449960527) (lf 136348770959450)) (node (node (lf 7896026205551422750854) (lf 1080987063388291168) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 48933703852041) (lf 15569977424) (lf 48933703852041) (lf 48933703852041)) (lf 909407) (lf 9150359765465805717532)) (node (node (lf 2886000675) (lf 1130534359092019232) (lf 2886000675) (lf 2886000675)) (lf 118211661586583) (lf 3440955) (lf 963870387358842924))) (node (node (node (lf 13221568645) (lf 136352328237176) (lf 13221568645) (lf 13221568645)) (node (lf 11745452199) (lf 8191246156226359771144) (lf 11745452199) (lf 11745452199)) (lf 128108608643271) (lf 810742494416699403)) (node (node (lf 3288473609) (lf 1008916274136957000) (lf 3288473609) (lf 3288473609)) (node (lf 14161584323) (lf 11140792358) (lf 14161584323) (lf 14161584323)) (lf 1085498367919587504) (lf 774702705905336344)) (node (node (lf 711654513434574986) (lf 1130514566271811592) (lf 711654513434574986) (lf 711654513434574986)) (lf 113263322349706) (lf 3211529) (lf 1026920781068402716)) (node (node (lf 99517413499043) (lf 1130525563401519142) (lf 99517413499043) (lf 99517413499043)) (lf 66526963769417) (lf 3211601) (lf 8855401020266358947884))) (node (node (node (lf 9739988966106397196292) (lf 126456051843162) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 132504104607917) (lf 15570403340) (lf 132504104607917) (lf 132504104607917)) (lf 136905372803303) (lf 109963377696840)) (node (node (lf 1466515) (lf 1008923970718351446) (lf 1466515) (lf 1466515)) (node (lf 15369576645) (lf 15570698288) (lf 15369576645) (lf 15369576645)) (lf 1859795) (lf 1008906382290452504)) (node (node (lf 10805829783) (lf 1130500273559961622) (lf 10805829783) (lf 10805829783)) (lf 6375989319) (lf 3326223) (lf 963856088204754972)) (node (node (lf 12282355879) (lf 138000521101360) (lf 12282355879) (lf 12282355879)) (lf 6510338135) (lf 3457381) (lf 9150666019036560490540)))) (node (node (node (node (lf 548875) (lf 8412616116499787612212) (lf 548875) (lf 548875)) (node (lf 10994736873683535806474) (lf 1130525565817438282) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 140752589668512) (lf 3408249)) (node (node (lf 80999653353768227677749252) (lf 117660629811286) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12685058213) (lf 1071941381092147226) (lf 12685058213) (lf 12685058213)) (lf 1630361895557480490) (lf 117653784674311)) (node (node (lf 1252013892092182534) (lf 1117018059967332442) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 8486466157489772093574) (lf 15972810840) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 140754200477928) (lf 8412724187497681911832)) (node (node (lf 123708011454621) (lf 1130534358689366042) (lf 123708011454621) (lf 123708011454621)) (lf 14430134419) (lf 3457325) (lf 1080949679992946716))) (node (node (node (lf 1597603) (lf 9150593965840568942644) (lf 1597603) (lf 1597603)) (node (lf 97318390243469) (lf 693629114774667272) (lf 97318390243469) (lf 97318390243469)) (lf 195719848542244) (lf 105563317010439)) (node (node (lf 1302663) (lf 126456722964582) (lf 1302663) (lf 1302663)) (node (lf 106115489988768) (lf 93469494558756) (lf 106115489988768) (lf 106115489988768)) (lf 131957436235950) (lf 1117018059967332363)) (node (node (lf 48929945346057) (lf 8855473108646722584676) (lf 48929945346057) (lf 48929945346057)) (node (lf 128106595131529) (lf 130857453863000) (lf 128106595131529) (lf 128106595131529)) (lf 17249018049) (lf 7896017197248293535772)) (node (node (lf 15235063971) (lf 1130514568150859812) (lf 15235063971) (lf 15235063971)) (lf 1108007568553951430) (lf 3178821) (lf 1080963977670688812))) (node (node (node (lf 1351813) (lf 1026930678417883208) (lf 1351813) (lf 1351813)) (node (lf 167129056116752) (lf 999873890375827464) (lf 167129056116752) (lf 167129056116752)) (lf 127008828350631) (lf 100067638149131)) (node (node (lf 5436219409) (lf 8412724213885960978504) (lf 5436219409) (lf 5436219409)) (node (lf 15235342531) (lf 1044957170481479718) (lf 15235342531) (lf 15235342531)) (lf 974947) (lf 7379508360984463310872)) (node (node (lf 1286173) (lf 1130488178260787212) (lf 1286173) (lf 1286173)) (lf 13557596300) (lf 3326217) (lf 900825489059938332)) (node (node (lf 15369347237) (lf 16845717546) (lf 15369347237) (lf 15369347237)) (lf 12691792317210438467608) (lf 3359063) (lf 1080958476085837868))) (node (node (node (lf 9731907717) (lf 1026943872557416544) (lf 9731907717) (lf 9731907717)) (node (lf 16174686353) (lf 10067050518) (lf 16174686353) (lf 16174686353)) (lf 16712016103) (lf 12214952042)) (node (node (lf 14161207443) (lf 1117010363385856086) (lf 14161207443) (lf 14161207443)) (node (lf 15369543813) (lf 122058944790596) (lf 15369543813) (lf 15369543813)) (lf 991351) (lf 1116998270905679896)) (node (node (lf 14966579351) (lf 137998776270870) (lf 14966579351) (lf 14966579351)) (lf 14966972619) (lf 3293463) (lf 9150548916650155622428)) (node (node (lf 11208532105) (lf 1130534360165761072) (lf 11208532105) (lf 11208532105)) (lf 123160269340878) (lf 3457383) (lf 100067638460468)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8486466143189543338036) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95668988559498) (lf 138003608223824) (lf 95668988559498) (lf 95668988559498)) (lf 6913040483) (lf 3187075)) (node (node (lf 10537246853) (lf 117660629942358) (lf 10537246853) (lf 10537246853)) (node (lf 135252212596886) (lf 747685504442744864) (lf 135252212596886) (lf 135252212596886)) (lf 1941733) (lf 123151745499143)) (node (node (lf 118208171548823) (lf 131948912394330) (lf 118208171548823) (lf 118208171548823)) (node (lf 48933166964805) (lf 107758045757508) (lf 48933166964805) (lf 48933166964805)) (lf 17181909224) (lf 1116976278525526040)) (node (node (lf 7084274890716363292816) (lf 16845635616) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 52232775721031) (lf 3309873) (lf 864790096044785708))) (node (node (node (lf 2483101701) (lf 9150666023434607001652) (lf 2483101701) (lf 2483101701)) (node (lf 8707709976289488486564) (lf 108860778528776) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1062977070778040516) (lf 83572212580376)) (node (node (lf 1695919) (lf 136352327729258) (lf 1695919) (lf 1695919)) (node (lf 140750441808032) (lf 11006574628) (lf 140750441808032) (lf 140750441808032)) (lf 131407076245678) (lf 819740904289173528)) (node (node (lf 88520954929289) (lf 1117024657037197418) (lf 88520954929289) (lf 88520954929289)) (lf 1044945627757707400) (lf 1157561459784024256) (lf 810733701947621404)) (node (node (lf 12013887651) (lf 1130496976098770982) (lf 12013887651) (lf 12013887651)) (lf 1108007568553853078) (lf 3211591) (lf 7896107278036934131756))) (node (node (node (lf 188423) (lf 1117002670965456968) (lf 188423) (lf 188423)) (node (lf 11879702701) (lf 90169349013516) (lf 11879702701) (lf 11879702701)) (lf 8781695141208057757862) (lf 98965375369268)) (node (node (lf 10805715081) (lf 8486529204579442917448) (lf 10805715081) (lf 10805715081)) (node (lf 1459205866317692932) (lf 11409227818) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 1666396739890462770) (lf 8412526029114077249560)) (node (node (lf 10805813403) (lf 1130512367516958732) (lf 10805813403) (lf 10805813403)) (lf 1695823) (lf 3260685) (lf 1026926278626541596)) (node (node (lf 125905692565637) (lf 138000118448170) (lf 125905692565637) (lf 125905692565637)) (lf 52232909840411) (lf 3277145) (lf 1008900881645305900))) (node (node (node (lf 13490135177) (lf 1035953270835429476) (lf 13490135177) (lf 13490135177)) (node (lf 434227) (lf 127553415872534) (lf 434227) (lf 434227)) (lf 136904835899593) (lf 123158187999239)) (node (node (lf 12147990675) (lf 8855446079352376918102) (lf 12147990675) (lf 12147990675)) (node (lf 56630687883331) (lf 13288210502) (lf 56630687883331) (lf 56630687883331)) (lf 974935) (lf 900803495471939608)) (node (node (lf 1297054836503805968) (lf 1130534358420930582) (lf 1297054836503805968) (lf 1297054836503805968)) (lf 16040845519) (lf 3178785) (lf 1080949679992815644)) (node (node (lf 15637733513) (lf 2056424) (lf 15637733513) (lf 15637733513)) (lf 1008928926440472734) (lf 3457387) (lf 1080963978207559732)))) (node (node (node (node (lf 1597573) (lf 1035926877187555380) (lf 1597573) (lf 1597573)) (node (lf 24741897609229) (lf 16846225496) (lf 24741897609229) (lf 24741897609229)) (lf 15369789635) (lf 3383707)) (node (node (lf 1216014781417340934) (lf 125357211287642) (lf 1216014781417340934) (lf 1216014781417340934)) (node (lf 352283) (lf 15570567200) (lf 352283) (lf 352283)) (lf 62129856929895) (lf 125353654517850)) (node (node (lf 6715326495144419672198) (lf 8855464099248444571744) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 48933166964745) (lf 127556637098054) (lf 48933166964745) (lf 48933166964745)) (lf 2105581) (lf 774704903854850076)) (node (node (lf 8265006124671624741008) (lf 137999447359520) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 103367511432038939215151174) (lf 3473717) (lf 8855247897879028072492))) (node (node (node (lf 4630814725) (lf 123158188703840) (lf 4630814725) (lf 4630814725)) (node (lf 8707709976289488437388) (lf 122054918258696) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1892455) (lf 1026906486276390940)) (node (node (lf 2214731789) (lf 8486466154184659615816) (lf 2214731789) (lf 2214731789)) (node (lf 5033730115) (lf 107763280150566) (lf 5033730115) (lf 5033730115)) (lf 202317723713584) (lf 6641602569237720039448)) (node (node (lf 6107144219) (lf 1130496974085505032) (lf 6107144219) (lf 6107144219)) (lf 12175256455500754599946) (lf 3318163) (lf 900819991501799452)) (node (node (lf 55528894341157) (lf 1130512369261789222) (lf 55528894341157) (lf 55528894341157)) (lf 53332287348761) (lf 3162443) (lf 900814490588217388))) (node (node (node (lf 1237127) (lf 1035945574254035030) (lf 1237127) (lf 1237127)) (node (lf 132504104607919) (lf 108861046964236) (lf 132504104607919) (lf 132504104607919)) (lf 132506789404901) (lf 1116991671687872523)) (node (node (lf 1204243) (lf 1035937872572366920) (lf 1204243) (lf 1204243)) (node (lf 15369543875) (lf 1071984266072408106) (lf 15369543875) (lf 15369543875)) (lf 2023603) (lf 105565331324952)) (node (node (lf 103914654638221) (lf 1130488178931875862) (lf 103914654638221) (lf 103914654638221)) (lf 7449747535) (lf 3211535) (lf 8265042150715703230492)) (node (node (lf 1324114368157466630) (lf 1130534359763107882) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 191321466421276) (lf 3318163) (lf 8855464070661142249516))) (node (node (node (lf 221195) (lf 126456051875942) (lf 221195) (lf 221195)) (node (lf 12282388643) (lf 93468823470106) (lf 12282388643) (lf 12282388643)) (lf 16712081641) (lf 963880277192015883)) (node (node (lf 1253509) (lf 9150666042126304673878) (lf 1253509) (lf 1253509)) (node (lf 98531217821735768159698950) (lf 13556645962) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16577781975) (lf 8265105198911463276568)) (node (node (lf 106113677910173) (lf 1130496975293464602) (lf 106113677910173) (lf 106113677910173)) (lf 12396716465226540187664) (lf 3162407) (lf 1008892085552283676)) (node (node (lf 96768164659336) (lf 1130514570432561222) (lf 96768164659336) (lf 96768164659336)) (lf 6510338129) (lf 3408241) (lf 105565196599348))))))
set_option maxRecDepth 524288 in
private def p20246 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5941f1812b132d0f8e1f1894d00aa2e4c0018bc5021d2e4e02a83e317253066062899f8192267a5fbc16d13e9114622884b697a300345d28baf129a05944c8812b02b201540408b92974b00d4605895292c30dac1b38b8f096e11443308a0692a30c6417d494d973625a249ec4050705198605a80b3089612da006c16502da2e6c0598055001a25844b980c512d619844a6809f0ac2182c2c180b301522e740ee8bd112c919865cd800d02ca258406284e509b2076c14e80550a3a146415a89670cc224f2006c16500ca00344a880c517ee26524a8c16502da0154008812b1346302c4a8807d0a9a161c2ef8c188a9b02cc0548b9d03ba2f444c9401180aa15342ef858703ba00440028ba4801b05940b680b3015201541f1800d134604ac2a685df0b0e2e740ee8bc797a2276a2a6c0550a9a15bc5e343e382ca031405e8c0b12a1003605a80b300aa0f8c2fd85630b0a07740f0800d087e027c25b8bb386d62e3a1f1cbb307c6059405a80b30a4e269c4d284b2976715ec2b68b9b09ca13640ed829d02ca02d40598527107a2ecc13684b3134d26964d284c1134d30ae4ce8b6513350f8e2bd856d01520154095810f0226037c1f1814b029e05e25d9c0a900aa04ac087817701be2eca5d6c09f175a05f249ecb9b02da25cc4b580b3013e157430b859304aa12e449e494d810201f44b28c27129925ae1b1836712da2d944b54bb3829e052a4d6c9ad139a02245d94c299852263a114c1ab045130a614f89de8b67182c2d945bd8b5616f2613c0850456084a612c4c109652f965f2809e968b027c5a2837c9847027c1c18b45968a1572610c2450985056606280bd132205644a94c1f853e27324b8c089048d08a60448229042924e649c8970983b300c2aa4c1b81c2043a60cc565013e305e1ae836306ce2fe44ce45a58c3616925f4c055018a05dc0878bc30af108be04280d5045e2fa24d0c193082515062a085cc848f06c41238216927b2e6c05a816d096625cc2938976927324f44b08131127124f6097812d127925c64b889a10256252a308c6130c21305613b8286982701645ce81dd17a225fa608c1ed0529303e2518930981b09dc1424873810e0854109802b01662e2a0a4c9831736021c28e84e509b2146414b8869108a0acc0b28149031e0f64439415982ca05620a6c0e502992e6e0b58b9a9817021c072815b02952eee0698bba980325fc243898697c312dc25984490999005e1608016975f0d9c1b18c00972303445f0458b814602a45c8420f841e027c5d7858a981327545b289d2980f182c2c14c058af2300e3058548980327045b289be97ff015c04f85970229168e30f85a2941b0c7c5064bfd858a0d525fdc07d0442024a5fccb6514012fde06580c7127922c645784a311612fd61428b7f0a112d5e0218b5697032e042844bf3938211044ff45538c32154a5f8c4bb14012fbe0a385e097db28045e68a1697d70b541c94be9809602725f3c18f05712f361b98bcc97cb157430b855097c70c744eb4be1810a010404e4bdf80be010c09a8078978316f42a0c09f0a82159a5dec561013d14f65de8bbf13a624fc1b48539813e15742b085390a7a15142dc8bc100d52f7630585b897b708b41094bd9865e0e4a5ebc05900b626fa5eac36f07f12f4e0ef8bd18346085a5e7c1a703bd2f361d583f897972d945024bc9930a2d944c34bc780ce000c087425384a6027a5e2c597013d2f0e305856a916322d425288b08b2f15ac305856084a71594129853f8a7e165a5e0c00705f52efe03f808112fd2ef606780c712910b7e16f8436977702140ae8b908ad3185c2b44b9380ce027c5c9854497732d74127415982b22eaa5dbc6170afd2ed611f8bb38356085a5d8c6170b692ebe30c855e975b2e4c2bb4bab810e05225d4c0e3023d2e9e2b685fb0b092e960878067174715a430b854496a3022c5a84ba1831e10422f9c61b0be52e7e2c3809f0a7e15925cdc08717352e760d381dc973703ac0a64b9988f610da5cbc24f013e2e562c98b938c2e15725c8c04901392e3e1b383630c0728245b28a128a87150c3014b8d85d610da5c5c08702992e261b983f8970f13bc28441b584da13320d9c1b3036a13b25c2c46d0a1d2e0e08c82988a1709dc2858b81850e2dfe307859b8c36166a5bec2e307252dee27e8b6c96f314ac5bbc47f0a212dd6277850a96e7120c28a4b71835e00c25b7c07706712db6297851288fb11f428745cf831e104a2cec61f0b9d15d62ba82718c26167212fc27104be02e25b5c4e1167d2da6123821096cf14b4287461d8a5212f430e861f0bf92d96045836d05960d1a5b1c2a305212d8609980e302152d7e296851696bb15fc30b859287e30dcc0b783ab07e12d6e152852496b3029c05a819894930c6c5244b5780ba035c09c8078889b17ec2b644478616111c22684ec96ab02b40588030835f06b40d784ec876313fc1d8806306da0c2a5a9c06306da0c225a8c36f068d2d3e26d84e707652d360b483f0969714bc28b41a189f214520cdc1a10146066a5a4c0db04e52d1e2da8b458c2e17121f9c24509690ede1db84dd07610fbe1f980b507dd2d0e15685249683138c59fc2a70a492cf6284842f1677183c2f1c61b0bc52ce62718b378936149259ac4eb09ba05ac14b41478c3e1872079c0f3028d2cce1c5838d0061) (ReplayFast.packedGroup 6 0x12dc260845900c62f3420980db017202244ea89d712ca0d644f6c0e117fd27861e989f4936711040b849b18482309a4d7c0d506a914ee29d83468bbf015450485df13f9161e01a809286d711041b5402180aa022412382171382008401781a3035626bc04f80370aba05c430b843f0b0e2fca4d2c35900aa0b044d249a780aa269618e82fa8d27015410b81ab0d2626c229dc0230171005e03f829f13b6022412382491346085c4e38a0f034606ac4d88037142e0154064835902e2027c21f855f096e18641ba853b002e28124d1c0890492085c0178371068d267e25b899b887e05c24ccc05513aa282c04482490192085c18e81ab135e1a4e04f80370d2525a62288a008acb28941ce8976801b15944b48169001a03244caca1b131b149c50b4981942625ce2938a0e92d33064006496192e2273a49cc33f181122d6614829f0a9922c605a80a30152146c04e801f009a0d1c1a64873813e1a4e2ae86170a8a01aa047c05502560442006c08f001a07d44fb4149829230044c74661890e0d122efc039063201aa2b3c567013d15262028c228a73300c2e4400d93c2023c05a80b30a32146c00684b30cc213321b5c0550a7102be14f8992801b023c4b8800d18520154006808f015e25c45df88730d26121c1b5809f0ac2182c2dc836b016a02a402a8527094a15240b4899d16ca0d1c4cd82bb058a0bec18c89988a9302d40548055141e2d941a38a0505760b142ef436b92720dac2a4487382920a7c349c99302d2153629389da8a930da40b4861a82832d9450740af815e146428e8173056a050405a80b30966023c4b8800d0a92211461481e91161152605a80b3096612844fc41418a3214740b9808f016a02cc05784b3056a25c40068549114622d410689df12fe149c0a0813f13b605bc4b2812b17d115260478971016a02cc05784b30a3214740b982b5001a01545df8253116a129c61440af8a32146c0578565098a153425c869300aa00dc03385490c16165412a4693811e25c4006869312f60a7c4d5469383e2023a2b7c55d013d15362a6816f13e91596047866113ed15360958968815f023c05a80b312c212e4006808f12e22efc02a8980811f003405a80b300aa15340478167015e12cc25c856512fa26444e38baf00fe031404f855d0c2e164c2b78255137115be2b280af0ade27222b2c0b5016602bc25b843f011e059c2a6800d015201542b2898b134601fc0628973131a27ac43981a3034e1a4a4c6c0b5016612dc27084d90ade116450b8b6506b2283a4b9c09f0ac2182c2c180b3015205c45e78bc68d27085c4ed4565816a02cc05784b7087e023c0b3800d015201542b28979018a1a4c4a98217005e068c1a381710106261a4a9cbbf12fe069c0b8469386c60d9c5e44565816a02cc05784b7087e023c0b3805500fe1594349899f182e05c2349c0b30152068c0d386928acb031403f80b5016602bc25b843f00aa15940d2817106ba25cc2b78a188acb031403f80b5016602bc25984b900aa15944b989531303027c5ca825492e702d405984b701520d8c1b3897310e6068c0d38217181125ce4f6844913c5254e00680af130201fc0478167093a02d405984b312e601542a08952930326042b7898c92e726944ca4953816a02cc05784b3097212dc2b289ed0892278c4f38405063a0e0a2b2c56f136608a40bbc29f13b902be2b2808f02ce153400680b301520154057898f134e28945c7807f013e157430b854512a6277c10b81ab136a05dc0988a2092d709b415a4953801a0a7c4c740af8aca15340068527138e262c0578951853e276a30dcbcb141d177e4a889fa815f00344c5807f016a02cc05780a900aa085c01781a303560d1c4d88a0f006e0d940b8809f087e11042ae8a050c2e161e2a2861a8acb023c0b38c1882e32e7c0ef408f811e15344b9896b12c605c4006895f00fe02d4059805512a625dc25b843f03be161c2ef8565013e03244b74953811e153429389728aff16d430b85af05ad15be05a80b318491536047816f12d105c605980a90346069c10b8964811f139426c810d011e26ec14e857f0a9a0434006817113ea038405a80b30152015414f856f03c2077421f81a3096e085c29389de8adf161c2ef856f022a0f9c1f4883d0306218a49cc36506d230aa2a6c54d0aff003405a80b30152093c609857f0c2e164c293898f096612e449c8981018e095249cc0b5016612cc00684c1131921ce05a80b3096e12cc21f84b903be2d7412a4693842e264a30dc30b062601aa304c61b0c12135a2a6c10d00aa01940b48939183615b42fd85850a99093e4c5816912f105de02a8872811f1a4c006812b018a02cc4be80e1011e2fa44a9814f0b1605dc14f89b682ef086402a8c27045a26e44d48037049e019c6018594811f00344be807f0256031405980a902a205dc2bd829f0bf626dc2ab8213043200d40474b93818a265e02a806c929b0e541fd83ee90e700dc03346938256031400843e3887e12da0acc9df045226d2006c0b5016602a40b68165001a25341f189c713222f444db8873042e0864015802f02960d1c0a789c1010604ac5d2815902ee15ec2fd85571816023c4a943e3929a05940b68b9b016a02cc4b88bf70d2625841f1469389b2146427180810106264c4ea8c0916ca0e741dc841113ae101434943e3929a)) (q (ReplayFast.packedGroup 6 0xd1400b88b5068e1a4c5b2807f00aa027c2af86190b8207840108327002a15943308a208acb157c30c85c103c201fc2b940158626018c03f8055057600544cd830a80432d942af86190b82078403f8565004219844fc402196ca157c30c85c103c201fc0ac893904820cfc01048b5937a091425984b716ca130421f88b503c201fc02a809f0abe18642e0833f142122d645a89c884d302241098269017122d600a807f00aa05c2330c66112e515ce28d833f141a30221a2c01700aa07841a2835700fe027c17b83470ae60c9c2938a1c8d27271c29389ca8ae72d942af86190b821594349852706ae02dc05681e100fe15ca349c55f0c3217041ab81e100fe0cfc30145738d26283c33089da8acb157430b854513d10d1e502852714110d161ab80b7015a01fc1b8837513fe027c2ae855f0c2e18642a885c1067e001c14f814393a626c410989570432024a00bc2f3002e26f41ad807f027a003402a809f0286036c1a2808b068e008c05c824111690d162b0860b0b72157c30c85c105e60d6c0f0807f068a269c2b2833f17e515961ad81e1068a157c30c85c100fe0cfc5094345858226020a1c05506b60c7417989bd0ac2182c2dc82fd0abe18642e085730aba185c2e2854509b2138422e82f70286022c1a382bb06fe128c4d341438a32104418e835b05e6078403f8143134e2fcc2208345138e264424f893c85ef0a7c0ac414383c201fc02a800700260b0417b8069028626740ba890285fb0bcc17c82fd05760b044e28bf31425005e18e835b00fe015400b809f12ea0e544b1856493cf0fec1be49638162003427284d913cd159603f80b7015a04f445a85650d26085c1ce81a31366258a4bac5610c1616e42af86190ae6157430b85c50a8a029c18e835b03c201fc006805505f20bf4003801300d2050c094829f029e0df40ac83fb02ea11040cc8990802f0d6c03f8055013e2d1c1ca8371016e0c741ad800d00aa15742b086170c1615142e285b91332269c21f84af097213041c18975178a04a4034800307ce005a5e2c0b1175f139426c829502492d1e1b8831d06b601fc02a809f144701542b0860b0b72266417c4a0d93620d424f3c0e3052a049a4baca23073a25d24ccc07f05820a7c4cc4597813e165c08849e5810a0d42225c5190a36112a4e6c24b06b612cc25b84b9087e273217fc36905e600341fc839500aa0bfc15d82c1138a2fcc50682fc938b022c1a342ff86d200341fc839500aa0be417f831f088227124e6c2fd168e0e0a4d4c5c506f9256e03f80551352279425d82528a7b015403289cd136e110429e41e183c2031c05e80c913ce0a7c4ad4ba586e628025cfc061048602e24adc95b1362275a4dec4e109b226f25cac32306f926be0458347058a008c28d8243135e02e2501ca03064e0df2228c24b08a101b6036817d980a05f24bbc00d171e0fe41ca805512ee0384088812f1441281e121845109661304503496f97da25ba4bbca09179a25da4f6c07f13d9267e02a899e971f0dcc1bb8a08942b12ec1bf49e980aa001c035444b849612cc25b844b0999078614f81e093c30c7c50a49bd848a12cc25b84c108b125361bb8a1a848f015418e82f9129a0df20f0c9e100fe078419e82470b6a268c4de860306be2fe24dec36906b6286a2dac33d18120d6c4eb4247801a0dbc1fc839501160d1c16282bb005e2d9402a85b5048e268c10b8241013e15742b086170c1615142dc85df137a2e7c4df49bd80aa0be417f8319088226f22dac00d06de0fd41fd808b068e0b1415d833d181227444f483190b6a185c2e2837d13ad07865ca81e106be0d9450541e1972a278403f800d00aa027c2ae85610c2e182c2e285b90ad607844b889d512da274c5e6837312ca0fe40708395022204bc4ec496d92e20154160896d13ae273425d831d0706253417c49e9801a01541fc839517c60be24b6c97103ea27720f0cb9500fe27840068b9b03c20f544ff8bcd06e62e3c4b6496780aa27a44b3812f02252e7e04485610c16160c2ae86170b2601544f18b9f043208540d181dc973f2fc412841e180fe015404f85610c16160c17989a913822fcc0f049a980fe015404f85610c1616e400682c1173e26a405b83f9072a2e9417c49a98112157430b854500aa085c0d589a9006e01ac5d2c31f13892e7e160808900aa027c2b0860b0b72003422082ff072a0fe405b8217034605c24d9c05513652e6e03f8055013e158430585b9001a27544db8b9b13a62f341b98b8f12c92e6e22089a513ad2e564f0801114262e541ac8a1a972b277c03f800d00aa027c2ae85610c2e182c2a285b912ba28245e6837312ee2e3e1fc80e1072a2ffa4aec2c112ba26d618f8a2092bb0224006805505f201ac1ca8035006e0fe44ae89b5016e2f6a0acc5610c16160c4ef8089048e272c02a815913f706940ee401186ee00444b8824b096e112c4ee4011801a0ddc4fb89fb171e2f345ae89b713b225940978010971f2e3c4ff835914012e3e1b0835b141527ee00689f706ee01fc02a809f0ac2182c2dc858313f62e3c4e989fd04920f8a5c7c37707f20e5403f8bcd16ba27b44b24b5d8a32146c1248be093fb01544df89d3011209245e949fb801a0ddc1fc839500aa266416082ff05f210fc18f84b7049227624fbc37707f20e541fa807f09c2136428c82450966) (q (ReplayFast.packedGroup 6 0xa74002824503c2261c49d805d01b200341ba8142801b257c26c84e3001a26141dc898b073a0f4442c41e1815e0a7c12284e509b20a74002851b127e275402e80d903c20dd44f280b883c3259426c84e3001a274c1dc89db073a0f5c42c40af939e02bc0d3c29f0291053612d80b8815f273c02f8005048a02bc06d814d137a12dc05c8019034e0a7c49d41a781b6017c09b81a7060601e20a6c0af000a1364271837706ea053449d83af034f04dc02f8bae815f091402f8005029a24ec4c4897901b203340578143828602e20a6c29f139d02be1ba8bd706ee0d5c5df809f015e05341ab837517ae027c2b0860b0b0602b412281a7182625f20d3c35706ea2f5c04f85610c16160c1bb84e509b20a545ce89c1138e0f5c41e414d8a32147415940af8ac617ec2ee835713aa25fc4e989d713b6264c1eb8405015e0faa006c37713790016006800513050036043800d029905664ef8441136d050e28d82f682832ec42a2402180aa020c5e089a4800b001406489f2802b147428c8015056220f200ac4e509b20a52002c00513e500465b2845c800b00141ad835f06b20084301801516ca0a7c008401586be0d6c1ac860313fe268c14f85b4800b01fc02a809f0aba185c2c98015000a04f625d8254800b04f403f8055013e157430b8545000a180c0a0806b064e28820a0c07f00aa027c2af86190b820784003833e802b005409e800500fe01544f189ef013e1584305856b02820bf400683f907560e544b34141802a0dcc17e413d800a005409e897108960dd40d3413d853e005428c851b02b2133403f8055000a04f404f85610c16160c0a0824713a6050c031844906260c8c18582c313a1091e1248b5d096e10fc4fe4159853e001409e8141095a10fc259824900fe015404f85610c16160c4fe844913b9050603f8055016e0dd404f855d0ac2185c30585930b06050421f84af097209520a0c9bf00aa2f3c4fe413d802a278c1ba8b5d183d00160a0800512e200541344005802a050409e81e100fe015404f82f309b2138422e85190a36132418e800d0aba158430b860b0a8a16e42c18247072a0fe417f800509760562002c055000a272a17fc9ef05fb149c4f54141802a04f4225829f027a0c7403f8055013e050c4d1824907c605020a1c07f00aa027c2b0860b0b06157430b8545136e0016035800503b904f600a813d12e2050c134cc1f063a01fc02a809f0aba185c2e28a1513f1056648b84a5122504f614f851b0a3a005405b80ad027a0c740a182690426085c0d5823f04320bcc03f8055013e15742b086170c1615142e285b902b20bf41bc895b12ba284a17ec31d05e60d241bf84bb0bbd09a6179853d13bd05664dc89ad13de06944d9414386e202dc18e807f00aa027c2ae81410c2e10fc2e284af09720dfa057c39713b100560068015048602bc1ab814304d225a44fc836502b109a60a1835706c205664d78a0a82870d5c1ad835f06b2180c22889af13fd02be4f98143002a01fc02a80af013e1584305856b02b225c4006895107f20a7c1ca805513a60eac4b289d901c204bc088415980fe0154057809f04d2050c5038014815f050c03f8055015e0bf404f801512e200344a889af053e056217ec01512e2254418e800d00aa0fe41fa839507f62732057c07f00aa02bc17e42f7810a022c1a840af802a090c0a184b7087e12cc25c897100c201fc0068055015e036c05c808b0282027a057c31d00fe01542a480ae828700544b8814300fe015404f82ff05ee149c14f89db06e6274a17fc015028601fc02a809f05fe0a7c4b889db06de05662b0860b0b72157430b85c512e205644b689d485ff050c03f805505fb027c134c29f0a4e05620a1c01512e20dd40a181a7853e274a0a1c07f00aa027c18e837106ee0054121855d0282185c21f85c5095e12e41c189f506e20c741f38a228283158430585b91332269a00ac01503c2003427284d9034e0d5c0a0814304d228045e6829d1436129c434426986d2286a0a0c269176628941b4836502820d1a134c357137a2d9450b83631415069e0d3801504d201fc02a800d0286027c2b0860b0b7215ac17e82ff07f20e541f089ed12dd0bf600683f9072a01544bb89b505f909a60f084e109b202b405b837306ee0dbc4a68ba51386282c22e84411222121c2508b9b1142244c1338212834f01fc00a8343034e263403f805505ee027a0d3c00d137a0914259806304d2270c4eb81a7133d0d0e00a8995016e005403f805506e20dd45058a010582027c2b0860b0b720d0c4f082fa868710fc25784c11431005e2db86190b81005600a800d002e0d5c1ad835f06b2050c3014017802a01fc00680550a32005c1fc83f5072a050c04f85610c1616e42b58247068625dc0318b65053e104c5cd80db0112090405c4343801a0fe41ca814300fe015404f85610c1616e4123855d0c2e17141fa83fb1405091e02a831d05f9050e4de8b65053e27da00bc01500fe01541b9836f013e15742b086170c1617142dc8017137e27041608246802f01fc02a809f0abe18642e0855d0c2e15441b78373016e02b40f08017063a2e3c4ff8343067e121c0038142802f01fc02a809f0abe18642e0855d0c2e15141bb837306de078400b89ff13d20cfa00bc29f00fe015404f836b02b1005600b801500430d741ac861a802b) (ReplayFast.packedGroup 6 0x2eaa4eac2f1009e10ea4e9c1950821274630785e3085927361c489cb8a0613b24e4c4190859133e28183b285130a242af842f099e134c5fa42898b3e185414484d10a11118e20e846292a7254c14349c78942257620c895d0911270e24f841b09110ba6156849b013608ea16dc2db05d200c2300c5830c01270627c899d8a5e14424abc419085e19be4ab85e88cdb18ec042808904c219ae0e5823488c7118c21b46498442296a31dc66d0cd6267431d813f0c9202240438a7f041a19ba4dfc193057126f60e984389373183c4dbc59b182926d624982f6936710bc4d5c55f0b3d269615280850112099c4d2499d854e021404389aa8cdb2674336427184e230324d8c60f135f166c60649ad883210ba4d5c18f02c5269e106848a933f0aa44cf49a5892a08ea4cfc1cb0479266e4cd866b07b618ea4cec3d90cd525e601a897900d1266e01280a901fa047a4ccc085010e058a4cac2e70c09264e27d8b6c932314640dcc1b7037213b24c6c0db02d202e24c5c375061d2626022807893072cec2844431883210c2489c9130915260625f856f8a8618520a0c14105f1154616183928683155c048400986ca121c06180910aa215cc1a080090add25ee01a809092f3151c2a985868b2f015c2cb497780a600c24bac4230a0213b24b9c373061d25861b6896092df13f428943f386ee0fca4b6c417085d25ae22289698a9a17824b3c1cb052125961c984e7086d258e29585e492c30b2c185495f87261374289495d885a160c2fa495b813608fa4abc56b0509254e269842c92a3140c14b494f8a6609b4262494d8a6a102a354c5310a491a8629884128cf30a8c29246418c821a8232ec2eb087519061ec83db0d521904083865d0cf2169e2d3827118291236250848c8cf301fc04082a104ee197433c82ab0a6a063c159494b8a0604641d949498a461484261494780ee0cea4a2c53312d5250e23e85c69283108420f8030927f020c040848c8acb1594113493d85d60e4a49dc277054124e60d58210922f020c04088b4922718442fa491184c20ac245ac419091d15be04183650add22c604280d30171219e291834c8d272ff44e246618aa616da0a0c14100d1187e0b580eb0289186e24d83528c332d2c5af819c8c2f05940ab81448b9b0b0c1d585cc8c27026c0b1460b884e13b2167c2cf059a13b2303c2ab052118161c483928bd705742f5460385c601e22fdc4db0a2117de13c82908be30dcc0bb45ef86ba15ba2f6c16f023d17ae09981968bcf012404e45e5892614922efc38916f91776203837c8bb70af417c45d981c6049a2ebc37307560c3a2eac53906f917361b983088467101c0bc4231846608c429245c1858605da2dfc1af03b116e6601806a8b6b0b0c18542fb857a0bea11cc0e3023d08d611c8523046916c60748b7c82bf057c04e45ad9806265a087c2c9058e13b2033c0671746043a2d5c52b0a2d16a62a3855301211686090829b8a060a52149c29309be0a6a0a4c059029101b602a806c812701f4049444780c6111a010c36100410ec61d883b28b2703245ca459186b6269a2c3c07d0b0d163e1938a4880d70154035406780aa019a034c05500d1077602c81dc85f7016c17d434181060d0217cc05b05f1044602b81108227015c089433f81060cfa048c07d0121161630985ec8b07184c2f2457b8c1617522b7c6170add15ce30b85be8adb16b42d4456b8b5a16822b2c5ad0b21158e30285f68ac318142f7455f8c0a179a228c61f08a1157630f85f08a9b187c2f545498b56176229ec5ab0b99135e2fd85d6898317ec2bd447d8c3216c2228c60709ad0f7e2ed83de821f038402b810e889713ec28943eb81122da21f1c52b08f907ae03081ea842f022410b421181120842109c0890425085604482148617018c185411f80be047a092c05f0249049e02f812680f3017403c409d810a0272091c05f0245048602f812081e7021c0794145810e05120a5c08702950c36031830c861f018c187430980c60c221eac33d00190ee61658b52800b00144a5437f800a25221bcc005128d0dae002894486d300144a14363800a24fa1a3c00512750d1624b8524868704c40bc431182ce017c0998ba880db101c193806c85ff18142c742fd854a08da15bc53516b50abe154849b046d09a6296825589f6143a127c2a50561091e29a81e1854a2cda0d3c1a715a5077e24d834c834f0a7c542417780c60c420b8c16907f1056615b8521055d05265ce820d1771050e0b28157175500560028940801b003428d8c0b06a100364c1829f12c2260c4f8800d07aa005208ac05903bd02be044851d0a362ed4109409f8ac6027a006c00d015202cc057898712fa020c02c81150292263c11489b104260d944bd894f043200ec04980bf0a4e093a08ac97d00b2261c04180b5016602a425b8989087e0d640a189b1042e253c0d181148287261c4c48359016602d425b843f12fa056406180cd129e25e40ae814282b301644a94143816a02cc0a184b2822b030c0b840af815e04540fe8176828709944584115800a0a7c49f400d801a02be4d8851b06a1024e5f28092801b00340d3800d0292139426c80af053a001449f89d5136e25944ef805901c2050c2a6837307f20e5408a856d0bf616140fc89fb1355050e27084d913a611740ac83d510cd003627284d9015e)))) (q (q (ReplayFast.packedGroup 6 0x123e19e848e98db078c14c4c6b85860c32634c419091114ee1b8853a853b13dc14e4c6198c20a424c0c4a113022dd25d4c2d513a11a4e1b78692970b13e42968b8487f3029c1fc48f198d223c407e85df175131a61e28c688e1f1c3c1e288f098d303f43874beb877a0f2c380466f837e19ba218cbeb086130f627f84ed1443108c510459d89260b8c1a643a1884a30f214ec59d070e0fa41d0810d0539319e1f487c2870b0b541c24c658c22306a0dac49303692f3e2998bce8cdf19bc2184c63877a0f2c37e4c618386074401843018a0207a4211830108b12e0e2818b8298bf124c1aa45838b06313a59dcb3b0a1931762838b3b967626b24cec4f908ce267229dc08b0a75316e27d83e298b30b543024c5789d62df262ac3e507ce23b2629c2dd072531461f283e70df9313e20c848a989b06fc4ab4c4b87b21ffa624c37113b22712623c0ef024531162508c1898870cf416a834c98830f9c5c44c3f89ea22fa2fec54d0bf90ae628f82b8987b079422c433783de0cda61dc4a1097930e623a8c3783aa10f2489c9130a1130d65b283ae9867106c252848a964f2c9c5548405165530c61848456985f10840e2843a985b106c24f848a985713cc3f64c2998521b3c1df880898530f241dd86d0984f309c36a83c51029309e1e583bd0da1309638683bf11dd1bc61e583bd078e1bc24ccc0a10152067c4cc4c2398460f141e688ba98471bd41e086fe984309041084c1f89e6216a60dc4a11405135628081e9083a119422a428789aa0a1a5e3c501178d0e161c28392983326045c34c17894612f2609c45908aa0dd41844463892e118a605c3e90a5130261c4893c938311bc4e04c0588de0682600cb9106692ffe4e887e097fb0bd44d14bfb86f613d425183e70c391dfe0df82888eeb1dfc1ee87748eff24141ed877e905720841ec882a84bb09740ff4ba787ca2e9a4b5c2d112d52fe6280842509d92fde48783d912412fd602480d501392fce1f483e511f12fc65f8890907b61e0a5f8c3d907ba1de25f6c09710370bb41aa47318e621cce39983db10351cc61ec83dd0e611d5643783d910c91d4e3a983d90ea92fa6599839297cb0fa44784be38842071421c445f8922107422f843697c313fc27649ab935610c24d9c9b3051506d629981b496a712545a94983930627223bac3d90ee92f6e25284f50a512f5e1f3852897a715343064bd1882e13c459e4b69883612945b44bcf84da0ac24d5c9ab05152f3661084cc979711d42664bc98a020a625bbc52b16ed278e13689e296ef13f45bb4bc783d20a525e2c4f10a11276616889d885a70b4c2134bc186e212da5dfc1cf046d2ee61c589c4976b029c4e24bb389060cc25aec2a516b92ebe07c80309753233c1e6870e974f0f9c47445838bea160c4e4467384a619ca5d2c02b005a085c05b89c4973702cc05a8b9a974714c42054b9d85a627125bfcc1516fe2e1a5cdc217172b00bc4e24b8f97121846308862288c70b942314a1388c2284a5c4c4f5094614a2470c4a1094a23824efc4a113bd17662ec813a96db02cc0cf4b6985ea110a5aec261047d237e46f88e296b7119421c42ef8ad60a1a0ebc2ef03ae10ea308c611170d2d4e13389e2968f183c5c34a0b839e10f24f4c4ef167915d62ba828a93bf129441945b9819216e2036c0c900d9268e27a8a0a931f03244f44987857e277a09ec0cf0279261602c8bbc868703141a14021819200824bfc03b17f525f6061809082db124c266414582da0512265c1670995161e05e858688bb01fc041898716ca2614040897f12e225f44d1898f09c2136422e4b31829600b45d58b21816a2c6e4e2800c960714b422540f382da03ca49dc07f010224ea569c377049202e222ec44108ba1902567c1bf044d159648b81bf0aca17e2528c483169519561ec865494931374287415f81a6057a258c2490961283e5818b15090e2b6246fc4a30942237a2c7ca0914a2163c52a4a09941e2822513c3a31711044e5d38112944705b45d54a21884a00c24f1c5330991277622489dc87d706c41f545eb82ce034c2f5496b858a0e4a257c1a903d512b625680b7095d250e20b896d094625aa026c04d013915fe190803d06b60af44a1857f13c5250e190803d01860efc16b894306f9286e023832f00f10ade0cc82b7032d2746278841713a2142208ac441022928661ce8110942f147c1aa4a13883a10da1c0c541070128460d281dc9417128c221425380c6094c505837915f1283e18f831d164d28360df828b135610ca505c31f07ab0c745824379864e2bda033c03500cd094e031805d146e28f418d8a3a8163088412940238162017401189c507aa0de2504cb1b064e2c7a005c5bb17ba11345de800b0221281e20e843888b7139c26d83b488af116c26d8456940b2bc418c8afc940713bc2944a018936026c1aa49ff85820cfa4fec417085926e64dc850c93f728dc18e832315d127de2a28bb105f11986330809093eb13f44ce49f38cde25b24f8c4a30c3927be51e812d144d27b65678b2108822cc24f5c41d08b127a62a585bb063a0be4003806893cb139c27581ba93c70af418b82f893c3069408a45b986fa16e42e440418082034403c49df86b2170e19f82d70b66170a4eec3750615276e05380a5096d276616984ec899704cc09044c7898e147c26549d782b6) (ReplayFast.packedGroup 6 0xed407185ec9a5b2dec3d94d2989fa34a2695c47913e934a623c851482572a54536812b1465349e151829109be144a692c4a3183133ce0df85e30b3633cc2174d2384e217d212fc25f0a660ad2001c35b00050dbe1b78d189847018c611408d811a08743244d21859e0c2268fc4a1189d33c61b38403072e0be467883ce8c97083432549f7801e0d6c4fb4c3783c62e0a616c20d18592f8e295844a8d53124c3544bc187120e2c5f942db97822f8c4a082db186d3476299849504ce133268dc04f19612a2656c829f1511304615481cb0bed0ac61518279196230441584d19858a271268bc02d003e042a68ac51f0a460ac2689cc55120d34460b28ce487ef2d641fb429789ba13ac14b45cf8a6a173a518c7bb07b21ee2300c4170c0127be4f78a309a1f147c1a64c8589363212274c4e909b60a52522c499039e2d6a15ac2a70569165e06685ee80d700e4191806a801f0c74035400b86b604b418d839b0016003c2cb400b825a0c6c1cd800a85f70d6c18a82fa88a70b0c522444f889e114c2764d0d8a9e14f42c945dd86b61772685c0c5026201a2005c00b05f115262b88549079d176e18a85da9a1303244394251897609425dcc081177925de0878976962f05bc090406b819201aa526c36f1771291619489dc86330c64522831d162d0c6618a8319149929ae257820894632a74518812f14d5341e0b3812092f302f44bc45978b2e002c682c01305f106060c0840c987f13dc61f4d0387122f82680c1e9040d26f624b89bc8d3f125c34f499f810a02244cf469f85d6324a31fc69f07b618fa67fc521133133f627e8514922305440bc45678b7a159a268c2a512210bbe4e489830bd2134417749c786aa0d4416a833d138d1d4e3a983dd07b6227267dc2e306a933e621081c90cb933de1758a00934b269431d4cf5829e1982679c4d3050933c65d885d28b5f2ec42d7466181861984652408f8192023a677c6dd037e1c52261cb6b09850a8613b820d0541244e20d849f122533b620c8ce90a1133ae1268c9a99d3183c64e860c99cf119420e8b8d892e2e3221cc1cf093210e2672c0d703312dae1bb8b6a99c713f42884a2980aa015c02d8a2882f710140bd409f80aa031c04f4ce18712140c08c83b499bf2c6c162800c99bb13bc4c14cdb80a20e4a50ac35f142916062c0855312fd10f624b843c99b30e4c66bc4dd18a1335627f83a1084600c2669c0bd00d5159e066856699a307a41004ccf806e01a24f7c9ef026204ac5374ccd8056042a070c0e10221332e641810a99930e6c1e74cc7806a01a2662cc150f3d330e0b78124972f020410d8b96998313f45b9436d8daa0f9c368419f81ae059c0cf42338a5a104a115c0cd046505ae117822b037503ae075816a85970db416581768bbb0c6c2ee4b5b883a2d6a17ec49505f932fe0718122997b061c1538944997713ec28a45fb83a632ec14885230a4217ec21c4cbb89be13a4288851f0871108e211830508b132e627884a50a51180625e860108592d2e23c8b4a996f326460c4cb5841a313a659c5610c4932c615185f6995f074c2fb424f84da14cc1274cad88fe2d2a655c0cf06ba2e5a64dc4190abe158c64d842e9953128415a824d183130d65a88c34994f0f5c53e4a15819e2852439c05510e532961b082c105f1019e05e806699470ffc25e4ca18a6617922b7c4bf0ade142264fc27708a132762cd8277050e114264dcc4f037a082c11b4c99849a0ac264bc1b9042d250e27a8942931f0d6c4c7461b8136186a180c4710601325624081b4974314d45d041d78936075a32ec4970cb925fe060897e8997038c265414196ca0032005c0570015023e191803900d1000e095898f063a11340478013000605025e6c04300f1259e1548966978310dc5f182da96d709144c649bd883a26f2339c2eb092214c45e684c308be2f041a642f185e2124423a8be316d60bac16f80f9192619cc0184c93810a022c1a94a05940a2952648c11b18730ed464783b292a3046c14c494b8232252c275895096d711d4248853316d62e325f9c50103d2304a16fc41f05bd0bc624882f118711a061e283cd0d012bce280845895a302945b648ef97e623bc48449a7894a106c4d34aaf84f225d2111c20d044519265688649155d2bbe577852715e5131e4ed84c6906b022c41a4c778482084a618cc77186105ae0b5812092fb00f44be4b21835608520b1c16b01d6047a011c02302c6021c59080e500a2003441ac2c500611e8641a87a0964300bc0158b2117150fe605183f8991f0dcc18549cb84f2272a2d0c5a1052532365858c8b8a4e2c3a643c50100c213b2611c2c304f91bc63788c2281df0a6407784ec906b083441a40f781ee00c213ec27b04fa00c2030c27f190d017e030805e991305bc09d4c87850200c2477c3e711dd00865828b01158e2be451e8b0f08820082642c09b06a1314627582948e0f314438383e90dfd320e07380e909d9320605380b5033d31fe1408294940726c45c3405f80be0a4a308c61114051876250861c936706fc4d94c7d86e60ce2349c69306a131ee63d87b7079a1b0a63dc3c1078a1b0263cc4eb072531de27f84548bdb0ed42f683ae98eb12041984c7385c62df41c58c730a3e0d541a6815d16a21032639c413081605745a8834e98e30fa460d448f8416123a637c52d12dd)) (q (ReplayFast.packedGroup 6 0xd52243cba717c9083e243820e8c0f13c442f422f8926177c171859d06aa0b2c600404b809608ba262c26d0412081c257824b09890c0e27f830302070e242f640f78206070c07b41038c0e040c13e4a7585c629d42ce485f89e6217a208c3f90821358e1c48d629af7038c58b4d7985c22eba6bbc0a704e50e3e1c78c909aeb074c5804965892e259221ec2e7072610f41c58d73871a071216dc0f905b535c65698bf305c20e4a0eac2cb069907160ea81c5006129d65b2833094d3107c2108d5c866b35c419a44c79a9a1042033c9ef0e0e29a45298a7500ce2a42117c09d045e131a6b8c2cb069d32462818c9092cb0bac4b2445b883e116a0cec0a7016a06726b7c2d9175d35b6171894697cb2f944804d6b89960a4a159c17f056513162998d15098935a666d80309acf240c11e4d5d821235726b2cd611ac70e4c16e89fe9ac30e2c4ff416d8a6205b26afc3db11cd052e072814a9abb03ec0184195832a356e13581588eaf1d5c1ed889e9ab304145d7429981c60a626aacb3318a523561268be6919b23541ec88cc9a8b064c350444185462f3a1dbc44107ca0fa445d43b1876e0ec418289608c270ab430947658eca0f6c46647a590ae098c6aa88391ab21fac3bf82891a8a1e926accb7f101d355e25088d89aab041c1314d53841a347a4dfc535137d33ae2508cea9aa30f744064937882e24da0afc15f0d51234e1c48c3c9107234c1ee876290970f74469474f8e9e0f7444142638e7e0f6c425425784ae098c05c4d4f814a092c03c8202824b059c0924d4d814e02d40cb4d4b84ee313259dcb3b0e6d35260d981fe9a830ab46a04d47890a08141008bc181b201e2569c4e717810536135814c80bb0174569455180ba1542160c05d05812f2e02e8bca93ff01744ff4d3580ba34d2261c05d0985288602e8a20987b017461e425f80ba097a4bbc05d12ed321e02e8c86928301744a0414d80ba05325f4c05d17d1335602e8cd496d701745b542db80ba0b6a41ac05d10692ebe02e8bae84fb017413e406180ba01824c6c05d131922c602e88b08173017405c403180ba00c2599c05d166535160de8d428d2706f45ae415f89262e8c209869301a6057c026801f16a1233e1ec88ce9a87098403147b98efe1ee26a0c49b013608f2675c54319d612fa69ec33d10cd318602e8c60877f0efc69e466780ba02140188b3318a516c60ae82d78b62042a07bc05d020603da02fc0e30241017602f805c84a70af416b405d84a601743334601892e180269fc1bd00c52f9e29a82a717cd2ca601a85b895570994031c2ad0136126c11f405d80c60174171833292d3105c17a842d12d2268a3b8c77107d21da252bcaab080e2ca210dc21b14ad2cd659a8baa955f1de41f4876e85a30b44557438386be12ec1c14ce3882605a420545f196fa0b8c205838b0be20cca489c47919c50776284860f0be615bc10d848a832313c448940dd83220372089c11303b92b4e0448ad2969f0e640704aa5909a21c417a885a88b7116c5a7440388062a942008b268807100c59349d3890a2c321dfc3950de223541df86fa80772c3c55b8b0515f200ec563401793a6005c6524d3d8de21c1446283c911f101361a8804d069934ee24d8354976f0e345354b01927a139c32e4903855a2edc4818b0117e134e61ed8822998f0f7436a46d387b21b4a631c38907263384663894a8ef71dec1ed890092072dfc631477d8efa0f6c4814cd38ebe0f6c4634cc78586323a2a8c38919c215444ff4c63976e0ab41548730984b09944fd4235810a08d25fcc6b507b61b4a5ebc02502152ede5db82a5055a2c0c5bf875907b6229222dcc8f08b52ede15482a5055a1cae5db872a979707040e68030976f0f6c3ff4b71832e104a580c521089529ae04c810a94cb07d44b882349487137c27284eb192d0e7e1c383e9073d282e20c8c9c93ff03d407f803093f712445e5400b819a002a4f0c4f717ad027e040809e93a70d844ff49118936282a2edc35b0bb516ae23f85aa9173124c1a645fb817a331a17ec26705f9067e01a8cd2826f04dc0cf442389fe108a2dec38919b5116623c85fa8283136427084ad02821162077c28101dd008e28e80228b2b318c612406d826201b22c8c27f17f1162629a89d2888322e41f388c685f729ac10342c1809e2dc209ec0bf122103066878412807700ec0608a648077069408a8bb70a8a00ec0078a3d161a16040fe8ae48183069408a85890b7a110417d8aed01820d2458040c1834a045460385950582030409e8ae4818311044f085890b7a164451e81fd161902c606080b08493092449c431993f60c6418f831b062e290a4fdc9fb15ed34de296840a9a6b041407c8a209a67125c172834c9a4f14bc69346198c321762524c49d09a920ae2418a4916f90f8e5be84dd07c51706238833a86730cec2e0833887ef05a41fb47378e6e20aa402c48316bd182613a860885b711ec16d47378e6e173c4024d31883a1972505c2e508f6282a697c1e90525208627c85128e6f1cdc1ed882099d30bac22f446d82e2104a0d0c46d03412efe24c82a504c22efa49bc4f119d22f1249ac1bf13e524ce4998935094a24da499c4a1094624ca08fc5a1023d19e620b8b891966268a300c5350cf1133625186008987130c266420f8102083a5f0c41d17c134b669687a48bdb) (q (ReplayFast.packedGroup 6 0xb743d38005888200120e9c695146500160e980fb000a014c29a81c305ba104c2058b5502e1074e00281cb0726074c31d838c83a714d41c984dd0a26138c14680fb021206f4080829503b606a459982cf0c0207b40e98d0106d61a1c34589430d110dae502863306d5074e24281f106fd00160028b6304f6072c658863b1aba0b743d3800582020a8c0e9853307920efc00285e48793074c4ce847f0989074e08083c90e8a0efc0e9848511ee295446f8c6b14110f2647083c91a022dd21e4c1f1079123860f683c986fe2dd21dfc3c9077d072e08081ca91bf0efc2568b2f11c2237a47bc8f707922ff247bc3bf076e0fbc59543c98de20f22097cac7025e29b2475cd0910e602f4531431987720c621eacaf907aa28f234acac1063a2b12262c9f5098902fe05f8bac8c730294059819886ff09e42808294859f0b3c5aa8d2086d718e41e1869486d30dfc1b4831506d521fe5838a4106462bc2382c10900f10f2643f83c907761c1243fc711078623e23d4c2a30f510de61bc8a3b063628da1bcc31f06f121c662a887090f3121458a487191ee0fa4689481b81160d3a3d3cc7916c51d16297851309ba349c5bd83930cda070c16e8d5c887b11ec21e4681928201844e646338d0218cc1e086308e032f4c28446fd87f21032350c531174622e46718bd48be3106c2528bdb072e110a2e1c3930a622e8c63a8ce3144d15ce1e683c10e01075603b81d487bf178c2f989c9188631a20eec4ef094207721b2c2e310350cfe1ef8573067d0cee4ba8a21190d09060318d410482325a181c8b5189e0afc1b285c285df0bbc181874885df17c4177810106760c0c37e433b8676181431bc2d519b90cee43887a70c1e178c4e482d50e8a0bbc19d80fd0d42098c27787a70c1e183420c8a1f10f21d041e0863690e313bc3a285091306183c30a860d05aa0e4c271881b10e121e664e87ec90e3126c20c86a919d632743fb41d5928e0ccc24d847103a91d1617780fd10e230f43a2487187b20f7407e87428f4f142427987a7185521863bf873690b70224042823c90a710644dc89828d431a845dd8c5e85cb125c23182e51a660d541658b91066517c637182ee867703f403b833b066617c41658d0e8e8334e439c46eb9aa21cb2055c0a1015609ca372c69f19f2358449e46e3892e1a7c175893d185e3582228c2cb06650e1620c842d070a1142303c1c516b50c0e07e82ef8c0e0bbc37583c5079a218442986050606265416a887f13a221e235bc3db11d50bbe1778c090dc50bbe3a086e90dc61adc1c4810707260bbc36546e38e821b8c35bc6b707b61b92371c7410c0e1b8c1de86e7078231cc370474190b6181c4388c090e8121c642d8607079a357c3a0c3c50e820f6c42c485b8c0e0f141e683cb10e2216c6048ba890b7216c4ca884c90e3181c1e688711abf181416a8cdd0bbe213a438c3c5079a0f2c4388ba998e62122177c2d505dd21c6437885b109a0c0c3028ba910e11da66af87689a9b10746814c99820a03e44a04c618cba211608280f90d3e2502303c6071089254e16a895293ef08342528c4e8c0f181c604850d0c1e178c30282d5139221024b3c2bd13ed090e12181ea90370e4c2908867149a102a3f4c41912cd181e40d86070fd2041c39e83db10791fa628587e8845f120411747a790ba1dfc3d3496792ce2722339c4750ce529a632e869f14d130f61ed88629803142c39b4bfd872628141c5830c97cb105c5fe42cd861a0b341c9445b883a116a2eec53109910e0e0678382873f13dc1cf43ed819a17720bdc0cd02f5000e062800283030fb40c04aa98a5e13424fbc31d13ed0236126808c943f1dfc20c87a709e632724dcc9ad12cf0b540de848e903726e440d448f9a82123c30d481b82be1fa2381caf115fa0c5458341cb821209840e5466b879a0f0438140998132206a157cc531ab9072e0e582af12e2259c0e581ff008201e433580a5148526f65c38ceb0c29057e0af899f8936267c4c0c96710d70424434c4eb18a609f20afc15f08ca26f20afc7550202057a313c3dd0e79057e313844102bd05d65f5839282bf05d4313815f020e14c4350840b1a9a05c20afc53109fe0e2408385ed16ca00340af40b180fa02c23a5c46b14e905d6083874b0c4e11ac434819b15521b7c39e8175107d21a653a86f08e97189c23583030a0a1e943a5838909fe287c1c98cdb01f617b44da8c3c8e970f3436f46278eaa189c083874b07b621aa313c6270eab09e45e346278202189c60087550a0a1e945f28c61054614d42e789810e931d241ed8868930332644c04c618c6e21125f2c3c1079a1b8a3aacc010c4e1bc4083875496eb0a8c33687a9871a0e4c66d80fb05ba2f92313c1010c4d18de5ba860f0be612844208cb50f45189e60084ff020e0e242de839301f617b418283070f52337c61e80a10152266c0cb807913de189c1ed8636987b308c61e47a9854619b46118c608eab1dd43aa8b750c1e1ea42f98d528e8f0f641ee87728e470f7439146fd8e8e0f6c43246b98d720f6c37e47a98e360f743d445d5932e0d642ea4c01820e0cea1c6c2a309d60e341c58c60867711c4171833106762d945c8834e97d70b646ae470f97d61c3a4f0c4a113c12f9613e8c60974f14d44d04a6b90320f1436d47818f020f6c483485f85c6126c5be838d14d6) (ReplayFast.packedGroup 6 0x2e1c30a849b19d6110407d8515854a14d459c839288832e1c30785e30e9226b40de83d5054a17cc29982fd041622d419e800d0bc90f56025844107aa2e1c306860f09de0f6c28387cd083232743ca4507970e183c2f1877f0e6e10644d681dd0fed0f5602583d48883012c220445985c6170a220c493088212744f1444189262e1c30783df0e6e1dfc3d64427884e0f641ed8720884f1f241ee871e88071f641ee872487ab1c6c3bf872887970f9c3b3438f88d63472084c1090efe309a0fcc26d08d633420c9c1930a6a01dc0fc438d805a0e3a1c5c38b18a509161228d4e86cb012c2df432f8092199a167c0490b610abe0f88a6485570f8420140dd8ace0be2039c07301b90aa66318290842f25c452182170056168214bc46519a10a462de83891a2e3244085428f82fe0562137c1d71af1097606c823e845f126411f41f98882103a0e8c3771299072e41d883905ea210a0e1c1a50b0204520bac10f02e906ee27681bb166505d60d7860a82970b3c205410982120f2c1de86c282131b141e287c280df1d1c3bd404b80de1d54037804b09fa09e422c829503c6109c2fb81f10a2903ee3c083dd07b21dda025c107009607e40a5867b00de03ec2fb81c3055d03ee08480fb00de140c6ba82790a3a109c33180270521052e080817503a201bc608814b045e124c0fc81cb0a620cbc15583548397040402583bf039505d60378c11029608bc24982790bee03ec08485210a3a0a3c26d817504ba09bc0f38493052e124c4ed84b7009a02d429d426f892607fc1378bf5009a20d41aa425d83c609720bac10102120f520a5c06f04f2052c28181010bbe35d415481091aea09e42fb838d1a8d052e0a581c30212040402581f906ca05d428f866d17e105d61718c9302e913a6512852486cb35d40258933095a21e20a5c06f0bee012c0a584e906ca2fc2274c06f1aea0424080804b126612b460884851a8e2a4c1f5829f15bd0a3e13c85e5051e0a54534838d83c6109a1b7c1ef05290b3e63e833885230dbc037404b933e012a0afc355009202741a680a71739012e6ba804a80cf00dc007404b82be01bc13c829100ce012c01382ce809703ec08481070a0609e41b7802f05ba109c62f85f7009607c414a436f8a0609e4018833783c60a52033c291092607e4083822f00ce0cdc08086f080cf0a44083849303f2019c19bc53102020cdc1c64067852201bc083822f03f204040cd836f010e00640128085014202a403c812100cd0dbe083849304f204241ea836f03c60a5426d81c304bb09741094427821203ec343433784de1772197c09d01aa1772033c3ef00cd0a5e29084c903ea2522148c15f00de09e4148850502020a5c154c1c305520b3e014808b084e00344e642a9838603ec28182790c0a0b3c0068976852f0e2408482790bee14744e683930592109c0f184e91a8e080419781fe85230404037827905220a5c0438089004a02a42d081f115110a5e19b82918a0e0404037850504f2042407d82a9052202a43198121052e2df2154c1e309d20a546a381ff040213745ec42918a0a01bc2838101021217dc29081f905222fac24286f11a8e0aa40f3820904e60fe420544e998ee13a40dd450782be1a240fc81bd020e13bc28387568d1301bc08381f90a0a1d4c2fb836513a51a1e28e85230cc6109c01884ed0722324a336c40b07f20e32331c2dd13b2219a300c4f309e223ea283c50718ba183c2f1896d115d1146228834c8bbb276c2ee42af87120aba208c49319f50aae155804d06a2034c208436f9aba0b74148428d808e01e2037c28d00de1484415836e871b338c5b8429182122fa2146c1f910720a341b78291071a07e45818c6b0202210c41d86df098f0bd4262c3c315f1110664485d8871b0dbc037852112bd0dbe0fc842285570b141b784c713890aa62908b5708250a4614681f90522108a146c38d00de07e415482ab0a460404084828d07ab2e4403c83d506a2029c68c428d851a1b7a1eacb9106a90e360fc806f0a42112c21142b1961a2a7c0968a70852314b4410406f820e01ba121c0a5014e12d20cbc20904860812037c10100dd05d6599817480df01bc0e881c303f2198c158406f80de315c148406f832e1c1403780a107aa070c1584197871a07e405480a1032e266c4f786de88470bbc42343d590d20a421c6c33710d60a421bfc0b71aed0cde0e181d1056335546ae42a38166028c139428d833632fc4f7427d82ee0cca13dc9331625072e1f781ca842b35ac0ac41f996ea07e43aa827b051a00141718b7d0f5213741c580ad052a05dc0f8833683f3177c00241cb91de2c2a07bc3d91229001610a800503f232c2002c005020219b407b801f042a2d5c6ad8078800b072c10a800503f307e45ab8158800b08545ab81590c760ac45b18215008609f426f84eb1722001406c81f300f2108c09a82a307690ac610a8b5703fa056210ac107000a2dd428182150a6a0ac2151c96106fe0d3a10ac015000a264c5ba8c11054632841c68b75054632bc2428cb10386001413c89cd05a608543ba84ad141d0f264998b14871b057c5f8436b991e0c2c1b583b286ff014461143798f120f6c487436b816a08e2109c2130375001608080050e0a02843d442cf81160b146ae427b99622dd20edc37907a900160e5800519622d8c31d827b1aba))))) (q (q (q (ReplayFast.packedGroup 6 0x238c4ab81bd04b10d4e637888283bf012c4084141837a280a00bc141002e220413681df0aa222f200bc88103be22f400b8d2b109102be25689f8802f005c46188c5015e22fc5c3860d028e18542a184a3187e22042b78591049a2f9c45d40178eb602bc45f88c3094630fc1a988c5170e005c460435383be22f423c8b5f07ba22ea00bc41b0c1e185430685f30ac2051c4e184430a520f4400b4335936214220efc0af187e22fc33f867d1102077c46285090efe18543db8543054a0ba45e788c285d32e3c25184bd195630620efc277015e22fc29789f3037e13443db416d88fe3472057cc05015d05060258808815f02bc46183530432077c24e867f0cfa23142778c190c22142430a8543195612f2057c353028222f40ef849d118202bc46284ef066a14240de860f0be6313c10582fd110102be1a9826508ce077c255835302da22ec1ee875b055a026c4b180af05d10d4e3db804b1012050445e877f06a505060a0884886a723144e0888083bf301446281df066a22f426a8848866b230420c89e883bf301446288c1009620240de8d31117a06fc3db84ef170e183c30a89830be60b5424d81df08d6230c2508ceb1a7a31a20efc8c51a6222f416a82b903d2115c1dc81de85b30e5c1ce8a7685af016c04183611779004615c850100210a261448b3a80230ae400889b51a69004623581e900222bcc22a82e305da0b741ba8ad3136a337c643401188d607a41c984e309d62b4c2ce8c4900210abe51c8299947e0f5c51642938746111a0d5c1ab00960762147c5f7171107d60df81f484f714c42498441099109ae29a8344842f06fc4d541f580961fe20f8c20d0d91079e0f381f10f05079e07e81e683e30e2c356838919b607c4018804b029e042c43a8061186d07c607a81e790ea177c0f385c30719079e025882f07120e4c16a8c091242336c1c586ad021624a40f387db179607c46a0892b041612842c141e7837e079a0f8c2651796018a0f3c9ab125107461d483a3035d060e224898a82cb0d642c9414d8ad22ec41ce83671a0a28620a5c03900d2023c0628a96824332041218b6d096901c603884fd0b4213f430586630127345c0858061053101c60f186630ea600de288800f801e024c00780370b9e048403882d6824300dc00781e90a6a104c167814b055e0d3a01bc00f006e04840f9809282430854007803703c601c429c81591a2a07bc0fb8d11029a0fac5444037801e00dc28081e90bba11c42d08261040a18cc0ec4037801e00dc049ccd716f900de01b81f503c6003c049826b04c2179c171833481d733bc36440c7895a0fbc477827a8127041429c403782b235ac007815901d604840b28183041200dc1168a88806f00dc05a828f02b2086468b8177145205a41718af115ce290457e8b1114ce00f406383670125060e0ac8d1503e205361678b5c8243003c07582a503ce34540ac8121029a057410b823a829b2d6419c412183e22d740ae8b59116103ae68a8159177603ac05a828f1a2e2714171835281d705640f18bbb1a2a03ac07c810500620b641aa40eb83ce2d644588cfa806f132c0ac400f81d614d420980eb0306003c28081e91a5e31fc090400f96ae03ac0c1853509a22dec0e8826d090a00dc0a68357001d074629a84d1032a34540e8829303fe04840f6c02b003607620e8c1e303ce02e40e889e3090a16fc104403780be0a4a007ca4100aa2c1c06483eb03da2b6455c8081177200dc601800f1a122bf41f2cc6b10fd03ae5bd83bf07ca0a9c0758bcf13a50f965bd83bf01d6274c13681590c722d641fb8b0b0a4e12dc58740eb8a02168469785b101d609846108a87053e2b5a1e5c3cb0ee1075e21081d707250f2e1f283ca8843126421081c90875075e27381d7166519b6281866c8d0f0f9c14b4591982e0ffc5c445518a6627ea14bc4f717b632cc5b4425b8aa2318a0e2c4f309e223ca0a0c465083a35c2077c465083a13540f48af306ea03bc12d84b281df07a420e850108ca13540a080ef15e60a5c0e282c31a2a10da288c38b160235cc49e446189fa1184288851f1426281c28c841d03d227ac07782c303890ace5c88450815b31bc05680a907ea252a12cc52f0566018c6a08259042d15461c485910aa119b6140895085670a9c1594667890632ea331c38b1ab118ce23881e900e2013c10245c38502038c2e1460b98a2336a2fbcbef13f917964f283928bbb11c468045c383d22f222dfc04f03b10ef61ee83d9077a1d9a13ec0a704f916be2d78252852b25c414a45b183d214040ac8d2f18fe341a1efc4a107bd08d604482348b4309fc19b45399ade2fa20eac04b0bbe0b8c5be8d3b03aa2eda283c539132d0c6618c834c85730bbc084c04b0211061e4c38c6882130f540848b870c1e178c0c382d51392126c04d87370d2626ba0c3c3d5140204261ea82a70212061c0c582b9092614cc2f28b41020a0e4c171807900290ae62838b7f0f29042608485cf07a904260848b8705aa183c2f189c90571042630283d5054e251408442b98e6e33cc3d64109970e13bc1ea80fd02123004307859b07aa0a9c2838cc50942183c2f189c905aa18542a185f318d212fc19e824d05720d322b3c4d90a490f561ea82ee8a770b8c28a434f85c6102c1c98413149a2eec1a74441893a0f7a1eac4ef0e92260c16a83d5054a) (ReplayFast.packedGroup 6 0x2b0c004814f021609e408f4009946600d4061897b001215545668bdd08a62b040e98ca481ab28cc01a8051072a26ec16382c9058a0b0c4e58ac31582074c67a8b60817f014414d40bb872a25ac1618ac30cc22b0204fca1b15950256519806b864e2b1a022ca59018604a4000804506260c541918ac114662b2c0fd807903fa2ab400f8abd044225fc4ee8559159a14fc128404594b20b540228095103628cc01e806d152a024c03585b90a8e154c1ee897c812b01145198abd14b2067c2aa85c90b0e25fc50a8219043a2ab41248acc808b296404f801f008a2ab4565803d012a07f455e897f0aaa156c2d9853d142a2b344ee82531581027e52c8129000201e45658095865a2b1c2bf8ac081270d7c1ae8acd16d62b22036c0dd0252104c5198001008601e417180e30252181466c812280670e4c3028cd7188d001e23e825280030284051800109be02fc06c8a5901a200cc0a7800702520fdc13c80490125001e06c8a5901a228cc0038ac9017e2a545628405074e02ec0be8b928067036452c80d5157a03445198007159202fc562835d074e02ec07885790982300c04f8abb159601b40a58ccf00d22afc5568033086a08b40d5406d8002036452c80d11466035455e8ac5000e2b241ae80bf01e2130404f8abb036e01b407680a3014a04a41fb82790092084404a810a81e3001c56480bf152a05ec56240d9800e2b2405f8a95158a10141ae83a701760df42e584c102f602fc54a80a3088102fe05180a5014e22c452c807d01ae28cc01a8ac5000e2b241ae83a711d501b656280071592034c54a840501a202ec09581790af2300c0364007800e0fe2001c39b0005001e0008ac5072a001c55f80bf01b228cc04785450a962ec42b484c10bb62b041d58ac714da038453e80f1025a050c54a412d880e0d0c0a7814481b302fc0038abf072a0e9c56280d101ae296454a8ac7080e03642aa857b079d0366562897d029e05445118a7c817f02fc06b8a9501b22b041d580dd958e04b453640d9800e2afc0688a59007a2b141ca85db0b6e154c22340bf872a001c55f8ac5146602fc560803912cd02fe1d5812e80db28cc1d38b92800f2b14003835b15820d7c56684531595019e2a58b92800f001c52c8067152a035c0364073828629f2036ca33006a01f41d380bb10e5019e0b98067146603640238159158e019c51980d9000e296403e839500020e9c56280a30142101c0368129025a29b41d582391582018402d82bb01b901b603e80bf0cee19c4039862e80cf001c0c18a58800f2b1406880d314662a540368ac68003000452c8ac7000e28cc0698a9502620e9c5c98ac50002296456380071466034c54a8131080e02ec0be405386522b2a000c00714662b1c0008ac50146014c55f8067025204bc2bf8ac10756017a033c0a1014e0004052822b152a263455e800714660e9c4bc82190442087455689391575014e05080a7000202941158a95131a2af40038a33074e019c4bc8219044208745568abb00a606ac21a8aca85270d6456140678142029c00080a504562a544c6800714662b1405189bb025204bc02f80e3075a0eac1d2810f0582019c560422b800e28cc0c1c035158e0e9c68585470aa6110a003c0a301a2035c52c8a950882034452c8ac505262afc0038ac1158e035c54a80d9157a00041d3897d0aae156c260853d142a2b341158acb025a0cb40c183ab14d90a4e0038ac10002029c4dd82c306560c241498aca800f2b141ad80d7152a2b1c1d380a307da17242e38bdd0aa6111c00382f9072a0e6c536813500bd111e0688a5901ae110c54a4067957a2ab40338c1d12fd110e05d80a308820242000cac5159200042008ac680cf28cc0338aac833f300c0cf4001958a2b241ae844314b20344069844714662a5456283a70176104c0004447874e2b1405d837c800301542e485c51806165c000806888872b14564835d074e110c54a80d7165228ca221cac900fa2b141ae83a701762d140b983a700aa28cc03a840d0d050e9e56280a713760c4c563832706420c6c5198abf15822b2c06c80d101ae0b0c2298abd14b22a541848acd0976101c22b8ac908aa111c22183a700ae29b222bcac5158e0c9c51980d9157a0c6c5608acb06422afc2298acd06be0c4c06b8a95080e034452c807d097602ec2e68a6d00ae0e0222acac5158e0c8455f83271466011c18d8ac10586028403080d7152a101c06c840d02b220fa221cac506ba01f405d83808883053c0a88bab14f910e60a28a7c884325e44bf8219043a2ab4124c2491575104e0988ac687ef08e409543eb8136271a1e8c4a11946306a1b5c4ad16290a6e030829a847f126427184d909c2139428e81cf08720dac0068349047e07f400a43a98bde26a214acb9b171503de07b88b284530b6c17840f781ee173c1d440f781ee249210ac97104f232c411482950a0608521d4c78d07b624521d1c4f70942302a1b5c43b0a3613b21b3c847057221021b0c04b0e6d097e36b84cd0db5096600e8ccc831700c40308c6c8173097c0c580b883bf222c002881103be2dfc47241df83be0d8412c86f886c30d8407e876286c3212c637885486a711bc647425984b22152170c38909f61814170836b0bd9096612c87c104ee222c69588db189a238a12cc259122614bc445425986a609dc094888b11b6)) (q (ReplayFast.packedGroup 6 0x21402485e71302042a019c00b157e004c0018001137600f4564840902d22b1402b8a3300a600cc52c835f0bce2b34118805d0bca0cba02bc0430272012c085403d807229f4563800307f600241cc8549169d00e60a18039081a000a01cc00b002603cc1c940358072342a003c00b157e2b1c009800307f6002418b839301d2001c536839b1992174c2b4814d01c210e4564400780160e4c0748605157e0af456383170012132c54a8cf115922c5c09a8a3300720314003806880172b1401a8ac1158e0c6c01e80571466032400580c9158e0c6c1ad89e70005015e5608ac7063604bc1718016807b2b04563831b06b6000c1fd8009072a0f3c2e9857b176217246528ac306922964061837c806b0144563801300060fec0048001058600d4519832b00f204d453680b1158a019c1e780170ba606042b48bab01a900d6562803d14b200d4029c009158e0c9c2fd854f0a7a152c26085470aa602f4009800307f60df41ae835f06b22b245668ac3028a022c2108a7d157a04f40498a94807b2b1c0048ac500a628cc06483270a0e00f2029cac50586014401a808500022b1c00189bb065601e45ab8135081a08cc371839114da323c0338a21190e1e9201ac2c300a22b1c00183fb00120004015802501be038c536803514b22b1402980b1022215c429e803d1466359403c403d958a2b1c00183fb01920c9c01e405380120c4c1958a330192015a01ac2c300a6038c53680e514fa037c563800307f600240588111178611342bc854b027a2a545ab8a330bf60c9c562400b80161722019c00307f60024686808e802700240098ac5006629640ae8a9500060fec0a780cd02f215f429e8ac701820fb45b28ac0802700cc52c815d152a053c00183fb00122b1406681790af2300c01a80131466074c5c94013958a00d4560835b006629640ae8a9500060fec004814f019a05e42bc857b158e103418d801314da04d40b7805f072a0f3a01ac03314b201240008035011228ca01ac03314b2057454a800307f600240a78ac5019a05e42bc8c03006a2e4a01ec34905260df201ac06b158900ce0198a33006a053c0048073012a2b12019c033157e000c000803d152a062404f403d958a000c0198abf007a0004563814f07f600240488ac106360d6c0098a6d026a027a009c1790736004c2bb409180a2022619580fd00f100ce019803d81862b12019cac705aa053c0448a6d007a28cc09a8032807b00f4004832500e50226044839507360e645608ac906e600f40a7800307f600240488557098205e40b88a94811300f40a78341029e000c1fd8009089a1304070817914fa055c54a40738bf602f42d44013976215a417c80130221015e1a485d51585002e51980090b59000e0048ac5158e03640018ac1001629b403380571466032403982c301121bd408080fd027620343af817301620f3c2e984d70ad2152c07085fb199e15d40aa40b1872a0e641848373159102260018ac100e60b0c56280571466032456380d9001629b40338009000226ec2038401152a2b241b9816906120e540968a7d01c211342a585fb199e2964556808502ba07444ff819880e7015c5198ac5158e03640018ac1001629b40338009157e023c2a285690112101c0958a95072a01ca044c009011e153c29e854b09ae0f3c0b2839501b9015e5628ac701b2000c560800b14da019c02b8b57152a0334203868515960e2c0fe89dd157a2b341c1835f0a81019e02b8321064e2afc5658a3303f607f42298b57155a2af45668a95019e0d7c25d8407016229641a4838101062b0a005c0d9158e2b14000800b064e2f7c519400b958e2b1406c800315820fc4564840100121bd407e813500ce28cc00583b880cf2b0c56488c70c3e329a005cac7158a0c9c0018ac101b200241ca83ab1592100437a83cf0266135c0338a94800703645638ac50012000418d80ed072a000c091840708022a545648b5702d20224099831114662964318819901e200d40a78abf017602fa001c0ed072a2b1c56280d914da000c5198b5700162a52001c009131e000c2268a9500e70384039412d82ae288a091c0ed072a2b1c562831b01b2002437a83cf026a135c4c78a3281db2b1c562831b01b2005c1cd80ed14da03f42658a95080e334a06ccac7158a0c4c06c85df05c62afc0968ac1066604bc078812314b104be1cd80ed026a29b2096c009065a28cc047854f0a7a04ac0b28ac305961124566835f0b25048e1718abf0bbe03641898ac7158a00240918ac1065a28cc047854b09ae0f3c095c40708022a5456483731699048e1718abf06262b1c562800905e6176c19985bb09ae0f3c2038401152a2b2409c816902ba3392078c5db007a16ba06ccd6d01b103b61cb839b159235ec53640d98bbe036206ec3b91585036600483ef0e0e2b2206ac0e114f9001e003854680130024562406d821601160748392801300240368a9502520114020804b059d0226024815d0bd600145b04045801201b454a8bbb02ba28cc0228129000202240b385eb0a2a0662022c00900da2a5400089bb025205745dd834b056e059c097400980120114044c12f146501160228abf0252000402386028013002403684cb152900260368a9502ce04a411c866d072a01b454a8167008a2afc52c8129000201445658a1b01aa02fc044808b1576) (q (ReplayFast.packedGroup 6 0x242c35180f305c904be35b876c81cf039c097813b01fa04f41e282e3020e280402b87c30efe09dc3878b8108c6071209ec6ff09e61424307859b020e043209dc50507b203f42ca412f81ce141407e83be81cf039c1de87690782334c3088775094a12843be874b01f5039e1fe812f0eea1dc43b484ef07b60f0428486990d2e0edc30a860d008a15840a3887101ce29d4234877c825f04bc1fe8cf70136126c09e88f106aa18dc47a412f968e0ff4097813b0b4a04f447388f507a60a8408380ba827b0f1407e870682770ff43ba87710ed20f6c1e086990d2e0edc02282e310e2124c53a841108d20aca098c04b017504be63387c8825b26b439b412b805600946b2406b85d601ac5804123935a012c0df801e8223012c5bf801e81631bdc05884290096036400f40b1822202c455486ec81631b04025801f0182048c05881de824704445bb86e0808b2e1c2508c450c2a0f743088543008a12f2088c04b003e2dfc37d410d982a007a048c52d012103ce17381d681e31a7c28840ed806a20da074ccbb0c31039e27a85f081cb146412d40d98182035469480d881c30a4401b40df981a327c0de84150cb903665bf868d0a21035606089650cd2199423a847908ca077c42b8851170e2e3c30a854301aa1cfc5c386150a862e3c6928c1707ba011206ac3e1182e20e41ff8ba110990306060888501aa093c06c40d581b21ef406a88dd0f4a13bc2848a030c1e06f42f981f911ae269c46c40d9909e221446480df01b22dec46e40df81be0f8444281df132623746ab861081bf213c442800501aa237406c8503119e03761c48535081e16f45d08b610765036627781df0a1218340a3801718e2236206ac84f16f62212060c04b101d02ee060882f100202f4416853300ae3094413838f0175030640080bd105a05b402b40bd8e6e015c05e8057148a20a43f8880100ae2efc695820b032220ba05ec82700ba1cc2047c4170946188431186250bc616142a189fd13460c5425e405780ae20bc05e80d5105a1cdc414849f01820dac24184ad011e264c400408f901a209c40a808f052e25a41908c8a81ab015c602882e8183015c4178659018211843f840c180ae20bc23c8829017a20b439b849f06d502f602b882f16ee1fc202bc0bd105213c43cd80c1105a142430785f300ad03060608730819302f405d40c1817a20a427886590a12183c2f980c30182209a061c491045102f66738827017a1cc205dc829170e183c2f987330a0a02ec16a8a0101831e6c4fb8736817b2e1c30785f3017a1e6c008882d017f354c39b40bd970e183c2f985e309de214c39b40bb93a220ba058cd53037e348a04fc2e30bbe0d3c50b85e717761bf204ec533184902564a98a00812314bc41f405388f6014a033c0670f61022e1ec870c810b125c5cc406989220b6a022c35d019e0ea200fc01f0db601a436780910daa0214368836d09ee011439b40858116025436c846f00d21b3c00f86db01221b541bd862d010a095436b851f0a32353416f80e70c0d025603486cf003e1b6c04886d506f6022c21f8095010a1b5c23c8cfd05c1025627a80690d9e007c36d80910daa0dec1b689f08123022c296896f0d95023e2518be50bfa12f2045c6dd00e61b5c316851080d3022c36e807300d21b5a045c08b0da61b52045cb851a6e1b641f0808b0dae11dc5af408b803e1b6c5c486210bc619e44fe82f305aa2eca00fc08b01220f8c04f86cf0dae023c00f40918dba01cc36b867305d6117c36c8b870c1a051c048836d19721cda045c6b5012a331a00fc313012a1b54045836d013a007c4b183ef1439027e2398052813b1b7417880730dad0256249862d0ce614c436b80730dba024e69b823308fe130a045c08b185102460478c090dad023e03980908117022c367808f01232f8c36e408f80e60f1c36b86730da9022e62d86dd00e6265436b40858da61b5421484b90c0a09a416a825f08de1b62039c6cd0a0a0ae404286d90e6e106403986db13d206f40fc407380e61afc044c2a50e6e126c4de40858d9a1b745e286150a86183c2f98737083213c459e81bd0c5618a404284a50432122c10582fd05d21b6a042c6dd0d7e01ce3668109170e183c2f185f30e6e10644d681bd03ba1b6c0fc89f70db101ae027806c80d318b421e406783ea21f2032c38b1ad1017e6b18d1680bb126c1f54057985a1cda029c845171901161bd861c8073260c39b40358e8200e4418873709de00d44c182d501fa1814535403980721d0201ec2eb092e03fc1c586e506aa02745da834c806b2e1c30785f30bc613bc39b814f007220c415c89c90832214c16a879f041a32d445a89df094e0afc28081e9006a183430784ef07f6181419f8819070e182414e4039970e18542b084ef0e6e00d46398c09102220645b48ce7106500d641683d9104500ce18986a90c0a22e462f83b900820da200fcbf9054e1b32009c4f10e021112005c02f003e0762004c32918d5001e481822e80070aac52b8b268003000c00580071582000453686050726132c206816f144d0006000800b008900060058abf158e00041908ac4800304340038ac10016004c00189bb007229f401980011466010c025810b0c0a0e4c26e84eb081a0dcc03b8d2080032a540058abf158e004c00183fb0012000403280350276152c260813d14b2) (ReplayFast.packedGroup 6 0x20603e87150e2e06f4025801f0d920a2c2cf855f024501f60de804b003e09c4377807d00ff0a9411f826a80fb1b242fa87170ce61c646168ce701ed01ee058807b0a1213bc058407b80f601fc307804b0be61694073891700f901fe025860f0b4a24ec058850501da19cc30785a51276195405d407b80f604c4025864e80f702c430785f3021e245c03d877f06c101ee05c860f0b4a043c040860f021e178c03d85f3122e169403ec93b0e6d01ee04d807b00fe020c03e8d1b04f232c40e381bd12da10bc32084150a0213b408c8a8514c2056c59a409b8136032208cc50119060b440184081885201fc03e80811276191c68d8cb10356296c53f89d702b6162a087c04b0c1e043c08c87370263183c2d2893a823317cc0588081032224fc5248640821f169402580e79276196a058c0b10173012c05c86508137020c03e808108ba026c4aa80e712b102c603980b081cf2e9414a40c996621172058c0b10c860f6c35240b18d62012c32f80b10d5e245c2fc856d127502c667b864d0d6202c403e80810096197c064858d11aa0892064c0b101921abc33986b3010602042ae848c819301f40408564816302c403983d90d4902e62d3893a816301cc35540398096032405c80b102122e1c30785f30bc61dfc2778039025a1cdc0de842b03ba1ce40fc89f70e6903263bf810701922e1c30681470c2a150c30785f30e6e0f641e889f7006a004440f40e187a21cda05cc77f0096312c40040b18efe0f7409840198a66039c05c4015836a04a4087801508d611d41368533179e093c15382590b7e07fc0f5824b0161005600a846b090209b42998d15167e038400c8bd6821f09b40ac81b5090204a402080d71436317a058c4930991021e60a80ba804727bc0ed80b0800f0e2c003802d00460c4430940238712177c01183b11909008e5a88c84800f03f40168389010e058c08280f902b6055c00384fb0c0a0ed401182c3028600c4160851f02a9001e08380f9020a021c07e85df005a0e2400384ff1442043c5e080151a060a0c0d68240821f00b40ab81590845001e302810f02ae041407e802d02c6177c0038c09090a0ac40588bc10b1e25846424007821e055c0ad80fd005a058c04385df0232116c00381c904dd0466256848502b20bbc1e4410f84ca12540ad890301f208ec087802d023214ac211411996860a54006410f8a66099c30b82b4804b009c0128144805b177c08d802d021e05440a68503071204644e681af02ea0b4c30d411b805a012c154411986de0052016c10f039a05340168119004a046c3024119805a126c0a682f711a500b60878119009e04ec0ae8029005a00540fd81ef19a9057658d80a71312005209dc305060e2c6a08cc14d19c2252c1b985df18c60c1458d8ce10712113c5c1410f821e04642ef849b0c0a0bb409d410f8bbe126c2de810f0c0a04ee481885b029a140c1c483b5099e0b0c1b98c8f1636046e1c489cd067634d409d410f9206216c0a685030712046c302805102960054087803103723504025814e82ab06e46b34151922216f40a68389047e2f844e6841f120612640e7885b071a1a020a7c13b0215053613f82810712126c17b80648297010412e8078828b00c44cc810a82770b8c09d414392062cda09dc12b0096170c14840e782fe0ad206ac3e50b1d01ce297851708fe012c06a852f0a2e2dec039814301aa2dec09d852f08961fb428b8145017a120c3f582f501ce19e20a2c0d516f604ec297844b0fda2fec52887ea8287012c06a8b7b0fed03560a2852f0a2e11fc0a580d5027614bc28b89c10896120c23c8c6b018223f417a84c50e26050c48f86871261052e16a80d516f632b45548a0d0f5d0356528814505aa04ec0a580d501ce0a3a06ac52f089627040a28c6b029a04ec5bd80d516961ba4263885c829714bc28b8479028a0b5409d852f1382112c5bd814a829b051416a813b0a5e145c4e0844b16f6120c23c81430297052c20b89fd051e13342f0854d13460ffc552414b81b221745fd886e828b14bc4af413b8a5e144c26c81e10275050e29789a0827714bc28984dd07260b5409d851713822dec23c8877141a1eaa09dc04b13822dec3fa40f38096205a073c3e1129901ce23c87f280d7012c01a403d80d6039c01e8c7301fa03cc1e6813b05aa041c50080730efe31ea09dc0e7007a01ac07e8c7301e6337433540f381620f1400b406b81ce00f463980f1018203f42b9403d807a039c03583c509e60f04284860d028e03cc09d898305aa04f43ae86a10746077a09ec1d5013d04ee09d86ba81e70f141ed80f30e1204ee080812f96fe1cda079c3db09e6142430785f30bc60f041e28983135a245c01f8303041603cc31a86f308b2011438540f387aa0f0408080f3013e1ee440540f389e6260c16a80ff0a12183c2f189ad037a0e4c27384e309ba18341c282750936324c6b281e3037501ae01e80e7025e106403583db09de1424307860d01e60f3435c8101193a204a079c68f0d22005c22c804511d901ae097803d00d6012c397406b89de33b201ec06b01e600f43b540f387b600f4474406b81e6039c1e0806b07b600f4060869b0d3a1164022890c80d701ac31e875d087a1dca035c03d01820b8c350878707d2319201ec03d009601aa079c12f078a0f0407983db0f0a00f435d40f39196)))) (q (q (ReplayFast.packedGroup 6 0x2e1c30785f30bc600b40258737010a1fa440e4063813a01fc03187cd009a2e1c30787cb0832166c306828709de327a031c04d00c61dfc44f407f80fe01345c3860f0b36303404e407f80fe00b204ec06300961ffa042c12d1039018e042806300962074045cb7f0099018e01685cf009a0214025806316fe043a031c02d04c2018c69f804b01160132031c04d02820984031802c810b0274026808500590276016809d0096195c0618822813b01345c3860d028e18542a1802d0096027463081bd140602f204ec04d005a012c1538535031e32a439b8085940601fe0de8c60809b1a9c016804d123601fc061890e80ff21b4026891b114a14cc03f84d10fa101fe01688a5009a246c15389190a66124c292820d1a96209410a89ce809b013448782eb005a013448786a7193201fc016804d121e33dc3e88919041a125c21d8b21086e229401682a7002e013448781fb06c609ac484837b15a901fe0268085121d0136016804d0fa2012c412827701c1013602e8918805b00b403f804d114901fe5bf807e81172e1c30785e30259020e42f809e80ff012c01687fe809b00b4026852d12de20f2026c753005b01cc0418b870c1e1834277859b005a01fc04e804d0f921dfc480828701bd013604580d90a46032404e807f00e6020c5c3860d028e18542a1860f0be6166c60d8c45094230ec1f080cf06ba1624026833d091a122432584d3172e0a1206cc0c90a6a01cc041808b094232da045c09d00fe03bc04e807f00e6020c025808b092635140ca8d17009a27141b889e28193032404e807f01dd032604e807f00e6020c3e6877f121502760258737009603ec0398083170e01fc3cc802d0176183c106809f013a00d4339881d04da09ea04ecb870c1e17cc619881f0a0218340a384b91836347c1f0881d01ba03aa03fc07f013a01cc5bf8082813b03240398083170e183c0258035013a099c40e827b0e6d01fe064807f01b201cc041804b16fe207206cc07301062e1c307804b09360f7c09740c981b20864016807301062e1c30a85430d2e093c4838527097a032425f40d9849e00b408680d9120904360398083005a2e1c30681471836241c06cc53509a100b6039808307f604340168611093a2d4c06c402d805a0fec1ee83ca821b0fec025810d01de1cc2086c3fb00e6020c025810f084e0fec039810d0105043e3cc8039103900b61fd804b0e620fec039808301f600b421380ef021b1dfc03740ef80e6020c2778335037a0432041c04b01060a945f880ef04ce26fc08740ef92362fc404182a50096209460a859f093601fc4878ceb1231020e077891b0fa21de4025882517e219cc48781bf181a167c2cc82ff0b46020a077c7d117e2027c25c86a70096209407d8919094204640778d4b121d046625c84ad055200dc58a86e3090903ee07d81190e860f7443141198232012c0988123002d04c617389951602013c0c9806c82470464277804b0fde302442c83c10a1504661ea8864821f005400f40fb80e621b2070cc4d123103663ba84a101f5030648e80390fa902be1908016812b1294607404589461e3a00bc01700e602540228886812b301400b4045808a02540ef404581b2005c69684a3097210fc02280c101c20ab4057852481c3098c4b780168183005c296852f0e9e005c2978cf70182017444440d981c2036413b893481c3012c00b87eb16f61fea04ac5ab002d01160228119012a126c02287b31a96222204ac497018101160398016807f033c0a44017821e012c070804501822e1c30785e3012a04b439b89c9007e2e1c30785e313920b5430681470c2a150c2f98605002e04ec35081de812b043c02280c1170e183c2cd85e302460254098413b9392128461d83a3030d04c60878045018213bc3bf8b870c1e183450587be824713bc5c3860f0c1a048c5058760824713bc5c3860f0c1a0f6c50588ca808b043c070804508520362022c67303be012c329873702460114396412380961cdc33981df023214d4153818f1951046602587fa81c3046406c804b01760f6440540bd81c202f208cc10f170e183c2cd85e3009604640ef812309360f7c468873707ba02543b04123970e18340a386150a8600e43df83d10f75046608780391462043c15c8b870c1a183c025802d002e00f42798289037a046446883dd15561d8208cc5f30bc6214c20c8c9d0dd5043e44687650b9e2332040c6490102086c52e410d892e1974175815e81e7225405cc07301e603dc277803d0a15004e2518417170e004c6928bd10c2a28442b08543180e268c60b835b019e02e2075c41d01de11940148bf281cf16f40a7860480f706bc2df404580f60112064c07b195502e603d8984816301ec5de4099809602645a3409b8b7a053a04cc5e30b363034096408d884a304a045c7cf0efe2432041c919041a0a840a9822681031924046821f156101f61ed8790803f007c0458710803f007c377807d01020a9c29a834509c2197200fc04b003e1bbc03e80811a861b2438b80eb0516167c17f88d50445020635e807d0e2e012c00f80810d9207c4041859f0b320bfc2b185a318660a8407b81531a622b3c38a408380960432040c49b0dde0a9435e807d0a6a14ec59b8b310e1a04fc1a38099029501f6377853501020a94025801f037a1c5c03e8715181a167c2af8b390861) (q (ReplayFast.packedGroup 6 0x338467e832901c902660088099006a181416a89c90bd215ac60a806c813300b400285cf07b20262022c0450f1500de0398036813f005400f403384aa1464665400f8066003a00bc315002d025618d801681170c7400b4089863e005a042c323002d01d61bd801680df0c5c00b4057864e005a029c3c3002d012617a8016807f0eec00b40298052012200ac04b002900e667e80e8801f03b401a80950072003c02b403980da00de2e78004801f00c400b837b097a17fc2f98d1f18660044673809c800b03c4008808b000a00e401a804b007e09dc4ab8c4d037a01bc01b800f00a500e601683db006e02146b28039001b09fc5e34005805a0f6c0298089005a0f6c03a803500623024008860505aa001401f82770cde01bc006824680eb0e2c01c84ff071230d201cc075013a00e4604860500220b5401689fd07b61784037855d13ee00d201cc031002e027401c803480ff024c25680bc807300b41ed809f052e00e203ac02d07b601fc03a824f00a501fe01683db0062005c04e80f1002201fc04f811b006d02f62428b2281730b645398399163d01ae1988703002d017e06a8016809300bc02f4035806a01aa008c0110091007e008801e80cf0044033409f80222aba04ec01101ed026600881e6812b00443d04093802224ca044c01117e1021600886448107004433d407d802223fa03ac0110f2501be008872680db0044403406b802222da034c0110fcd018e00887da80bb004443a405380221d6201fc0110e7500e6008876e806f00443a64035805a004403e80110b9e0134494403380c603b2008c0f1170e183c2cd80330096004460a8802806701d402985cf174e00cc025801101e218fc01b40338096039a007c261009608d400740138f160f744914011970e183c2cd8c15170e183c2f1804b025a06f42f98737002210644e482d5091e1cac0258011170e185400980890069004e152849b04c2012c4f1849d19361cda008c011002600cc01c803f0096005436387d7197a1c8a01fc04b002a3514363403980962184019c01102122e1c30785e3135a06f46588013002a00cc01c8427197a0442019c013002209b45c3827b0c1d004e5c3860f0c1a1414025801301da13bc50580330fca004e5bf80110212012c01980130f3a07a40008737170e18542a1860f0be630ec68f803f188900ce5c3860f19e600cc02e804b00c501765c3860f19e601aa019c04b170e183c67985f3196a1cda008c05d170e183c2f980110066012c05f803480bb1dfc019c04b16fe1e5a008c05d168e178c2498031002e012c008803919e603f439b8bed139209ec16a8bc10c0a0c62008c031002e00445a385e300da03f403482d518be0584019406d809600443cb8429005a0f6449b80c080d327245ff405d80ba02640df802d07b61c7202ec04b0e55014e018808480932fdc1bc85cf115900f60248899005a124c01e852b0cea0f640498890809303c4449804b0ffa01243da81bf04ee255c44b4049809203c4449889107ba1d4402e8896809300f4296896f107500f602587fd16fe226a012c805004900c60128b7d09ba2dca012c04b0092006c018803d057200940374049892e012401282e3072601b427389d4809300c400d85df007a01240268277183e2e02024c10100620094398403d804a2fc4018c13d004b31cc02981070bbe006c012802d009200f40184025804a009c00d8069192a0d9a012c2e3004a324c3314025820a041c07e801b0a46126c33180290c760092024c3d910e900c615c84870572143443d860f0c1a166c0a38c1518361cda00dc2e30bbe0254018803d003601dc586847108a1006e025808305c6012400d806c8093020c02580950216012467d408398e600c403acb870c1e166c026804b010d00c61718095192600c403b80fd01fe03d46b28393071601d41aa806103c6139c2f3816b179607fa018c04b0062020c6608bf08063330417185df012a324c6398097006212041f788ef1621025e0258036806331cc66085370bbe0fbc4778095013a027c04b82e3192603e40b080310ace168204fc09519820c04256893302c213a204eccfb012b0254660802d0096126c28f834f0bbe0f645f886ad01fa00dc45340958bbe00f4586849b0a3e0d3c24984970a46177c238809d013e02f401c80b9125a24c404a8cb6817300e42568b870c1a051c01e80b9012a2c3a05cc0b90182278449740bd970e18340a380bd018e030c05c40c7970e18340a380c7093e32da063c7c70fb20f9c65c40bd8fc21f9400987dc813f027424d851f069e177c238804b092e027c05e87370fc224dc3ee40bd8bbe125c24d84930a3e0d3c5c3860d028e02f407980c3818227843f140bd970e18340a385df017a1f143e98c410fbd02f602680130fb1027e5c3860d0c1e00e430088a9100622ac20d8c9c813b11c424d851f069e124c66085df018d01d617185df00ea170413e408581e20212047c04f06c902161778b7f0109022e1ed802c810b001408487f2809b0f64016c02d009a20f2016c073005901fe0478b88809b01345bd802c809b0214447802d09fa2de4451804d114201fc00b8c6f17f62272042c02d09fa2de4451804d114201fc00b8b03113a0dec67e8479113e3164266407f805a294441e8cc10059018e2508736809b3014016c02d00c633dc0458063009a) (ReplayFast.packedGroup 6 0x22c51e400b801e002c00f8033000e0062007c00b003e003c0148057006600845ab8a36801f002c00f8033001b008457c4005800a002c00f8033005204e40068a3d010a022c57685b515f100360578057012a28d42da8a36800b001c002800d00810016002800d809a11b403a40058096003402a806900090036019800b003e0c3c006800f0142198a006cb4d005a2f3400683e90111002e029801500ba025c019800b00be0c3c06b828d00d5002e0198053012e014400a805d169a01040368125010e024c28f852100160ce4642806d059600440f781f312b5005604b8033027200c402f400b801600cc04384ac80170074036809700a603c401980870096008c046803901b6023c5cf8b4d002a0044187817700ee002c10240158096019c00a81268047008c02580f1003a013c0ec81a90272081a011c01d0272082200ec09700a60174019807100da021c03f804b01e2024c0928b4d05f6035c011820103d606c40218079059e0072011c00b095e05dc008401d810201ba009ca9d012a2a62008c073011202e44f6400f8022126c28f800f014a004c01f84df09b607ec0fb82128027004428f80508023029c017800f01a227141a8400f801e0074017802700c2012419b400f8146003c00385d90056049c053802f00220c2c0114011800e029c0178309002100360068013148e0254529401380ae022c58e400f81a6003c28f8351014e2e52007c00f00aa00b41ed807c801f00bc05380070612035c0c68185169a00a4009800e8023011400883a0803300640e5407180322b42002c071000902460488004812f32ec002409380320482047c0190155023600c82a28113006441d40878b560012041c019033901fe00c8b4880fb006439e40759a6e0012039c019108501be00c87a280db33f40024069803233fa033c019026d0196119800480c731bc002405d8032320202ac96f0009014e5af800480a3145c002404d8a5a0012024c4fd0009011627c8004807b006401e40418032066a01fc513000900e600c837e802700640094037800a0f8c3338019000a068403b848316de0ce416580b7014e02d417d8039190a09ca01ac019007e20fa014c005005200146028021160a2bdc044806f14762c1c575803703ee07ec1a48ab515fe2c145838089147607f45718001006a284402080cb02722a6a020cc0705ad00de0028b05160e022451d847f160e07f45318ae303f62ad40fb8001034a160408a84ad161100d60028b05006600d457b808900de28ec5838aeb00820a340fe8a630b5607dc0fd824315c6000455a81c3161100d60108033980a0012014c483160d00860038c6b0599007e2418004803301cc0024015805607b40cb401382ae066a008c46f0009003658c8b250112293a002c005002600c40068011000e00f407e89b7003e1744029839f005900360028011000e00c4041803d0092108c04e800d0cc5004e008804b00d9004601b8011005a0f6402e40118042126c00c8007002a00a4008804b009a004c01a402988c603aa010c2f7000e001407e8096803300540258007049e33a401880190a0211ac0fc81e9001602342df4019802a124c4d2846b04da253c25484ab0032001200ac02900420054014c093095a02740038031071603c41868011090a01fc5978049012a01bc266807c8043007c65e8004802702ec6a58062801f00b44e282af01162bec54183d715e9001e0098029002602640098021009631640038c09002606f400884330bd215ac145800e800f004c01480130062001c0228c09009600cc01b805500a200444d9841900690156034807500c5014605d807501d9011600980990026008604f8032800f004c6048051156a008400380668067014400984228053001c0024021800a004e1c48cdb07160e4c02884fb0026040c0258b790062302403980210766038c11c810b015202cc05180b5000e2ebc13980790b6a2c6c04781e508de080a010c38b00420e2466d805109f6004c0818b79006230241b98c8f015a11bc28785190052001c5d78d35011e07946188245096500a627d838b00420144009838919b60e4c0258c0900e600cc20a82d50c4e021c2cf855f085a21ba010c05109f6004c08180310a5a2d9c1a9840a802713ec5bc8c050026240c10c80f5071203f4018804b09f601440148605093630e417b8117026604d4032844b1976068c0e089910a3208f411b81b30692095c1ab8bab005a00842eb8453008a026c0d38055151a29ec54884050121015602a83d7154e2cb405e8adc81370a645254045808a026c5178a2b080e024204dc05500ae026c5408a8b151e02f6062820e808b011402b81a707ae0a7c56d40458532069a010c03109f60e241d783f30042011457b807b80ae28da022c095011228ea009c0130712012c60484fb0896146403d851f180a03d407e803100520bdc61c8065026a3522009c44b0c0a0b5427d851f180a2c0c5bc80fd009601cc6048051049a2fd41a8833d1082004c201804507ba02ec10b8926808b1ce410b878e8027004c250804507ba0242009c4bf12ba17fc2f189fd002502b605483f481372a8c55083d714f101466048050813303f400240518096026430280ad01360144581807319fe112a028c0990c0a02b404d838900a203e428182dd00ca01840c581e3023a047a056c0ad12de))) (q (ReplayFast.packedGroup 3 0x31ac00980cd0012021c57c805b06b6003c58681fd008e07ec0fb8ae5156e00ec00081a5048601e4094812b001a12c45cb8ad6801b02d41bb8127161629bc1ce8112801700cc0058aed002e2be4187897306ea3232005c03300150026019801b000e0024006800b815e0254574800b061d0036004803300362bb400b800c801301b4019801b000e00440fb800103f607f404380050012004c00a8095095a00ea00ac0cd00b22b845598a11180e160452f834915ea0d6405840118022003c004807b15f1004600880af00ae28d2008caed010a28f2005c09515d20dd41b98aee800b0014005806300ba03f4041400f812a) (q (ReplayFast.packedGroup 1 0x240058091003e0014001400b8002007c5868009000200dc6618025003e001454f82b1080e1b9a000c009000a019400080350079000600280330016) (ReplayFast.packedGroup 0 0x52001c000801f00a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20246 : (runProg 6 (evenMask 217) (s20246,get4 s20246 0) p20246).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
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
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h31 h46 h52 h63 h64 h74 h84 h92 h93 h102 h104 h106 h108 h109 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u95 := (R u31 Z1553 31)
  have u32 := (R u63 (R u31 (R u29 Z1557 29) 31) 63)
  have u27 := (R u63 (R u31 (R u29 Z1566 29) 31) 63)
  have u23 := (R u63 (R u31 (R u29 Z1568 29) 31) 63)
  have u15 := (R u63 (R u31 (R u29 Z1569 29) 31) 63)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s20246 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5345 u32 32),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z6636 u104 104),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,Z2459,Z3828⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5589 u32 32),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1277 121),(R Z7338 u104 104),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u84 Z2711 84),Z4480⟩,⟨⟨(R u106 (R u74 Z482 74) 106),(R Z5817 u109 109),(R u106 (R u74 Z482 74) 106),(R u106 (R u74 Z482 74) 106)⟩,⟨Z1794,(R (R (R Z7755 u28 28) u92 92) u108 108),Z1794,Z1794⟩,(R u121 Z3059 121),Z4870⟩,⟨⟨Z791,Z6252,Z791,Z791⟩,(R Z2054 u38 38),Z3500,Z5039⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z5393 u109 109) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1088,(R Z6700 u108 108),Z1088,Z1088⟩,(R u121 Z2542 121),Z3882⟩,⟨⟨(R u71 Z318 71),(R (R Z5627 u32 32) u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),(R Z7474 u104 104),(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,(R u63 Z2827 63),(R Z4631 u109 109)⟩,⟨⟨Z541,Z5841,Z541,Z541⟩,⟨Z1829,(R Z7830 u52 52),Z1829,Z1829⟩,(R u126 Z3203 126),Z4930⟩,⟨⟨Z810,(R Z6336 u108 108),Z810,Z810⟩,Z2212,Z3570,Z5206⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5437 u27 27) u32 32),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1158 71),(R (R (R Z6846 u28 28) u52 52) u92 92),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2632,Z4103⟩,⟨⟨(R u7 Z337 7),(R Z5676 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u1 Z1672 1),(R (R Z7590 u28 28) u92 92),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2911,Z4772⟩,⟨⟨(R u29 Z618 29),(R (R Z5992 u28 28) u92 92),(R u29 Z618 29),(R u29 Z618 29)⟩,(R Z1894 u38 38),Z3328,(R Z4957 u27 27)⟩,⟨⟨(R u84 Z891 84),Z6428,(R u84 Z891 84),(R u84 Z891 84)⟩,Z2250,Z3663,Z5255⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5477 u27 27) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1219 84),(R (R Z6995 u28 28) u92 92),(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2694,(R (R Z4319 u27 27) u32 32)⟩,⟨⟨(R u1 Z398 1),Z5699,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u106 Z1746 106),(R (R Z7690 u28 28) u92 92),(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u121 Z2958 121),(R Z4801 u27 27)⟩,⟨⟨(R u74 Z695 74),Z6176,(R u74 Z695 74),(R u74 Z695 74)⟩,(R u7 Z1990 7),Z3385,(R Z4998 u117 117)⟩,⟨⟨(R (R (R Z942 u20 20) u23 23) u27 27),(R (R Z6496 u28 28) u92 92),(R (R (R Z942 u20 20) u23 23) u27 27),(R (R (R Z942 u20 20) u23 23) u27 27)⟩,Z2401,Z3775,(R Z5303 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5354,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R u84 Z1022 84) u92 92),Z6652,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,Z2490,Z3835⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5594 u32 32) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R (R Z7360 u28 28) u52 52) u92 92),(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R (R Z1312 u10 10) u28 28) u58 58)⟩,(R (R Z2740 u54 54) u61 61),Z4496⟩,⟨⟨(R u106 (R u74 Z486 74) 106),(R Z5821 u109 109),(R u106 (R u74 Z486 74) 106),(R u106 (R u74 Z486 74) 106)⟩,⟨Z1813,(R (R (R Z7762 u28 28) u92 92) u104 104),Z1813,Z1813⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z4879 u109 109) u117 117)⟩,⟨⟨Z797,(R Z6276 u104 104),Z797,Z797⟩,(R u121 (R u106 Z2112 106) 121),Z3506,Z5045⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5398,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1103,Z6757,Z1103,Z1103⟩,Z2560,Z3985⟩,⟨⟨(R u71 Z324 71),(R Z5638 u32 32),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u126 Z1544 126),(R (R Z7484 u52 52) u108 108),(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2857,Z4655⟩,⟨⟨Z546,(R Z5848 u117 117),Z546,Z546⟩,⟨Z1847,(R (R Z7846 u52 52) u104 104),Z1847,Z1847⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4937 u27 27)⟩,⟨⟨(R u65 Z840 65),Z6352,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2232,Z3596,(R Z5215 u27 27)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z5445 u27 27),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u71 Z1171 71),(R Z6867 u52 52),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2645,(R Z4196 u27 27)⟩,⟨⟨(R u7 Z341 7),(R Z5681 u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u65 Z1695 65),(R (R Z7594 u28 28) u92 92),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2928 u104 104),Z4782⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z6012 u104 104),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,(R u102 Z1957 102),Z3353,(R (R Z4962 u27 27) u117 117)⟩,⟨⟨Z897,(R Z6444 u52 52),Z897,Z897⟩,Z2260,Z3691,(R Z5285 u109 109)⟩⟩,⟨⟨⟨Z163,(R (R (R Z5484 u27 27) u109 109) u117 117),Z163,Z163⟩,⟨Z1224,(R Z7031 u108 108),Z1224,Z1224⟩,Z2698,(R Z4323 u27 27)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z5790 u109 109),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1754,(R (R Z7741 u28 28) u92 92),Z1754,Z1754⟩,(R u121 Z2962 121),(R Z4807 u27 27)⟩,⟨⟨(R u71 Z740 71),(R (R Z6196 u28 28) u92 92),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u7 Z1996 7),Z3422,Z5022⟩,⟨⟨(R u84 Z952 84),(R Z6520 u108 108),(R u84 Z952 84),(R u84 Z952 84)⟩,(R u63 Z2413 63),Z3783,(R (R Z5314 u27 27) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5360,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1072 u117 117),(R Z6668 u52 52),(R Z1072 u117 117),(R Z1072 u117 117)⟩,(R (R Z2504 u104 104) u110 110),Z3860⟩,⟨⟨(R Z269 u38 38),(R Z5618 u32 32),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R Z1336 u92 92) u122 122),(R Z7392 u108 108),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,(R u126 Z2809 126),(R Z4591 u109 109)⟩,⟨⟨(R Z515 u15 15),(R (R Z5828 u109 109) u117 117),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1817,(R (R (R Z7766 u28 28) u52 52) u92 92),Z1817,Z1817⟩,(R (R Z3119 u92 92) u122 122),Z4887⟩,⟨⟨Z802,Z6300,Z802,Z802⟩,(R u106 (R u74 Z2171 74) 106),Z3534,(R Z5052 u117 117)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5405,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1119,(R (R Z6783 u28 28) u92 92),Z1119,Z1119⟩,(R (R Z2585 u54 54) u58 58),Z4004⟩,⟨⟨(R u71 Z329 71),(R Z5644 u32 32),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1654 u92 92) u95 95),(R (R Z7512 u28 28) u92 92),(R (R Z1654 u92 92) u95 95),(R (R Z1654 u92 92) u95 95)⟩,(R Z2874 u117 117),(R Z4715 u117 117)⟩,⟨⟨Z564,(R Z5857 u117 117),Z564,Z564⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z7852 u52 52),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,(R u126 Z3304 126),(R Z4944 u109 109)⟩,⟨⟨(R u65 Z849 65),Z6392,(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z2237 u108 108),Z3633,(R Z5220 u27 27)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z5449 u27 27),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R (R Z1205 u20 20) u23 23),(R (R Z6876 u52 52) u104 104),(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,Z2658,(R Z4263 u32 32)⟩,⟨⟨(R u71 Z361 71),(R Z5689 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u65 Z1703 65),(R (R Z7633 u28 28) u92 92),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z2941 57),Z4790⟩,⟨⟨Z654,Z6044,Z654,Z654⟩,(R (R (R u102 Z1974 102) u104 104) u110 110),Z3372,(R Z4982 u32 32)⟩,⟨⟨(R u84 Z904 84),Z6464,(R u84 Z904 84),(R u84 Z904 84)⟩,(R u46 Z2297 46),Z3718,(R Z5290 u109 109)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z5489 u27 27),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1228,(R (R (R Z7255 u28 28) u52 52) u92 92),Z1228,Z1228⟩,(R u84 Z2702 84),(R Z4421 u32 32)⟩,⟨⟨(R u65 Z430 65),Z5796,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u106 Z1758 106),(R (R (R Z7746 u28 28) u52 52) u92 92),(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R u57 Z3020 57),Z4840⟩,⟨⟨(R Z754 u95 95),(R Z6220 u108 108),(R Z754 u95 95),(R Z754 u95 95)⟩,(R u71 Z2019 71),Z3430,(R Z5029 u109 109)⟩,⟨⟨(R u84 Z1000 84),(R (R Z6548 u28 28) u92 92),(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R Z2449 u109 109),Z3801,(R Z5320 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5387,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1076,(R (R Z6684 u52 52) u104 104),Z1076,Z1076⟩,(R u57 Z2512 57),Z3868⟩,⟨⟨(R u102 Z292 102),(R Z5622 u32 32),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1391 u92 92),(R (R Z7446 u28 28) u92 92),(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R u126 Z2816 126),(R Z4623 u109 109)⟩,⟨⟨Z529,(R (R Z5833 u109 109) u117 117),Z529,Z529⟩,⟨Z1822,(R Z7824 u104 104),Z1822,Z1822⟩,(R u126 Z3195 126),Z4901⟩,⟨⟨Z806,Z6320,Z806,Z806⟩,Z2196,Z3563,(R Z5200 u109 109)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5431 u27 27) u32 32),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1125,(R (R Z6842 u28 28) u92 92),Z1125,Z1125⟩,(R Z2608 u122 122),Z4044⟩,⟨⟨(R u71 Z333 71),(R Z5672 u109 109),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1658 u92 92),(R (R (R Z7529 u28 28) u52 52) u92 92),(R Z1658 u92 92),(R Z1658 u92 92)⟩,Z2878,Z4742⟩,⟨⟨(R u74 Z583 74),Z5964,(R u74 Z583 74),(R u74 Z583 74)⟩,(R (R Z1869 u104 104) u108 108),Z3318,Z4949⟩,⟨⟨(R u65 Z856 65),Z6408,(R u65 Z856 65),(R u65 Z856 65)⟩,Z2241,Z3645,(R Z5250 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5473 u27 27) u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1210,(R (R Z6961 u28 28) u92 92),Z1210,Z1210⟩,Z2663,Z4288⟩,⟨⟨(R u71 Z366 71),(R Z5694 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u106 Z1740 106),(R (R (R Z7650 u28 28) u52 52) u92 92),(R u106 Z1740 106),(R u106 Z1740 106)⟩,(R u121 Z2954 121),Z4794⟩,⟨⟨Z680,Z6080,Z680,Z680⟩,(R u7 Z1981 7),Z3378,(R Z4989 u32 32)⟩,⟨⟨Z915,(R Z6480 u108 108),Z915,Z915⟩,(R u62 (R u46 Z2351 46) 62),Z3732,Z5295⟩⟩,⟨⟨⟨Z189,(R (R Z5495 u27 27) u117 117),Z189,Z189⟩,⟨(R u121 Z1265 121),(R Z7302 u104 104),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u84 Z2707 84),(R Z4451 u32 32)⟩,⟨⟨(R u106 (R u74 Z473 74) 106),Z5800,(R u106 (R u74 Z473 74) 106),(R u106 (R u74 Z473 74) 106)⟩,⟨Z1787,(R (R (R Z7750 u28 28) u92 92) u108 108),Z1787,Z1787⟩,(R u121 Z3046 121),Z4846⟩,⟨⟨(R Z780 u15 15),Z6236,(R Z780 u15 15),(R Z780 u15 15)⟩,(R Z2024 u104 104),Z3471,(R Z5034 u109 109)⟩,⟨⟨(R u84 Z1008 84),(R (R Z6568 u28 28) u92 92),(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R (R Z2453 u109 109) u127 127),Z3809,(R Z5325 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5346 u32 32),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1019 84),(R Z6640 u108 108),(R u84 Z1019 84),(R u84 Z1019 84)⟩,Z2461,Z3829⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5591 u32 32),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1282 u93 93),(R (R Z7355 u28 28) u92 92),(R Z1282 u93 93),(R Z1282 u93 93)⟩,(R u84 Z2712 84),Z4485⟩,⟨⟨(R u74 Z483 74),(R Z5818 u109 109),(R u74 Z483 74),(R u74 Z483 74)⟩,⟨Z1799,(R (R (R Z7757 u28 28) u52 52) u92 92),Z1799,Z1799⟩,(R u121 Z3060 121),(R Z4872 u117 117)⟩,⟨⟨Z794,(R (R Z6256 u28 28) u92 92),Z794,Z794⟩,Z2055,Z3501,Z5040⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5394 u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z6704 u52 52),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u121 Z2547 121),Z3883⟩,⟨⟨(R u71 Z320 71),(R (R Z5629 u32 32) u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u126 Z1539 126),(R Z7480 u104 104),(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R u63 Z2830 63),(R (R Z4636 u109 109) u117 117)⟩,⟨⟨Z543,(R Z5843 u117 117),Z543,Z543⟩,⟨Z1831,(R Z7832 u52 52),Z1831,Z1831⟩,(R u126 Z3208 126),(R Z4933 u117 117)⟩,⟨⟨Z811,Z6340,Z811,Z811⟩,Z2226,Z3589,(R (R Z5209 u27 27) u32 32)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z5438 u27 27) u32 32),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u71 Z1161 71),(R Z6858 u104 104),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R Z2634 u52 52),Z4115⟩,⟨⟨(R u7 Z338 7),Z5677,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u65 Z1689 65),(R (R Z7591 u28 28) u92 92),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2925 u104 104),Z4775⟩,⟨⟨(R Z621 u15 15),Z6000,(R Z621 u15 15),(R Z621 u15 15)⟩,(R Z1895 u38 38),Z3335,(R (R Z4958 u27 27) u109 109)⟩,⟨⟨(R u84 Z892 84),(R Z6432 u104 104),(R u84 Z892 84),(R u84 Z892 84)⟩,Z2251,Z3665,Z5278⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5481 u27 27) u109 109),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1220 84),(R (R (R Z6996 u28 28) u92 92) u104 104),(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2695,(R (R Z4320 u27 27) u32 32)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z5702 u117 117),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R (R (R Z7692 u28 28) u92 92) u104 104),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,(R u121 Z2959 121),(R Z4804 u27 27)⟩,⟨⟨(R Z702 u110 110),Z6184,(R Z702 u110 110),(R Z702 u110 110)⟩,(R u7 Z1992 7),Z3386,Z4999⟩,⟨⟨(R u84 Z945 84),Z6508,(R u84 Z945 84),(R u84 Z945 84)⟩,Z2402,Z3776,Z5304⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5355 u109 109),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1023,(R Z6656 u104 104),Z1023,Z1023⟩,(R (R (R Z2501 u104 104) u108 108) u110 110),Z3854⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5595 u32 32),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R Z7383 u104 104),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58)⟩,(R (R Z2741 u54 54) u61 61),Z4504⟩,⟨⟨(R u74 Z487 74),(R (R Z5824 u109 109) u117 117),(R u74 Z487 74),(R u74 Z487 74)⟩,⟨Z1814,(R (R (R Z7763 u28 28) u92 92) u108 108),Z1814,Z1814⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4880 u109 109)⟩,⟨⟨Z798,Z6284,Z798,Z798⟩,(R u121 (R u106 Z2117 106) 121),Z3519,(R Z5047 u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5399 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1105,Z6764,Z1105,Z1105⟩,Z2570,Z3987⟩,⟨⟨(R u71 Z325 71),(R (R Z5639 u32 32) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u126 Z1545 126),(R Z7486 u52 52),(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2858,Z4667⟩,⟨⟨Z551,Z5850,Z551,Z551⟩,⟨Z1848,(R (R Z7849 u52 52) u108 108),Z1848,Z1848⟩,(R u126 Z3301 126),(R Z4939 u32 32)⟩,⟨⟨(R u65 Z843 65),Z6356,(R u65 Z843 65),(R u65 Z843 65)⟩,Z2233,Z3613,(R Z5217 u27 27)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5446 u27 27) u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1174 71),(R Z6870 u108 108),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2646,(R Z4221 u109 109)⟩,⟨⟨(R u7 Z342 7),(R (R Z5683 u109 109) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u65 Z1698 65),(R (R (R Z7595 u28 28) u52 52) u92 92),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2929 u104 104),(R Z4784 u27 27)⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z6016 u108 108),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,(R u102 Z1969 102),Z3355,(R Z4963 u27 27)⟩,⟨⟨(R u84 Z901 84),Z6448,(R u84 Z901 84),(R u84 Z901 84)⟩,Z2261,Z3692,(R Z5286 u109 109)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5485 u27 27) u109 109),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1225 84),(R (R Z7192 u28 28) u92 92),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u84 Z2699 84),(R (R Z4340 u27 27) u109 109)⟩,⟨⟨(R u65 Z424 65),(R (R Z5792 u109 109) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R (R Z7743 u28 28) u92 92) u104 104),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,(R u121 Z2963 121),(R (R Z4809 u27 27) u117 117)⟩,⟨⟨(R u71 Z742 71),Z6208,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u7 Z1997 7),Z3425,Z5023⟩,⟨⟨Z969,Z6524,Z969,Z969⟩,(R Z2423 u15 15),Z3784,(R Z5315 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5382 u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1073 u93 93) u117 117),Z6672,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,(R (R (R Z2506 u104 104) u108 108) u110 110),Z3861⟩,⟨⟨(R Z270 u38 38),(R Z5619 u32 32),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z7397 u52 52),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,(R u126 (R u102 Z2812 102) 126),Z4595⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z5829 u109 109),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1818,(R (R Z7767 u28 28) u92 92),Z1818,Z1818⟩,(R (R (R Z3120 u92 92) u108 108) u122 122),Z4891⟩,⟨⟨Z803,Z6304,Z803,Z803⟩,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),Z3545,Z5054⟩⟩,⟨⟨⟨Z35,Z5409,Z35,Z35⟩,⟨Z1121,(R (R Z6808 u28 28) u92 92),Z1121,Z1121⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z4016⟩,⟨⟨(R u71 Z330 71),(R Z5645 u32 32),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1655 u92 92) u95 95),(R (R Z7524 u28 28) u92 92),(R (R Z1655 u92 92) u95 95),(R (R Z1655 u92 92) u95 95)⟩,(R (R Z2875 u117 117) u127 127),Z4723⟩,⟨⟨(R u74 Z573 74),(R Z5864 u117 117),(R u74 Z573 74),(R u74 Z573 74)⟩,(R (R Z1866 u104 104) u108 108),(R u126 Z3305 126),Z4945⟩,⟨⟨(R u65 Z851 65),(R Z6396 u52 52),(R u65 Z851 65),(R u65 Z851 65)⟩,(R Z2238 u108 108),Z3635,(R Z5235 u32 32)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5450 u27 27) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1206 u23 23) u32 32),(R Z6878 u108 108),(R (R Z1206 u23 23) u32 32),(R (R Z1206 u23 23) u32 32)⟩,Z2659,Z4265⟩,⟨⟨(R u71 Z362 71),Z5690,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u65 Z1704 65),(R (R Z7646 u28 28) u92 92),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 Z2946 57),(R Z4791 u109 109)⟩,⟨⟨(R u46 Z661 46),Z6052,(R u46 Z661 46),(R u46 Z661 46)⟩,(R (R u102 Z1975 102) u110 110),Z3373,(R (R Z4983 u32 32) u109 109)⟩,⟨⟨(R u84 Z905 84),Z6468,(R u84 Z905 84),(R u84 Z905 84)⟩,(R u46 Z2299 46),Z3725,Z5292⟩⟩,⟨⟨⟨Z185,(R (R Z5490 u27 27) u117 117),Z185,Z185⟩,⟨Z1232,(R Z7276 u52 52),Z1232,Z1232⟩,Z2703,(R Z4422 u32 32)⟩,⟨⟨(R u65 Z431 65),Z5797,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1765,(R (R Z7747 u28 28) u92 92),Z1765,Z1765⟩,(R u57 Z3021 57),(R Z4841 u109 109)⟩,⟨⟨Z758,Z6224,Z758,Z758⟩,(R u71 Z2021 71),Z3443,(R Z5030 u109 109)⟩,⟨⟨(R u84 Z1002 84),(R (R (R Z6552 u28 28) u92 92) u104 104),(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R (R Z2450 u109 109) u127 127),Z3803,(R Z5321 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5390 u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1077,(R Z6688 u104 104),Z1077,Z1077⟩,(R u57 Z2518 57),Z3875⟩,⟨⟨(R u102 Z293 102),(R Z5623 u32 32),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R (R Z1392 u92 92) u95 95),(R (R (R Z7448 u28 28) u92 92) u104 104),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,(R u126 (R u102 Z2818 102) 126),(R Z4625 u109 109)⟩,⟨⟨Z535,(R Z5835 u109 109),Z535,Z535⟩,⟨Z1823,(R (R Z7825 u52 52) u104 104),Z1823,Z1823⟩,(R u126 Z3197 126),(R Z4922 u27 27)⟩,⟨⟨Z807,Z6324,Z807,Z807⟩,Z2198,Z3564,Z5201⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5434 u27 27) u32 32),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1126,(R (R (R Z6843 u28 28) u92 92) u104 104),Z1126,Z1126⟩,(R Z2611 u122 122),(R Z4064 u27 27)⟩,⟨⟨Z334,Z5673,Z334,Z334⟩,⟨Z1659,(R (R Z7568 u28 28) u92 92),Z1659,Z1659⟩,Z2888,(R Z4747 u117 117)⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z5968,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,(R (R Z1870 u104 104) u108 108),Z3319,Z4950⟩,⟨⟨Z859,(R (R Z6412 u28 28) u92 92),Z859,Z859⟩,Z2247,Z3647,Z5251⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5474 u27 27),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1213 84),(R (R Z6972 u28 28) u92 92),(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2664,Z4291⟩,⟨⟨(R u71 Z368 71),Z5695,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1741,(R Z7679 u104 104),Z1741,Z1741⟩,(R u121 Z2955 121),Z4796⟩,⟨⟨(R u74 Z683 74),(R Z6084 u104 104),(R u74 Z683 74),(R u74 Z683 74)⟩,(R u7 Z1984 7),Z3380,Z4993⟩,⟨⟨Z917,Z6484,Z917,Z917⟩,(R u62 (R u46 Z2358 46) 62),Z3742,Z5296⟩⟩,⟨⟨⟨Z194,(R Z5496 u27 27),Z194,Z194⟩,⟨(R u121 Z1270 121),(R Z7303 u108 108),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u84 Z2708 84),(R Z4464 u32 32)⟩,⟨⟨(R u106 (R u74 Z476 74) 106),Z5802,(R u106 (R u74 Z476 74) 106),(R u106 (R u74 Z476 74) 106)⟩,⟨Z1788,(R (R Z7751 u28 28) u92 92),Z1788,Z1788⟩,(R u121 Z3047 121),Z4847⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z6240,(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,Z2047,Z3472,Z5036⟩,⟨⟨(R u84 Z1012 84),Z6620,(R u84 Z1012 84),(R u84 Z1012 84)⟩,Z2454,Z3823,(R Z5340 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5348 u32 32) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R u84 Z1020 84) u92 92),Z6644,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,Z2463,Z3830⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5592 u32 32),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z7356 u28 28) u92 92),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,Z2713,Z4487⟩,⟨⟨(R u106 (R u74 Z484 74) 106),(R (R Z5819 u109 109) u117 117),(R u106 (R u74 Z484 74) 106),(R u106 (R u74 Z484 74) 106)⟩,⟨Z1805,(R (R (R (R Z7759 u28 28) u92 92) u104 104) u108 108),Z1805,Z1805⟩,Z3071,Z4874⟩,⟨⟨Z795,Z6268,Z795,Z795⟩,Z2083,Z3503,(R Z5043 u117 117)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5395 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z6708,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R u121 Z2548 121),Z3884⟩,⟨⟨(R u71 Z321 71),(R (R Z5630 u32 32) u109 109),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u126 Z1541 126),(R (R Z7481 u52 52) u104 104),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u63 Z2836 63),(R Z4643 u109 109)⟩,⟨⟨Z544,Z5845,Z544,Z544⟩,⟨Z1833,(R (R Z7843 u104 104) u108 108),Z1833,Z1833⟩,(R u126 (R (R Z3210 u110 110) u122 122) 126),Z4934⟩,⟨⟨(R u1 Z814 1),(R Z6344 u52 52),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2228,Z3591,(R Z5210 u27 27)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5439 u27 27) u32 32) u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1165 71),(R Z6859 u108 108),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R Z2635 u52 52),Z4116⟩,⟨⟨(R u7 Z339 7),Z5678,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u65 Z1692 65),(R (R (R Z7592 u28 28) u92 92) u104 104),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2926,Z4777⟩,⟨⟨(R Z646 u93 93),Z6004,(R Z646 u93 93),(R Z646 u93 93)⟩,Z1897,Z3351,(R Z4959 u27 27)⟩,⟨⟨(R u84 Z894 84),(R Z6436 u108 108),(R u84 Z894 84),(R u84 Z894 84)⟩,Z2252,Z3689,Z5279⟩⟩,⟨⟨⟨Z141,(R (R Z5482 u27 27) u109 109),Z141,Z141⟩,⟨(R u84 Z1221 84),(R (R (R Z6997 u28 28) u92 92) u108 108),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u84 Z2696 84),(R Z4321 u27 27)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z5705,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u102 Z1750 102),(R (R (R Z7693 u28 28) u92 92) u108 108),(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u121 Z2960 121),(R (R Z4805 u27 27) u109 109)⟩,⟨⟨(R u71 Z733 71),Z6188,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u7 Z1993 7),Z3388,Z5000⟩,⟨⟨(R u84 Z947 84),Z6512,(R u84 Z947 84),(R u84 Z947 84)⟩,(R u63 Z2404 63),Z3778,(R Z5307 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5356,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u29 Z1032 29),(R Z6660 u108 108),(R u29 Z1032 29),(R u29 Z1032 29)⟩,(R (R (R Z2502 u104 104) u108 108) u110 110),Z3858⟩,⟨⟨Z247,(R Z5596 u32 32),Z247,Z247⟩,⟨(R u74 Z1322 74),(R (R Z7388 u104 104) u108 108),(R u74 Z1322 74),(R u74 Z1322 74)⟩,(R (R Z2743 u54 54) u61 61),Z4508⟩,⟨⟨Z493,(R Z5825 u109 109),Z493,Z493⟩,⟨Z1815,(R (R (R (R Z7764 u28 28) u52 52) u92 92) u108 108),Z1815,Z1815⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z4881 u109 109)⟩,⟨⟨Z799,(R Z6288 u52 52),Z799,Z799⟩,(R u121 (R u106 Z2119 106) 121),Z3527,Z5049⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5400,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1108,(R (R Z6769 u28 28) u92 92),Z1108,Z1108⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3988⟩,⟨⟨(R u71 Z326 71),(R Z5641 u32 32),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u126 Z1546 126),(R (R Z7491 u28 28) u92 92),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R (R Z2872 u117 117) u127 127),Z4668⟩,⟨⟨Z553,(R Z5853 u117 117),Z553,Z553⟩,⟨Z1854,(R Z7850 u108 108),Z1854,Z1854⟩,(R u126 Z3302 126),Z4940⟩,⟨⟨(R u65 Z845 65),Z6360,(R u65 Z845 65),(R u65 Z845 65)⟩,Z2234,Z3620,(R (R Z5218 u27 27) u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5447 u27 27),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1182,(R (R Z6874 u104 104) u108 108),Z1182,Z1182⟩,Z2647,Z4247⟩,⟨⟨(R u7 Z343 7),(R Z5685 u109 109),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u65 Z1700 65),(R (R Z7596 u28 28) u92 92),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2930 u104 104),(R Z4786 u32 32)⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z6036,(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,(R (R (R u102 Z1971 102) u104 104) u110 110),Z3357,(R Z4964 u27 27)⟩,⟨⟨(R u84 Z902 84),Z6452,(R u84 Z902 84),(R u84 Z902 84)⟩,Z2262,Z3696,(R (R Z5288 u109 109) u117 117)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z5486 u27 27) u109 109),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1226 84),(R (R Z7217 u28 28) u92 92),(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z2700,(R Z4344 u27 27)⟩,⟨⟨(R u65 Z427 65),(R Z5793 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R (R (R Z7744 u28 28) u92 92) u108 108),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,(R (R u121 Z2964 121) u122 122),(R Z4826 u32 32)⟩,⟨⟨(R u71 Z746 71),Z6212,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u71 Z2016 71),Z3427,(R Z5025 u117 117)⟩,⟨⟨(R u84 Z997 84),(R Z6528 u52 52),(R u84 Z997 84),(R u84 Z997 84)⟩,Z2434,Z3787,(R Z5318 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5383,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z6676 u104 104) u108 108),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,Z2507,Z3862⟩,⟨⟨Z287,(R Z5620 u32 32),Z287,Z287⟩,⟨(R (R Z1389 u92 92) u95 95),(R (R Z7413 u28 28) u92 92),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,(R u126 Z2813 126),Z4616⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R Z5830 u109 109),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨Z1819,(R (R (R Z7768 u28 28) u52 52) u92 92),Z1819,Z1819⟩,(R (R (R Z3121 u92 92) u108 108) u122 122),Z4892⟩,⟨⟨Z804,Z6308,Z804,Z804⟩,Z2189,Z3547,(R Z5193 u27 27)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5413 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1123,(R (R Z6840 u28 28) u92 92),Z1123,Z1123⟩,Z2602,(R Z4017 u109 109)⟩,⟨⟨(R u71 Z331 71),(R (R Z5647 u32 32) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1656 u95 95),(R (R (R Z7526 u28 28) u92 92) u104 104),(R Z1656 u95 95),(R Z1656 u95 95)⟩,(R Z2876 u127 127),Z4735⟩,⟨⟨(R u74 Z574 74),Z5866,(R u74 Z574 74),(R u74 Z574 74)⟩,(R Z1867 u104 104),(R u126 Z3306 126),Z4947⟩,⟨⟨(R u65 Z853 65),Z6400,(R u65 Z853 65),(R u65 Z853 65)⟩,(R Z2239 u108 108),Z3642,(R Z5238 u32 32)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5451 u27 27),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z1207 u20 20) u23 23) u32 32),(R (R Z6879 u52 52) u108 108),(R (R (R Z1207 u20 20) u23 23) u32 32),(R (R (R Z1207 u20 20) u23 23) u32 32)⟩,Z2661,(R Z4283 u109 109)⟩,⟨⟨(R u71 Z363 71),Z5691,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1712,(R (R (R Z7647 u28 28) u92 92) u104 104),Z1712,Z1712⟩,(R u57 Z2947 57),Z4792⟩,⟨⟨(R (R Z673 u10 10) u30 30),Z6056,(R (R Z673 u10 10) u30 30),(R (R Z673 u10 10) u30 30)⟩,(R (R (R u102 Z1976 102) u104 104) u110 110),Z3375,(R Z4984 u32 32)⟩,⟨⟨(R u84 Z906 84),Z6472,(R u84 Z906 84),(R u84 Z906 84)⟩,(R u46 Z2304 46),Z3727,Z5293⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z5492 u27 27),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1235,(R Z7287 u108 108),Z1235,Z1235⟩,(R u84 Z2705 84),(R Z4436 u32 32)⟩,⟨⟨(R u106 (R u74 Z470 74) 106),(R Z5798 u117 117),(R u106 (R u74 Z470 74) 106),(R u106 (R u74 Z470 74) 106)⟩,⟨Z1773,(R (R Z7748 u28 28) u92 92),Z1773,Z1773⟩,(R u63 (R u57 Z3029 57) 63),Z4842⟩,⟨⟨Z771,(R Z6228 u52 52),Z771,Z771⟩,(R u71 Z2022 71),Z3454,(R (R Z5032 u109 109) u117 117)⟩,⟨⟨(R u84 Z1003 84),(R (R Z6560 u28 28) u92 92),(R u84 Z1003 84),(R u84 Z1003 84)⟩,(R (R Z2451 u109 109) u127 127),Z3805,(R Z5322 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5391 u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1079,(R Z6692 u108 108),Z1079,Z1079⟩,(R u121 Z2535 121),Z3880⟩,⟨⟨Z294,(R (R Z5625 u32 32) u109 109),Z294,Z294⟩,⟨(R Z1393 u95 95),(R (R (R Z7449 u28 28) u92 92) u108 108),(R Z1393 u95 95),(R Z1393 u95 95)⟩,Z2825,(R Z4627 u109 109)⟩,⟨⟨Z538,Z5838,Z538,Z538⟩,⟨Z1825,(R Z7827 u108 108),Z1825,Z1825⟩,(R u126 Z3199 126),(R Z4924 u32 32)⟩,⟨⟨Z808,Z6328,Z808,Z808⟩,Z2207,Z3566,Z5203⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5435 u27 27) u32 32) u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1127,(R (R (R Z6844 u28 28) u92 92) u108 108),Z1127,Z1127⟩,(R Z2612 u122 122),(R Z4092 u109 109)⟩,⟨⟨(R u7 Z335 7),Z5674,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u1 Z1663 1),(R (R Z7578 u28 28) u92 92),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),Z4749⟩,⟨⟨Z599,Z5972,Z599,Z599⟩,Z1871,Z3322,(R (R Z4953 u27 27) u32 32)⟩,⟨⟨Z864,Z6420,Z864,Z864⟩,Z2248,Z3651,Z5252⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5475 u27 27),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1215 84),(R (R Z6982 u28 28) u92 92),(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2665,Z4295⟩,⟨⟨(R Z386 u104 104),Z5696,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u106 (R u102 Z1743 102) 106),(R Z7682 u108 108),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,(R u121 Z2956 121),Z4797⟩,⟨⟨(R u74 Z689 74),Z6100,(R u74 Z689 74),(R u74 Z689 74)⟩,(R u7 Z1986 7),Z3382,(R Z4994 u109 109)⟩,⟨⟨(R (R (R Z938 u20 20) u23 23) u27 27),(R Z6488 u52 52),(R (R (R Z938 u20 20) u23 23) u27 27),(R (R (R Z938 u20 20) u23 23) u27 27)⟩,(R u62 (R u46 Z2364 46) 62),Z3754,(R Z5299 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5497 u27 27),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1271 121),(R (R Z7322 u28 28) u92 92),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2709,Z4477⟩,⟨⟨(R u106 (R u74 Z479 74) 106),Z5804,(R u106 (R u74 Z479 74) 106),(R u106 (R u74 Z479 74) 106)⟩,⟨Z1790,(R (R (R Z7752 u28 28) u52 52) u92 92),Z1790,Z1790⟩,(R u121 Z3048 121),(R Z4868 u109 109)⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z6244,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,(R Z2052 u38 38),Z3475,Z5037⟩,⟨⟨(R u84 Z1015 84),Z6628,(R u84 Z1015 84),(R u84 Z1015 84)⟩,(R u46 Z2455 46),Z3826,(R Z5343 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5350 u32 32),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z6648 u52 52),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,Z2472,Z3833⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5593 u32 32),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R (R Z7358 u28 28) u92 92) u108 108),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58)⟩,Z2735,Z4492⟩,⟨⟨(R u106 (R u74 Z485 74) 106),(R Z5820 u109 109),(R u106 (R u74 Z485 74) 106),(R u106 (R u74 Z485 74) 106)⟩,⟨Z1808,(R (R (R (R Z7761 u28 28) u52 52) u92 92) u104 104),Z1808,Z1808⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z4876 u109 109)⟩,⟨⟨Z796,Z6272,Z796,Z796⟩,(R u57 Z2095 57),Z3505,Z5044⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5397,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z6754 u28 28) u92 92),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R Z2556 u117 117),Z3976⟩,⟨⟨(R u71 Z322 71),(R Z5636 u32 32),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u126 Z1542 126),(R Z7483 u108 108),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u63 Z2839 63),(R Z4644 u109 109)⟩,⟨⟨Z545,(R Z5847 u117 117),Z545,Z545⟩,⟨Z1836,(R (R (R Z7844 u52 52) u104 104) u108 108),Z1836,Z1836⟩,(R u63 (R u31 Z3231 31) 63),Z4935⟩,⟨⟨(R u1 Z823 1),Z6348,(R u1 Z823 1),(R u1 Z823 1)⟩,Z2230,Z3593,(R Z5213 u27 27)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5441 u27 27) u32 32),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1167 71),Z6866,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2642,Z4191⟩,⟨⟨(R u7 Z340 7),(R Z5680 u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u65 Z1694 65),(R (R (R Z7593 u28 28) u92 92) u108 108),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2927 u104 104),(R Z4780 u117 117)⟩,⟨⟨(R Z647 u109 109),Z6008,(R Z647 u109 109),(R Z647 u109 109)⟩,(R (R Z1923 u109 109) u117 117),Z3352,(R Z4960 u27 27)⟩,⟨⟨Z895,Z6440,Z895,Z895⟩,Z2259,Z3690,Z5282⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5483 u27 27) u109 109),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1223,(R (R (R Z6999 u28 28) u52 52) u92 92),Z1223,Z1223⟩,Z2697,(R Z4322 u27 27)⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z5789 u109 109),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u106 Z1752 106),(R (R (R Z7695 u28 28) u52 52) u92 92),(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u121 Z2961 121),(R Z4806 u27 27)⟩,⟨⟨(R u71 Z736 71),Z6192,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u7 Z1995 7),Z3390,(R Z5021 u109 109)⟩,⟨⟨(R u84 Z948 84),(R Z6516 u104 104),(R u84 Z948 84),(R u84 Z948 84)⟩,(R u63 Z2407 63),Z3780,Z5310⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5357,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1046 u23 23),Z6664,(R Z1046 u23 23),(R Z1046 u23 23)⟩,(R (R Z2503 u108 108) u110 110),Z3859⟩,⟨⟨Z268,(R (R Z5617 u32 32) u109 109),Z268,Z268⟩,⟨(R u74 Z1331 74),(R Z7391 u104 104),(R u74 Z1331 74),(R u74 Z1331 74)⟩,(R (R Z2744 u54 54) u61 61),(R Z4589 u109 109)⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z5826 u109 109),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1816,(R (R (R Z7765 u28 28) u92 92) u108 108),Z1816,Z1816⟩,(R (R Z3118 u108 108) u122 122),Z4883⟩,⟨⟨Z800,Z6292,Z800,Z800⟩,(R u121 Z2125 121),Z3531,(R Z5051 u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5401,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1114,(R Z6774 u104 104),Z1114,Z1114⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z3997 u32 32)⟩,⟨⟨(R u71 Z327 71),(R (R Z5643 u32 32) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1653 u92 92) u95 95),(R (R Z7502 u28 28) u92 92),(R (R Z1653 u92 92) u95 95),(R (R Z1653 u92 92) u95 95)⟩,(R (R Z2873 u117 117) u127 127),Z4687⟩,⟨⟨Z555,Z5854,Z555,Z555⟩,⟨Z1860,(R (R Z7851 u52 52) u108 108),Z1860,Z1860⟩,(R u126 Z3303 126),Z4943⟩,⟨⟨(R u65 Z847 65),Z6380,(R u65 Z847 65),(R u65 Z847 65)⟩,(R Z2236 u108 108),Z3632,(R Z5219 u27 27)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z5448 u27 27),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R (R (R Z1203 u20 20) u23 23) u32 32),(R Z6875 u104 104),(R (R (R Z1203 u20 20) u23 23) u32 32),(R (R (R Z1203 u20 20) u23 23) u32 32)⟩,Z2655,(R Z4255 u27 27)⟩,⟨⟨(R u7 Z344 7),Z5687,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u65 Z1701 65),(R Z7630 u52 52),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u57 Z2939 57),Z4787⟩,⟨⟨Z652,Z6040,Z652,Z652⟩,(R (R (R u102 Z1972 102) u104 104) u110 110),Z3359,(R Z4979 u32 32)⟩,⟨⟨(R u84 Z903 84),(R (R Z6456 u28 28) u92 92),(R u84 Z903 84),(R u84 Z903 84)⟩,(R Z2264 u42 42),Z3716,(R Z5289 u109 109)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z5488 u27 27),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1227 84),(R (R (R Z7253 u28 28) u92 92) u108 108),(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R u84 Z2701 84),(R (R Z4356 u27 27) u117 117)⟩,⟨⟨(R u65 Z428 65),(R Z5794 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u102 Z1757 102),(R (R Z7745 u28 28) u92 92),(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R u63 (R u57 Z3019 57) 63),(R Z4836 u32 32)⟩,⟨⟨(R u71 Z749 71),(R Z6216 u104 104),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u71 Z2018 71),Z3428,Z5027⟩,⟨⟨(R u84 Z999 84),Z6532,(R u84 Z999 84),(R u84 Z999 84)⟩,(R (R Z2448 u109 109) u127 127),Z3789,(R (R Z5319 u27 27) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5385,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z6680 u104 104),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,(R u57 Z2509 57),Z3866⟩,⟨⟨(R u102 Z291 102),(R (R Z5621 u32 32) u117 117),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z7418 u104 104),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,(R u126 (R u102 Z2815 102) 126),(R Z4621 u109 109)⟩,⟨⟨Z526,(R (R Z5832 u109 109) u117 117),Z526,Z526⟩,⟨Z1820,(R (R Z7808 u104 104) u108 108),Z1820,Z1820⟩,(R (R (R Z3123 u92 92) u108 108) u122 122),(R Z4899 u117 117)⟩,⟨⟨Z805,(R (R Z6312 u28 28) u92 92),Z805,Z805⟩,Z2194,Z3550,(R Z5195 u32 32)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5415,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1124,(R (R Z6841 u28 28) u92 92),Z1124,Z1124⟩,(R Z2607 u122 122),(R Z4020 u109 109)⟩,⟨⟨(R u71 Z332 71),(R (R Z5648 u32 32) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1657 u92 92) u95 95),(R (R (R Z7527 u28 28) u92 92) u108 108),(R (R Z1657 u92 92) u95 95),(R (R Z1657 u92 92) u95 95)⟩,(R (R Z2877 u117 117) u127 127),(R Z4736 u27 27)⟩,⟨⟨Z577,(R Z5869 u117 117),Z577,Z577⟩,(R Z1868 u108 108),(R Z3315 u127 127),(R Z4948 u117 117)⟩,⟨⟨(R u65 Z854 65),Z6404,(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z2240 u108 108),Z3644,Z5249⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5452 u27 27),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1209 84),(R (R Z6949 u28 28) u92 92),(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2662,(R Z4284 u109 109)⟩,⟨⟨(R u71 Z365 71),Z5693,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R (R Z7648 u28 28) u92 92) u108 108),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4793⟩,⟨⟨(R u74 Z679 74),Z6076,(R u74 Z679 74),(R u74 Z679 74)⟩,Z1977,Z3376,(R Z4985 u32 32)⟩,⟨⟨Z909,(R Z6476 u104 104),Z909,Z909⟩,Z2310,Z3729,(R Z5294 u117 117)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z5494 u27 27),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u57 (R u29 Z1242 29) 57),(R (R Z7288 u52 52) u108 108),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,Z2706,(R Z4441 u32 32)⟩,⟨⟨(R u74 Z472 74),Z5799,(R u74 Z472 74),(R u74 Z472 74)⟩,⟨Z1779,(R (R (R Z7749 u28 28) u92 92) u104 104),Z1779,Z1779⟩,(R u63 (R u57 Z3030 57) 63),(R Z4845 u117 117)⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z6232,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,(R u71 Z2023 71),Z3469,(R Z5033 u109 109)⟩,⟨⟨(R u84 Z1006 84),(R (R (R Z6564 u28 28) u52 52) u92 92),(R u84 Z1006 84),(R u84 Z1006 84)⟩,(R Z2452 u127 127),Z3806,(R Z5324 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5392 u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1082,(R (R Z6696 u52 52) u108 108),Z1082,Z1082⟩,(R u121 Z2541 121),Z3881⟩,⟨⟨(R (R (R u7 Z317 7) u15 15) u23 23),(R (R Z5626 u32 32) u109 109),(R (R (R u7 Z317 7) u15 15) u23 23),(R (R (R u7 Z317 7) u15 15) u23 23)⟩,⟨(R u31 (R u29 Z1461 29) 31),(R (R (R Z7451 u28 28) u52 52) u92 92),(R u31 (R u29 Z1461 29) 31),(R u31 (R u29 Z1461 29) 31)⟩,Z2826,(R Z4628 u109 109)⟩,⟨⟨Z540,Z5840,Z540,Z540⟩,⟨Z1827,(R (R Z7828 u52 52) u108 108),Z1827,Z1827⟩,(R u126 Z3201 126),(R Z4929 u109 109)⟩,⟨⟨Z809,(R Z6332 u104 104),Z809,Z809⟩,Z2210,Z3568,Z5205⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5436 u27 27) u32 32),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1128,(R (R Z6845 u28 28) u92 92),Z1128,Z1128⟩,Z2613,Z4100⟩,⟨⟨(R u7 Z336 7),Z5675,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u1 Z1666 1),(R (R Z7589 u28 28) u92 92),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),Z4768⟩,⟨⟨(R u29 Z609 29),Z5984,(R u29 Z609 29),(R u29 Z609 29)⟩,(R Z1893 u38 38),Z3326,(R Z4954 u27 27)⟩,⟨⟨Z882,Z6424,Z882,Z882⟩,Z2249,Z3661,(R Z5254 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5476 u27 27),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1217,(R (R Z6994 u28 28) u92 92),Z1217,Z1217⟩,Z2693,Z4307⟩,⟨⟨Z387,(R Z5698 u117 117),Z387,Z387⟩,⟨(R u102 Z1744 102),(R Z7687 u52 52),(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R u121 Z2957 121),(R (R Z4800 u27 27) u32 32)⟩,⟨⟨Z692,Z6172,Z692,Z692⟩,(R u7 Z1987 7),Z3384,Z4995⟩,⟨⟨(R (R Z940 u20 20) u23 23),Z6492,(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,(R u46 (R (R Z2370 u38 38) u42 42) 46),Z3756,Z5300⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5499 u27 27) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1276 121),(R (R Z7333 u28 28) u92 92),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u84 Z2710 84),Z4479⟩,⟨⟨(R u106 (R u74 Z481 74) 106),Z5814,(R u106 (R u74 Z481 74) 106),(R u106 (R u74 Z481 74) 106)⟩,⟨Z1791,(R (R (R Z7754 u28 28) u92 92) u104 104),Z1791,Z1791⟩,(R u121 Z3058 121),Z4869⟩,⟨⟨Z787,Z6248,Z787,Z787⟩,(R Z2053 u38 38),Z3498,(R Z5038 u117 117)⟩,⟨⟨(R (R u84 Z1017 84) u92 92),Z6632,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,(R u46 Z2456 46),Z3827,(R (R Z5344 u32 32) u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20246 ok20246)
