import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s39155 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 5771689995) (lf 7969876222341210996748) (lf 57349)) (node (lf 125355869642884) (lf 94566456066088) (lf 882809985267433534) (lf 125355869642884)) (node (lf 7315529797) (lf 1035933474257322048) (lf 7315529797) (lf 7315529797)) (node (lf 1007723) (lf 16443179040) (lf 1007723) (lf 1007723))) (node (node (lf 614411) (lf 9328869434) (lf 999890386807996438) (lf 614411)) (node (lf 4228243499) (lf 125352782102568) (lf 4228243499) (lf 4228243499)) (node (lf 48934106603593) (lf 1008922873220038740) (lf 48934106603593) (lf 48934106603593)) (node (lf 3277083) (lf 1103512761998884906) (lf 3277083) (lf 3277083))) (node (node (lf 3422773267) (lf 126452897726554) (lf 122058541875232) (lf 3422773267)) (node (lf 9076653869361651925158) (lf 100061598400566) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 195720318328900) (lf 1103458883646619656) (lf 195720318328900) (lf 195720318328900)) (node (lf 3260743) (lf 5682263782215928414216) (lf 3260743) (lf 3260743))) (node (node (lf 86871821664394) (lf 85767678803996) (lf 882796791127900198) (lf 86871821664394)) (node (lf 15235326147) (lf 1026926274868150330) (lf 15235326147) (lf 15235326147)) (node (lf 1958125) (lf 134700106776596) (lf 1958125) (lf 1958125)) (node (lf 3375481) (lf 999917873659576328) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1597573) (lf 954857684640038923) (lf 855765297221861396) (lf 1597573)) (node (lf 1035927981531652230) (lf 6040272936) (lf 7969903274725300846660) (lf 1035927981531652230)) (node (lf 16040714443) (lf 1116998269160849472) (lf 16040714443) (lf 16040714443)) (node (lf 1720444884832141422) (lf 137999850700838) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 253969) (lf 954868683179196480) (lf 972859988790263830) (lf 253969)) (node (lf 1450033) (lf 94564040261676) (lf 1450033) (lf 1450033)) (node (lf 15101272265) (lf 8456454230) (lf 15101272265) (lf 15101272265)) (node (lf 3408169) (lf 138002669437008) (lf 3408169) (lf 3408169))) (node (node (lf 10182981046450943836164) (lf 1035953267681312868) (lf 972868789983707174) (lf 10182981046450943836164)) (node (lf 11585104751532957843482) (lf 864791192469504054) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16040911075) (lf 1130500272620437512) (lf 16040911075) (lf 16040911075)) (node (lf 3473749) (lf 7674539163777948139528) (lf 3473749) (lf 3473749))) (node (node (lf 990878240020267148) (lf 7822320292945868685340) (lf 101166478835754) (lf 990878240020267148)) (node (lf 1026937276696404100) (lf 116555346772026) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 811059) (lf 1130517865612050452) (lf 811059) (lf 811059)) (node (lf 3359103) (lf 7969660049559096819724) (lf 3359103) (lf 3359103)))) (node (node (node (lf 9463472261) (lf 100064618299446) (lf 936849887495585812) (lf 9463472261)) (node (lf 95669055742090) (lf 109957203165224) (lf 999917878088761418) (lf 95669055742090)) (node (lf 5839167571) (lf 109958277054536) (lf 5839167571) (lf 5839167571)) (node (lf 3482023) (lf 138002669273168) (lf 3482023) (lf 3482023))) (node (node (lf 1302663) (lf 109960491647048) (lf 6272640667264605274138) (lf 1302663)) (node (lf 483379) (lf 9150485875051465343020) (lf 483379) (lf 483379)) (node (lf 123160269275294) (lf 123152416637018) (lf 123160269275294) (lf 123160269275294)) (node (lf 3260721) (lf 1103496271069052996) (lf 3260721) (lf 3260721))) (node (node (lf 12282224791) (lf 774704900767809564) (lf 12349374534) (lf 12282224791)) (node (lf 69823216672799) (lf 954863185017077814) (lf 69823216672799) (lf 69823216672799)) (node (lf 136354878750920) (lf 1103512759717183496) (lf 136354878750920) (lf 136354878750920)) (node (lf 3408225) (lf 747672309632122888) (lf 3408225) (lf 3408225))) (node (node (lf 14966579351) (lf 1026906483659030556) (lf 7674728336952530599984) (lf 14966579351)) (node (lf 48933703852101) (lf 1117015860944044090) (lf 48933703852101) (lf 48933703852101)) (node (lf 1859763) (lf 1130507970141470742) (lf 1859763) (lf 1859763)) (node (lf 85770966990876) (lf 999883789067042828) (lf 85770966990876) (lf 85770966990876)))) (node (node (node (lf 1122439) (lf 100064887128118) (lf 693636810684973078) (lf 1122439)) (node (lf 130304007577765) (lf 125351037157416) (lf 130304007577765) (lf 130304007577765)) (node (lf 117112149942421) (lf 116554273046612) (lf 117112149942421) (lf 117112149942421)) (node (lf 3244303) (lf 1103500667102363686) (lf 3244303) (lf 3244303))) (node (node (lf 5436088337) (lf 1117009264881107028) (lf 93469494558752) (lf 5436088337)) (node (lf 65425170161703) (lf 1008900881645305900) (lf 65425170161703) (lf 65425170161703)) (node (lf 123709958062288) (lf 1026943868799320160) (lf 123709958062288) (lf 123709958062288)) (node (lf 3506491) (lf 1103500669920936016) (lf 3506491) (lf 3506491))) (node (node (lf 118759605059720) (lf 774704904928591900) (lf 972891879727890512) (lf 118759605059720)) (node (lf 175926222913568) (lf 9150593966940080570422) (lf 175926222913568) (lf 175926222913568)) (node (lf 7315742765) (lf 1130507969470382092) (lf 7315742765) (lf 7315742765)) (node (lf 3391851) (lf 855758700689211400) (lf 3391851) (lf 3391851))) (node (node (lf 6644129827) (lf 1026906485403975708) (lf 909834889216999492) (lf 6644129827)) (node (lf 1663051) (lf 900825487046672448) (lf 1663051) (lf 1663051)) (node (lf 7986667575) (lf 1130496975293464602) (lf 7986667575) (lf 7986667575)) (node (lf 85771235967004) (lf 828753600296828940) (lf 85771235967004) (lf 85771235967004))))) (node (node (node (node (lf 548869) (lf 126450682626059) (lf 999910177346502668) (lf 548869)) (node (lf 56628003282983) (lf 954863182198259752) (lf 972881979022819390) (lf 56628003282983)) (node (lf 1495254455284170764) (lf 8412724209487914467392) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 25502367852) (lf 138001863180320) (lf 25502367852) (lf 25502367852))) (node (node (lf 1663115) (lf 126453166161978) (lf 792716002487304214) (lf 1663115)) (node (lf 7449600047) (lf 8456585256) (lf 7449600047) (lf 7449600047)) (node (lf 66526426882121) (lf 1026937271729553492) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178785) (lf 138000521019440) (lf 3178785) (lf 3178785))) (node (node (lf 12013707411) (lf 7114276875) (lf 114354578571296) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 100062672142390) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15906676901) (lf 1103464381204840456) (lf 15906676901) (lf 15906676901)) (node (lf 3457353) (lf 7231790284410349322248) (lf 3457353) (lf 3457353))) (node (node (lf 15944730714125) (lf 85769020981276) (lf 909818389160575014) (lf 15944730714125)) (node (lf 1613893) (lf 105561572507706) (lf 1613893) (lf 1613893)) (node (lf 1941713) (lf 1103473178103300116) (lf 1941713) (lf 1941713)) (node (lf 3473785) (lf 5682263784414951669772) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1204363) (lf 94567328858156) (lf 972858889278324756) (lf 1204363)) (node (lf 162730942472200) (lf 8456192040) (lf 8781623064364780814404) (lf 162730942472200)) (node (lf 5436465225) (lf 8486457146985404858440) (lf 5436465225) (lf 5436465225)) (node (lf 3162371) (lf 138000521789488) (lf 3162371) (lf 3162371))) (node (node (lf 385055) (lf 1035933476472012864) (lf 8781623039076013375510) (lf 385055)) (node (lf 91880723694654925561987088) (lf 94566456180780) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 50033349713947) (lf 123153758814294) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195179) (lf 138004682702958) (lf 3195179) (lf 3195179))) (node (node (lf 14295474325) (lf 125352782102535) (lf 882798996459388970) (lf 14295474325)) (node (lf 12684992669) (lf 8265042165009354391606) (lf 12684992669) (lf 12684992669)) (node (lf 16577781927) (lf 1103489669972656136) (lf 16577781927) (lf 16577781927)) (node (lf 3408215) (lf 936823494652723208) (lf 3408215) (lf 3408215))) (node (node (lf 990895282651824268) (lf 900805694495195164) (lf 999903582289903658) (lf 990895282651824268)) (node (lf 56630687883331) (lf 123151745466426) (lf 56630687883331) (lf 56630687883331)) (node (lf 2056437) (lf 1130534358286712852) (lf 2056437) (lf 2056437)) (node (lf 3473791) (lf 738672811656265740) (lf 3473791) (lf 3473791)))) (node (node (node (lf 10000375941) (lf 864791188308672523) (lf 7969876226739257507860) (lf 10000375941)) (node (lf 26941055131661) (lf 109958276907048) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916739) (lf 9150593976835685220424) (lf 14295916739) (lf 14295916739)) (node (lf 3211529) (lf 134706147655790) (lf 3211529) (lf 3211529))) (node (node (lf 1695903) (lf 109960223342664) (lf 7010528444612839030810) (lf 1695903)) (node (lf 12282388643) (lf 8486457131592242069548) (lf 12282388643) (lf 12282388643)) (node (lf 193520556769360) (lf 125351439925338) (lf 193520556769360) (lf 193520556769360)) (node (lf 3424565) (lf 1130534361507938372) (lf 3424565) (lf 3424565))) (node (node (lf 14563860629) (lf 85767678656540) (lf 130854233079918) (lf 14563860629)) (node (lf 106115691372719) (lf 100062672371766) (lf 106115691372719) (lf 106115691372719)) (node (lf 61030076801099) (lf 1103464381473275916) (lf 61030076801099) (lf 61030076801099)) (node (lf 3375461) (lf 7231889363602151653384) (lf 3375461) (lf 3375461))) (node (node (lf 53330676293661) (lf 85770363387932) (lf 972874282441424944) (lf 53330676293661)) (node (lf 12101460473106039095364) (lf 126450951569466) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 2007269) (lf 1130514567211335702) (lf 2007269) (lf 2007269)) (node (lf 85771235573788) (lf 855760899175350284) (lf 85771235573788) (lf 85771235573788)))) (node (node (node (lf 40134926016521) (lf 100064014286859) (lf 122055857274902) (lf 40134926016521)) (node (lf 6936768500368374268044) (lf 125351037190184) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 9003002018649834406084) (lf 116555346788436) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3178773) (lf 1130534359494672422) (lf 3178773) (lf 3178773))) (node (node (lf 14026940557) (lf 123154362794070) (lf 101166210138144) (lf 14026940557)) (node (lf 11437512784544503578646) (lf 9150611975841031946284) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7181475939) (lf 1117015860944126048) (lf 7181475939) (lf 7181475939)) (node (lf 3277119) (lf 1130534362313244752) (lf 3277119) (lf 3277119))) (node (node (lf 50031738724379) (lf 7084369465202851627036) (lf 828755801064947750) (lf 50031738724379)) (node (lf 869299194305118384) (lf 1026920779055136822) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1941733) (lf 137998105100300) (lf 1941733) (lf 1941733)) (node (lf 3539307) (lf 882780298453483528) (lf 3539307) (lf 3539307))) (node (node (lf 15235063971) (lf 1116978477548781596) (lf 1071964475802632260) (lf 15235063971)) (node (lf 58829979607107) (lf 8486457142587358347328) (lf 58829979607107) (lf 58829979607107)) (node (lf 136356019617974) (lf 1130511268944838682) (lf 136356019617974) (lf 136356019617974)) (node (lf 85770362912779) (lf 828755799320117260) (lf 85770362912779) (lf 85770362912779))))) (node (node (node (node (lf 286739) (lf 9060728872) (lf 6125012668180596998164) (lf 286739)) (node (lf 88859811084653856798556166) (lf 1035927976698888232) (lf 999913479236878398) (lf 88859811084653856798556166)) (node (lf 7449747535) (lf 8486529200181396406336) (lf 7449747535) (lf 7449747535)) (node (lf 2007277) (lf 134704133701664) (lf 2007277) (lf 2007277))) (node (node (lf 80999653353768227677749252) (lf 9329000506) (lf 936849887629803542) (lf 80999653353768227677749252)) (node (lf 16040468655) (lf 819749695953223724) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769417) (lf 1117009263874359380) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293473) (lf 138003608895536) (lf 3293473) (lf 3293473))) (node (node (lf 14161207443) (lf 136348770959450) (lf 122060286918688) (lf 14161207443)) (node (lf 16711688377) (lf 7822284278442500816950) (lf 16711688377) (lf 16711688377)) (node (lf 61029808365639) (lf 134699301470216) (lf 61029808365639) (lf 61029808365639)) (node (lf 3490125) (lf 738672811387830280) (lf 3490125) (lf 3490125))) (node (node (lf 1279039888305586188) (lf 7822284264148849655836) (lf 1071947978161831974) (lf 1279039888305586188)) (node (lf 6778691653) (lf 1008916274136809530) (lf 6778691653) (lf 6778691653)) (node (lf 1007735) (lf 134702523645972) (lf 1007735) (lf 1007735)) (node (lf 3219847) (lf 6272559594774731063308) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597603) (lf 1035922481624170540) (lf 936838892379308052) (lf 1597603)) (node (lf 58827831894059) (lf 105559156588584) (lf 1071967769371164742) (lf 58827831894059)) (node (lf 14027448521) (lf 109957203279944) (lf 14027448521) (lf 14027448521)) (node (lf 3227907) (lf 134702926430270) (lf 3227907) (lf 3227907))) (node (node (lf 1187979) (lf 1116998269764829248) (lf 855768595756744730) (lf 1187979)) (node (lf 11879702701) (lf 8486367059599694495788) (lf 11879702701) (lf 11879702701)) (node (lf 12765696388194831515674) (lf 125352782102614) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3326251) (lf 1130517868430622782) (lf 3326251) (lf 3326251))) (node (node (lf 47832446984211) (lf 1117019160485757030) (lf 855780697230000176) (lf 47832446984211)) (node (lf 35738356244527) (lf 9150485880549023481910) (lf 35738356244527) (lf 35738356244527)) (node (lf 15504023753) (lf 1103492968507588616) (lf 15504023753) (lf 15504023753)) (node (lf 3359067) (lf 101166076723208) (lf 3359067) (lf 3359067))) (node (node (lf 4228128799) (lf 954848888949997596) (lf 882806693846089776) (lf 4228128799)) (node (lf 98531217821735768159698950) (lf 125351037190202) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2056439) (lf 134701181485078) (lf 2056439) (lf 2056439)) (node (lf 105562176487435) (lf 6272586616372495335436) (lf 105562176487435) (lf 105562176487435)))) (node (node (node (lf 13221666949) (lf 100064618528822) (lf 7674755343157132083220) (lf 13221666949)) (node (lf 1351139264859291660) (lf 116554273030184) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 48933972254741) (lf 9150611991234194735176) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326217) (lf 134702523793446) (lf 3326217) (lf 3326217))) (node (node (lf 1140957193) (lf 116557292945492) (lf 122058139975706) (lf 1140957193)) (node (lf 20669939732) (lf 1008900880974135340) (lf 20669939732) (lf 20669939732)) (node (lf 1585320401054597152) (lf 1117019159478976602) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3359031) (lf 134704670638150) (lf 3359031) (lf 3359031))) (node (node (lf 12416360585) (lf 1116978477548240924) (lf 107763145949252) (lf 12416360585)) (node (lf 105565935550622) (lf 1026920777310224438) (lf 105565935550622) (lf 105565935550622)) (node (lf 109412288176133265261609034) (lf 137998104789004) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3506533) (lf 855785093397463048) (lf 3506533) (lf 3506533))) (node (node (lf 10625756967207516225564) (lf 85769021243420) (lf 8781623053369664536624) (lf 10625756967207516225564)) (node (lf 114912455598217) (lf 8456585274) (lf 114912455598217) (lf 114912455598217)) (node (lf 8121147495) (lf 1130522263792844822) (lf 8121147495) (lf 8121147495)) (node (lf 954848892238331932) (lf 972854491231813644) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 9740205152083120300038) (lf 109960491499578) (lf 101166076837910) (lf 9740205152083120300038)) (node (lf 8707709974640019669132) (lf 8456454184) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9003002018649834291348) (lf 1035944469373599828) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3211543) (lf 1130507971483648042) (lf 3211543) (lf 3211543))) (node (node (lf 936845489248239752) (lf 9060565078) (lf 122056931065888) (lf 936845489248239752)) (node (lf 105015777091735) (lf 1035922480751755308) (lf 105015777091735) (lf 105015777091735)) (node (lf 15504023779) (lf 1035953267077333092) (lf 15504023779) (lf 15504023779)) (node (lf 3408193) (lf 1130534362850115672) (lf 3408193) (lf 3408193))) (node (node (lf 85232590831888008332066826) (lf 819740900128636956) (lf 882806693175001126) (lf 85232590831888008332066826)) (node (lf 106115490054320) (lf 1116992771199942710) (lf 106115490054320) (lf 106115490054320)) (node (lf 69826438324327) (lf 1130517865075179532) (lf 69826438324327) (lf 69826438324327)) (node (lf 3309935) (lf 8781532959386884407304) (lf 3309935) (lf 3309935))) (node (node (lf 12013887651) (lf 900814488306286632) (lf 130854232637510) (lf 12013887651)) (node (lf 13624688778) (lf 105559156768832) (lf 13624688778) (lf 13624688778)) (node (lf 206716307161176) (lf 1130522264061280282) (lf 206716307161176) (lf 206716307161176)) (node (lf 94560953106443) (lf 792710504929165324) (lf 94560953106443) (lf 94560953106443))))) (node (node (node (node (lf 1106053) (lf 94561892663307) (lf 693635711173345300) (lf 1106053)) (node (lf 127005338427555) (lf 105557411708968) (lf 936856480001867844) (lf 127005338427555)) (node (lf 14027448523) (lf 9150620994035402981440) (lf 14027448523) (lf 14027448523)) (node (lf 1941693) (lf 16443490336) (lf 1941693) (lf 1941693))) (node (node (lf 774698310208405636) (lf 9060728890) (lf 7674728322658879438870) (lf 774698310208405636)) (node (lf 12819226791) (lf 819749697295401004) (lf 12819226791) (lf 12819226791)) (node (lf 15101272277) (lf 125351037190230) (lf 15101272277) (lf 15101272277)) (node (lf 3227943) (lf 16443179078) (lf 3227943) (lf 3227943))) (node (node (lf 1220629) (lf 1026943869403299936) (lf 882796797436133414) (lf 1220629)) (node (lf 34638576050203) (lf 8412580088802280210486) (lf 34638576050203) (lf 34638576050203)) (node (lf 65427854647335) (lf 1103473177297993736) (lf 65427854647335) (lf 65427854647335)) (node (lf 3342673) (lf 7674521149379438624776) (lf 3342673) (lf 3342673))) (node (node (lf 121506572230797) (lf 8486367050803601473564) (lf 8781623047872106397734) (lf 121506572230797)) (node (lf 954873085387358340) (lf 1117002666804314170) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1007715) (lf 1130511268542185492) (lf 1007715) (lf 1007715)) (node (lf 3441021) (lf 7231790286609372577804) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1409359877) (lf 1116987274916986924) (lf 999890386673778708) (lf 1409359877)) (node (lf 90068884532267569981440010) (lf 1116998268757737512) (lf 122060286918726) (lf 90068884532267569981440010)) (node (lf 14027399313) (lf 109958277021768) (lf 14027399313) (lf 14027399313)) (node (lf 3318163) (lf 16845668422) (lf 3318163) (lf 3318163))) (node (node (lf 1695889) (lf 954873081225707592) (lf 972862187813208090) (lf 1695889)) (node (lf 12953460881) (lf 7822320301741961707564) (lf 12953460881) (lf 12953460881)) (node (lf 15034212558) (lf 136347495776342) (lf 15034212558) (lf 15034212558)) (node (lf 3522861) (lf 1130534361105285182) (lf 3522861) (lf 3522861))) (node (node (lf 10256777044239291965446) (lf 9060728938) (lf 936845490522816560) (lf 10256777044239291965446)) (node (lf 69823350956063) (lf 8412670160794827784246) (lf 69823350956063) (lf 69823350956063)) (node (lf 2040037) (lf 1103500665089097736) (lf 2040037) (lf 2040037)) (node (lf 3490139) (lf 972867688593031176) (lf 3490139) (lf 3490139))) (node (node (lf 10671579287) (lf 9150539909450900865052) (lf 122058140155952) (lf 10671579287)) (node (lf 40136939708425) (lf 8456454202) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056419) (lf 1130496975025029142) (lf 2056419) (lf 2056419)) (node (lf 123154362793995) (lf 693631313126834188) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 73735) (lf 1008906381418037302) (lf 693636808134836246) (lf 73735)) (node (lf 103915460059301) (lf 116555346772008) (lf 103915460059301) (lf 103915460059301)) (node (lf 1531272257522401300) (lf 1035937873914544200) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3260685) (lf 134701315047462) (lf 3260685) (lf 3260685))) (node (node (lf 2214731785) (lf 1026937272333533268) (lf 936833390257684506) (lf 2214731785)) (node (lf 34638307680295) (lf 1035922479141044268) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709890961617) (lf 136347898544218) (lf 123709890961617) (lf 123709890961617)) (node (lf 3359035) (lf 1130517869235929162) (lf 3359035) (lf 3359035))) (node (node (lf 101165137297544) (lf 7379472334386467536924) (lf 114360215797830) (lf 101165137297544)) (node (lf 1581121) (lf 100064014581814) (lf 1581121) (lf 1581121)) (node (lf 109412288176132714901618730) (lf 1130496974353940492) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3424615) (lf 972878683709308936) (lf 3424615) (lf 3424615))) (node (node (lf 2886000675) (lf 9150593952646429409308) (lf 972881985465417790) (lf 2886000675)) (node (lf 14564335817) (lf 8265042170506912530496) (lf 14564335817) (lf 14564335817)) (node (lf 8523800663) (lf 137999044313114) (lf 8523800663) (lf 8523800663)) (node (lf 85771235835932) (lf 855774098549620748) (lf 85771235835932) (lf 85771235835932)))) (node (node (node (lf 1138699) (lf 5771837451) (lf 122056797765654) (lf 1138699)) (node (lf 3288719399) (lf 123153758814248) (lf 3288719399) (lf 3288719399)) (node (lf 12618104419557713788998) (lf 8412724220483030745172) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3326231) (lf 1130517867088445482) (lf 3326231) (lf 3326231))) (node (node (lf 3422724115) (lf 9060728918) (lf 12348604448) (lf 3422724115)) (node (lf 105015642841239) (lf 864791188308705334) (lf 105015642841239) (lf 105015642841239)) (node (lf 1603340847750594628) (lf 126452293779558) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3547567) (lf 630578716770140168) (lf 3547567) (lf 3547567))) (node (node (lf 711654513434574986) (lf 9150404801462079504412) (lf 972878685722574886) (lf 711654513434574986)) (node (lf 5033746499) (lf 954868679756480570) (lf 5033746499) (lf 5033746499)) (node (lf 69826438291503) (lf 1130534357749841932) (lf 69826438291503) (lf 69826438291503)) (node (lf 3391859) (lf 122054918062088) (lf 3391859) (lf 3391859))) (node (node (lf 94569074278532) (lf 1026915279751708712) (lf 122059750834256) (lf 94569074278532)) (node (lf 5436432397) (lf 1116998268757917760) (lf 5436432397) (lf 5436432397)) (node (lf 16711884985) (lf 16845668384) (lf 16711884985) (lf 16711884985)) (node (lf 9328607272) (lf 855760899712466956) (lf 9328607272) (lf 9328607272)))))) (node (node (node (node (node (lf 90117) (lf 9328869416) (lf 909804095509413900) (lf 90117)) (node (lf 1368103) (lf 100059450884136) (lf 7674728344649111994430) (lf 1368103)) (node (lf 5436383245) (lf 105560230543424) (lf 5436383245) (lf 5436383245)) (node (lf 1007707) (lf 16845832224) (lf 1007707) (lf 1007707))) (node (node (lf 1155211) (lf 123154631229498) (lf 828755799991205910) (lf 1155211)) (node (lf 7449468971) (lf 1117019159478976552) (lf 7449468971) (lf 7449468971)) (node (lf 66526426882133) (lf 8486529211176512684116) (lf 66526426882133) (lf 66526426882133)) (node (lf 3375389) (lf 1130534359763107882) (lf 3375389) (lf 3375389))) (node (node (lf 5570256915) (lf 126450683035659) (lf 107756837699616) (lf 5570256915)) (node (lf 9076653869361651925142) (lf 1008906378532044854) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15369789637) (lf 1130480481410842632) (lf 15369789637) (lf 15369789637)) (node (lf 3293511) (lf 666607513789169672) (lf 3293511) (lf 3293511))) (node (node (lf 1286173) (lf 85767947239452) (lf 7674728331454972461094) (lf 1286173)) (node (lf 14161633475) (lf 1035933474257109050) (lf 14161633475) (lf 14161633475)) (node (lf 1958097) (lf 137998641659924) (lf 1958097) (lf 1958097)) (node (lf 3408249) (lf 8781623031379431981064) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1204359) (lf 954857688331354156) (lf 882786895388737556) (lf 1204359)) (node (lf 26940786663433) (lf 126450682773544) (lf 7969930296323065118788) (lf 26940786663433)) (node (lf 16040845519) (lf 954873077937373256) (lf 16040845519) (lf 16040845519)) (node (lf 14093884496544902529086) (lf 134701584252970) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 647185) (lf 105562176667712) (lf 122055857586198) (lf 647185)) (node (lf 35737416622121) (lf 1035922479140782124) (lf 35737416622121) (lf 35737416622121)) (node (lf 16711950553) (lf 1026943867054456918) (lf 16711950553) (lf 16711950553)) (node (lf 3457321) (lf 134704671424600) (lf 3457321) (lf 3457321))) (node (node (lf 10537312403) (lf 125351439925259) (lf 792727003911815210) (lf 10537312403)) (node (lf 11585104749883086422042) (lf 7822320307239519846454) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15504007335) (lf 134702523547656) (lf 15504007335) (lf 15504007335)) (node (lf 3490133) (lf 101164196823048) (lf 3490133) (lf 3490133))) (node (node (lf 990895282651873428) (lf 900805693153017884) (lf 909828291207708714) (lf 990895282651873428)) (node (lf 47833655337027) (lf 1117009263874179130) (lf 47833655337027) (lf 47833655337027)) (node (lf 679987) (lf 1103500665894404116) (lf 679987) (lf 679987)) (node (lf 3383707) (lf 999880490532110348) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10000343173) (lf 100059450884107) (lf 882786895523250196) (lf 10000343173)) (node (lf 94569476931722) (lf 1008916274136809512) (lf 999917878491414608) (lf 94569476931722)) (node (lf 6107603027) (lf 1117002666804461640) (lf 6107603027) (lf 6107603027)) (node (lf 3547567) (lf 134704671260760) (lf 3547567) (lf 3547567))) (node (node (lf 1433735) (lf 1008916276754251848) (lf 828753601236353050) (lf 1433735)) (node (lf 417827) (lf 900814491930394668) (lf 417827) (lf 417827)) (node (lf 14966964382) (lf 1117015860944044122) (lf 14966964382) (lf 14966964382)) (node (lf 3309873) (lf 1103500669115629636) (lf 3309873) (lf 3309873))) (node (node (lf 819742003734659206) (lf 819740897712603164) (lf 114361558663248) (lf 819742003734659206)) (node (lf 96111964126363120197550110) (lf 1008906378532274230) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 61030211084363) (lf 1130534357481406472) (lf 61030211084363) (lf 61030211084363)) (node (lf 3440993) (lf 7674593206973476683784) (lf 3440993) (lf 3440993))) (node (node (lf 14966841503) (lf 1035913683047989276) (lf 7969876242132420296752) (lf 14966841503)) (node (lf 44535120437257) (lf 123153758814266) (lf 44535120437257) (lf 44535120437257)) (node (lf 1728691) (lf 1130511268676403222) (lf 1728691) (lf 1728691)) (node (lf 85771235426332) (lf 8781343810401557757964) (lf 85771235426332) (lf 85771235426332)))) (node (node (node (lf 1237127) (lf 1116992772206690358) (lf 747680004065984534) (lf 1237127)) (node (lf 103915728511117) (lf 7114244136) (lf 103915728511117) (lf 103915728511117)) (node (lf 121510599237829) (lf 1008922871206690900) (lf 121510599237829) (lf 121510599237829)) (node (lf 3260687) (lf 1130522264866586662) (lf 3260687) (lf 3260687))) (node (node (lf 5436219409) (lf 116557293273172) (lf 11006427168) (lf 5436219409)) (node (lf 65425170161687) (lf 9150593961442522431532) (lf 65425170161687) (lf 65425170161687)) (node (lf 123709823844560) (lf 1035951066711900256) (lf 123709823844560) (lf 123709823844560)) (node (lf 3522875) (lf 1130522267685158992) (lf 3522875) (lf 3522875))) (node (node (lf 118759605043336) (lf 9150359765465805717532) (lf 122059750670416) (lf 118759605043336)) (node (lf 106115691421881) (lf 1008906380545622070) (lf 106115691421881) (lf 106115691421881)) (node (lf 893029) (lf 1103489670241091596) (lf 893029) (lf 893029)) (node (lf 3441003) (lf 7674701293364533772296) (lf 3441003) (lf 3441003))) (node (node (lf 11208532131) (lf 1035913683316555804) (lf 936856486981271620) (lf 11208532131)) (node (lf 6107521091) (lf 954868679890862144) (lf 6107521091) (lf 6107521091)) (node (lf 16712130791) (lf 1130500273828397082) (lf 16712130791) (lf 16712130791)) (node (lf 1116978478555529244) (lf 7010510422517748121612) (lf 1116978478555529244) (lf 1116978478555529244))))) (node (node (node (node (lf 155659) (lf 9060565032) (lf 999913475881435148) (lf 155659)) (node (lf 56628540153895) (lf 100061329932328) (lf 122058541940798) (lf 56628540153895)) (node (lf 1695823) (lf 8486511185782886891584) (lf 1695823) (lf 1695823)) (node (lf 2056429) (lf 16442245152) (lf 2056429) (lf 2056429))) (node (node (lf 1155085) (lf 7114014727) (lf 999895884366217238) (lf 1155085)) (node (lf 11879702699) (lf 136347898544168) (lf 11879702699) (lf 11879702699)) (node (lf 53332287332425) (lf 1035944469642133588) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211553) (lf 1130514568956166192) (lf 3211553) (lf 3211553))) (node (node (lf 14161191059) (lf 9329000538) (lf 118753161953312) (lf 14161191059)) (node (lf 12953526455) (lf 1116992771199549494) (lf 12953526455) (lf 12953526455)) (node (lf 15369543845) (lf 1130485978969063432) (lf 15369543845) (lf 15369543845)) (node (lf 3490121) (lf 666607516339306504) (lf 3490121) (lf 3490121))) (node (node (lf 18143888187405) (lf 1116978477548388380) (lf 936839987327451174) (lf 18143888187405)) (node (lf 5704851525) (lf 954873077803057210) (lf 5704851525) (lf 5704851525)) (node (lf 1941681) (lf 1130494775867523092) (lf 1941681) (lf 1941681)) (node (lf 3506553) (lf 666609712812425228) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1335435) (lf 1008900883591462956) (lf 122055723057172) (lf 1335435)) (node (lf 1400875) (lf 900825483422728232) (lf 936859778536783942) (lf 1400875)) (node (lf 6510223433) (lf 954873079279550536) (lf 6510223433) (lf 6510223433)) (node (lf 3187075) (lf 16443179172) (lf 3187075) (lf 3187075))) (node (node (lf 647199) (lf 105562176831552) (lf 1071978767172091926) (lf 647199)) (node (lf 11215841098488869093392) (lf 7822284272944942678060) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1558312547387064394) (lf 1035953265466703958) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3244331) (lf 1130511271360757822) (lf 3244331) (lf 3244331))) (node (node (lf 14295408773) (lf 125352782102539) (lf 909820594223661098) (lf 14295408773)) (node (lf 105565801250972) (lf 8412616117599299239990) (lf 105565801250972) (lf 105565801250972)) (node (lf 1108016365720846502) (lf 1130511267736879112) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3424599) (lf 972852292208558088) (lf 3424599) (lf 3424599))) (node (node (lf 1302559) (lf 9150485866255372320796) (lf 936842186350706730) (lf 1302559)) (node (lf 56630687948871) (lf 7114244154) (lf 56630687948871) (lf 56630687948871)) (node (lf 2007267) (lf 1130488178931875862) (lf 2007267) (lf 2007267)) (node (lf 3506559) (lf 675616914617319436) (lf 3506559) (lf 3506559)))) (node (node (node (lf 11074117765) (lf 900819990092513334) (lf 999906879348441108) (lf 11074117765)) (node (lf 59926672416811) (lf 1117002666804314152) (lf 59926672416811) (lf 59926672416811)) (node (lf 14295916691) (lf 1008916276150272072) (lf 14295916691) (lf 14295916691)) (node (lf 3227913) (lf 138004682539118) (lf 3227913) (lf 3227913))) (node (node (lf 1695919) (lf 109960491778120) (lf 999892586099720218) (lf 1695919)) (node (lf 12282388627) (lf 954857686116761644) (lf 12282388627) (lf 12282388627)) (node (lf 193520556769312) (lf 1117018059967332442) (lf 193520556769312) (lf 193520556769312)) (node (lf 3473717) (lf 138002265882694) (lf 3473717) (lf 3473717))) (node (node (lf 12416376969) (lf 85767947091996) (lf 882809991575666750) (lf 12416376969)) (node (lf 106115691372703) (lf 1116992771199778870) (lf 106115691372703) (lf 106115691372703)) (node (lf 61030076801067) (lf 1130485979237498892) (lf 61030076801067) (lf 61030076801067)) (node (lf 3391845) (lf 7674611221371986198536) (lf 3391845) (lf 3391845))) (node (node (lf 53330676293649) (lf 1008892084881145884) (lf 122057602416688) (lf 53330676293649)) (node (lf 12101460473106039078920) (lf 1117019159478976570) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 2007253) (lf 1103496267982045206) (lf 2007253) (lf 2007253)) (node (lf 900805696441352220) (lf 882782497342226444) (lf 900805696441352220) (lf 900805696441352220)))) (node (node (node (lf 9740061023700435124228) (lf 105557411708939) (lf 747687708163620886) (lf 9740061023700435124228)) (node (lf 8707709976289488486564) (lf 126450683035688) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 9003002018649834406036) (lf 1117009263874195540) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3195157) (lf 1130500274902138922) (lf 3195157) (lf 3195157))) (node (node (lf 11879456905) (lf 123151745466379) (lf 855775192826560544) (lf 11879456905)) (node (lf 11437512780695877238806) (lf 1026915281496997932) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 7181492323) (lf 123153758896224) (lf 7181492323) (lf 7181492323)) (node (lf 3309887) (lf 134705074339928) (lf 3309887) (lf 3309887))) (node (node (lf 50031738740763) (lf 7379517370382741323804) (lf 7453250308979743342630) (lf 50031738740763)) (node (lf 106115624304824) (lf 1035927976967716918) (lf 106115624304824) (lf 106115624304824)) (node (lf 1941677) (lf 1103492968776024076) (lf 1941677) (lf 1941677)) (node (lf 3211631) (lf 7674728314962298044424) (lf 3211631) (lf 3211631))) (node (node (lf 11476983971) (lf 85770363551772) (lf 114361557975110) (lf 11476983971)) (node (lf 99740291233317385788735498) (lf 954868681233039424) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2039929) (lf 137999044624410) (lf 2039929) (lf 2039929)) (node (lf 85771236130844) (lf 765688907164893196) (lf 85771236130844) (lf 85771236130844))))) (node (node (node (node (lf 548883) (lf 8456044555) (lf 828747003763834900) (lf 548883)) (node (lf 88859811120682653817520134) (lf 100062672109608) (lf 999917877283455038) (lf 88859811120682653817520134)) (node (lf 5302214727) (lf 1026926275271098432) (lf 5302214727) (lf 5302214727)) (node (lf 2007261) (lf 138002668584992) (lf 2007261) (lf 2007261))) (node (node (lf 95118293082253) (lf 136348502523962) (lf 122058139942934) (lf 95118293082253)) (node (lf 11745452199) (lf 819749696221659180) (lf 11745452199) (lf 11745452199)) (node (lf 12691792317210438565960) (lf 116556689129556) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3326241) (lf 1130534360165761072) (lf 3326241) (lf 3326241))) (node (node (lf 12013756563) (lf 9060728922) (lf 1071975465952673824) (lf 12013756563)) (node (lf 136352328261814) (lf 864791189785149494) (lf 136352328261814) (lf 136352328261814)) (node (lf 56631493189671) (lf 137997836353544) (lf 56631493189671) (lf 56631493189671)) (node (lf 3178833) (lf 828744803935240200) (lf 3178833) (lf 3178833))) (node (node (lf 86322065875085) (lf 864776896133988380) (lf 7969930279830390702118) (lf 86322065875085)) (node (lf 125908377215173) (lf 1026930672914726970) (lf 125908377215173) (lf 125908377215173)) (node (lf 974947) (lf 138001058529300) (lf 974947) (lf 974947)) (node (lf 3375485) (lf 6493920523659648335884) (lf 3375485) (lf 3375485)))) (node (node (node (lf 7158066364012550996100) (lf 94565113888779) (lf 972867689398337556) (lf 7158066364012550996100)) (node (lf 90067113590792198824411146) (lf 1008911876090232872) (lf 972891874627551302) (lf 90067113590792198824411146)) (node (lf 15101206735) (lf 1008916274136924232) (lf 15101206735) (lf 15101206735)) (node (lf 3252619) (lf 138001461313598) (lf 3252619) (lf 3252619))) (node (node (lf 1187975) (lf 1116998270033264704) (lf 882790193923620890) (lf 1187975)) (node (lf 12953460911) (lf 864785693569187884) (lf 12953460911) (lf 12953460911)) (node (lf 15101305045) (lf 126450951569494) (lf 15101305045) (lf 15101305045)) (node (lf 3375405) (lf 1130522266477199422) (lf 3375405) (lf 3375405))) (node (node (lf 47832447049751) (lf 136348502524010) (lf 882802294994272304) (lf 47832447049751)) (node (lf 69823350956091) (lf 900819989488533558) (lf 69823350956091) (lf 69823350956091)) (node (lf 2040039) (lf 1130514566271811592) (lf 2040039) (lf 2040039)) (node (lf 3391835) (lf 90169080856584) (lf 3391835) (lf 3391835))) (node (node (lf 2080595991) (lf 8412670146501176623132) (lf 101166881488944) (lf 2080595991)) (node (lf 1646665) (lf 126450683035706) (lf 1646665) (lf 1646665)) (node (lf 2023651) (lf 137999716368406) (lf 2023651) (lf 2023651)) (node (lf 109960223064075) (lf 828747003226963980) (lf 109960223064075) (lf 109960223064075)))) (node (node (node (lf 13221798021) (lf 100064886964278) (lf 7969930269934786052116) (lf 13221798021)) (node (lf 1351139265060642828) (lf 1008922871206674472) (lf 1351139265060642828) (lf 1351139265060642828)) (node (lf 1531272257522516036) (lf 1026930674659786824) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3178765) (lf 101166210834470) (lf 3178765) (lf 3178765))) (node (node (lf 2214731789) (lf 116554004594699) (lf 7453340374375221149722) (lf 2214731789)) (node (lf 20669939732) (lf 94565114232876) (lf 20669939732) (lf 20669939732)) (node (lf 123710025212121) (lf 126452293746778) (lf 123710025212121) (lf 123710025212121)) (node (lf 3408183) (lf 16443490374) (lf 3408183) (lf 3408183))) (node (node (lf 14563844233) (lf 85770363011100) (lf 936856485639094340) (lf 14563844233)) (node (lf 105565935485086) (lf 1035927976699183158) (lf 105565935485086) (lf 105565935485086)) (node (lf 109412288176133265261609002) (lf 134701181403148) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3539301) (lf 882806691161735176) (lf 3539301) (lf 3539301))) (node (node (lf 87046201075363972919820304) (lf 1116978477548650524) (lf 882809992917844030) (lf 87046201075363972919820304)) (node (lf 14564270277) (lf 136347898544186) (lf 14564270277) (lf 14564270277)) (node (lf 8121147479) (lf 134705073799190) (lf 8121147479) (lf 8121147479)) (node (lf 85770967367708) (lf 747687707492532236) (lf 85770967367708) (lf 85770967367708)))) (node (node (node (lf 13490004101) (lf 116557292929082) (lf 90170020380694) (lf 13490004101)) (node (lf 8707709976289488437388) (lf 1026943867054456872) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48934106587159) (lf 116555346821204) (lf 48934106587159) (lf 48934106587159)) (node (lf 3227927) (lf 1130511270018580522) (lf 3227927) (lf 3227927))) (node (node (lf 1204243) (lf 7114244107) (lf 882802288551657504) (lf 1204243)) (node (lf 135802505339063) (lf 1116987273641803820) (lf 135802505339063) (lf 135802505339063)) (node (lf 15369789635) (lf 1117018059967381604) (lf 15369789635) (lf 15369789635)) (node (lf 3440961) (lf 138004683014254) (lf 3440961) (lf 3440961))) (node (node (lf 85232590957989897477251082) (lf 8412535038512355262492) (lf 101166210400294) (lf 85232590957989897477251082)) (node (lf 1597507) (lf 100064014712886) (lf 1597507) (lf 1597507)) (node (lf 61030076833871) (lf 1103500665357533196) (lf 61030076833871) (lf 61030076833871)) (node (lf 3342703) (lf 909801896486158344) (lf 3342703) (lf 3342703))) (node (node (lf 15235113123) (lf 954857684640038952) (lf 936859785516154954) (lf 15235113123)) (node (lf 113263322349706) (lf 1008911876090413120) (lf 113263322349706) (lf 113263322349706)) (node (lf 25233924184) (lf 138003608715290) (lf 25233924184) (lf 25233924184)) (node (lf 94567328481320) (lf 882806691430170636) (lf 94567328481320) (lf 94567328481320))))) (node (node (node (node (lf 1138821) (lf 94567328596012) (lf 7674539170375017906196) (lf 1138821)) (node (lf 819750800901554310) (lf 109955995090984) (lf 972885277557702724) (lf 819750800901554310)) (node (lf 14966989007) (lf 1035933475868033088) (lf 14966989007) (lf 14966989007)) (node (lf 1810621) (lf 16846143520) (lf 1810621) (lf 1810621))) (node (node (lf 774704907479523466) (lf 8456192011) (lf 7969876227838769135638) (lf 774704907479523466)) (node (lf 16040452263) (lf 819749698637578284) (lf 16040452263) (lf 16040452263)) (node (lf 136903762026697) (lf 126450683035734) (lf 136903762026697) (lf 136903762026697)) (node (lf 3260711) (lf 16845832262) (lf 3260711) (lf 3260711))) (node (node (lf 5704425491) (lf 1035951068658057312) (lf 91270471532582) (lf 5704425491)) (node (lf 32439015923739) (lf 8486367065097252634678) (lf 32439015923739) (lf 32439015923739)) (node (lf 13208400242012121219142) (lf 1130494775062216712) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3375445) (lf 999881589775319048) (lf 3375445) (lf 3375445))) (node (node (lf 103914386137229) (lf 864776897476165660) (lf 7453277332776530870314) (lf 103914386137229)) (node (lf 1026930679425286276) (lf 109959619084346) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1007699) (lf 134700107087892) (lf 1007699) (lf 1007699)) (node (lf 3473789) (lf 666609715362562060) (lf 3473789) (lf 3473789)))) (node (node (node (lf 4630585349) (lf 94567060717612) (lf 792714902975676436) (lf 4630585349)) (node (lf 96218878664867) (lf 105561572507688) (lf 1071975465952673862) (lf 96218878664867)) (node (lf 15101206673) (lf 1117002666804428872) (lf 15101206673) (lf 15101206673)) (node (lf 3350935) (lf 134703731736650) (lf 3350935) (lf 3350935))) (node (node (lf 1302667) (lf 109960223178824) (lf 765702106941571098) (lf 1302667)) (node (lf 864788446912544912) (lf 900814489246040108) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123160269275294) (lf 8456585302) (lf 123160269275294) (lf 123160269275294)) (node (lf 3178801) (lf 134703328313412) (lf 3178801) (lf 3178801))) (node (node (lf 84023517546408279781031942) (lf 8456585227) (lf 972874287541846064) (lf 84023517546408279781031942)) (node (lf 34638576148527) (lf 8486457137089800208438) (lf 34638576148527) (lf 34638576148527)) (node (lf 1876169) (lf 1130522262853320712) (lf 1876169) (lf 1876169)) (node (lf 3539291) (lf 122056797650952) (lf 3539291) (lf 3539291))) (node (node (lf 12819095707) (lf 954848891365916700) (lf 1071957878195994672) (lf 12819095707)) (node (lf 48933703852103) (lf 1026943867054456890) (lf 48933703852103) (lf 48933703852103)) (node (lf 2056403) (lf 1130500273559961622) (lf 2056403) (lf 2056403)) (node (lf 126452897726475) (lf 7453178237092054122508) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 188423) (lf 1035927978913873974) (lf 6272586621870053474326) (lf 188423)) (node (lf 95119232770189) (lf 1117009263874179112) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311307530437) (lf 1117002666804592712) (lf 119311307530437) (lf 119311307530437)) (node (lf 3293453) (lf 137999849930790) (lf 3293453) (lf 3293453))) (node (node (lf 3288473609) (lf 1026937269984591883) (lf 972862187813519386) (lf 3288473609)) (node (lf 34638307680279) (lf 94565114265644) (lf 34638307680279) (lf 34638307680279)) (node (lf 1013431976714764496) (lf 8486529217773582450784) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3391803) (lf 1130522267282505802) (lf 3391803) (lf 3391803))) (node (node (lf 118757323341960) (lf 7822194192156302082076) (lf 118758262374470) (lf 118757323341960)) (node (lf 35738356162593) (lf 8412724203990356328502) (lf 35738356162593) (lf 35738356162593)) (node (lf 1941613) (lf 1130500272888872972) (lf 1941613) (lf 1941613)) (node (lf 3457383) (lf 122058139828232) (lf 3457383) (lf 3457383))) (node (node (lf 3422871587) (lf 8486529180390187106332) (lf 122058542874686) (lf 3422871587)) (node (lf 14027399305) (lf 8486403099391829803072) (lf 14027399305) (lf 14027399305)) (node (lf 8523800631) (lf 134701181517850) (lf 8523800631) (lf 8523800631)) (node (lf 1008892087498440732) (lf 90169349292044) (lf 1008892087498440732) (lf 1008892087498440732)))) (node (node (node (lf 106507) (lf 9328836666) (lf 828753600967917590) (lf 106507)) (node (lf 4228259887) (lf 1035953265466703912) (lf 4228259887) (lf 4228259887)) (node (lf 12618104419557713788950) (lf 8486511196778003169364) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3162395) (lf 1103500667370799146) (lf 3162395) (lf 3162395))) (node (node (lf 5570207763) (lf 8456421387) (lf 111063023042592) (lf 5570207763)) (node (lf 105015642742935) (lf 900819985864540214) (lf 105015642742935) (lf 105015642742935)) (node (lf 195720318328930) (lf 1117019159881777254) (lf 195720318328930) (lf 195720318328930)) (node (lf 3162439) (lf 7231754255613330292744) (lf 3162439) (lf 3162439))) (node (node (lf 711654513434574986) (lf 819740902544556060) (lf 122058140074022) (lf 711654513434574986)) (node (lf 6644359235) (lf 105558888153146) (lf 6644359235) (lf 6644359235)) (node (lf 13503516619794991923246) (lf 1103464382010146836) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3424627) (lf 7969930263337716285448) (lf 3424627) (lf 3424627))) (node (node (lf 125355869642914) (lf 1035922479140667432) (lf 1071971072872398928) (lf 125355869642914)) (node (lf 7315480645) (lf 105561572687936) (lf 7315480645) (lf 7315480645)) (node (lf 1121531563521802424) (lf 137999849668640) (lf 1121531563521802424) (lf 1121531563521802424)) (node (lf 109960223064104) (lf 7453340366678639755276) (lf 109960223064104) (lf 109960223064104)))))) (node (node (node (node (node (lf 155653) (lf 123154362794024) (lf 936825693676290060) (lf 155653)) (node (lf 30239321546787) (lf 864791188308672552) (lf 7969876249829001691198) (lf 30239321546787)) (node (lf 1495254455284219972) (lf 1116998268757950528) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 1007675) (lf 138001460477984) (lf 1007675) (lf 1007675))) (node (node (lf 1269899) (lf 125351036928011) (lf 765694404723032086) (lf 1269899)) (node (lf 4228243495) (lf 126452293746728) (lf 4228243495) (lf 4228243495)) (node (lf 53332287348809) (lf 1026937270387376212) (lf 53332287348809) (lf 53332287348809)) (node (lf 3440925) (lf 134702523875376) (lf 3440925) (lf 3440925))) (node (node (lf 10134659219) (lf 126453166162010) (lf 936856480001851424) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 1026920777309962294) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15369789605) (lf 1103463281693196296) (lf 15369789605) (lf 15369789605)) (node (lf 3342663) (lf 738671711876186120) (lf 3342663) (lf 3342663))) (node (node (lf 18143888236565) (lf 1026906483658801180) (lf 7969876236634862157862) (lf 18143888236565)) (node (lf 15235375299) (lf 105560230330426) (lf 15235375299) (lf 15235375299)) (node (lf 1958065) (lf 134701181468692) (lf 1958065) (lf 1958065)) (node (lf 3424633) (lf 1071978766232567816) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1335431) (lf 94563771711499) (lf 81368558338068) (lf 1335431)) (node (lf 162730942472230) (lf 7114014760) (lf 999913479639531588) (lf 162730942472230)) (node (lf 1071978771065200842) (lf 954873078205808712) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 1720444884832141374) (lf 138000119136298) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 253963) (lf 105559156588555) (lf 1071939182068809750) (lf 253963)) (node (lf 35737416605737) (lf 94565114003500) (lf 35737416605737) (lf 35737416605737)) (node (lf 16711885001) (lf 123152416637014) (lf 16711885001) (lf 16711885001)) (node (lf 3522857) (lf 16443490488) (lf 3522857) (lf 3522857))) (node (node (lf 14295408787) (lf 1117018060974129252) (lf 101166479605802) (lf 14295408787)) (node (lf 12953559213) (lf 900819986804178998) (lf 12953559213) (lf 12953559213)) (node (lf 16577847527) (lf 138001058430984) (lf 16577847527) (lf 16577847527)) (node (lf 3539285) (lf 882780298318970888) (lf 3539285) (lf 3539285))) (node (node (lf 990895282651873420) (lf 8265042150715703230492) (lf 122058140106794) (lf 990895282651873420)) (node (lf 47834058006599) (lf 116556688949306) (lf 47834058006599) (lf 47834058006599)) (node (lf 13651140118577370775602) (lf 134705073782804) (lf 13651140118577370775602) (lf 13651140118577370775602)) (node (lf 3408255) (lf 8781316788803793485836) (lf 3408255) (lf 3408255)))) (node (node (node (lf 11074084997) (lf 100064886734902) (lf 7453367392674450538516) (lf 11074084997)) (node (lf 95668988559498) (lf 1026930672914726952) (lf 95668988559498) (lf 95668988559498)) (node (lf 6107619411) (lf 109959619231816) (lf 6107619411) (lf 6107619411)) (node (lf 3383707) (lf 16443490468) (lf 3383707) (lf 3383707))) (node (node (lf 1695879) (lf 1026930675263766600) (lf 999890387076431898) (lf 1695879)) (node (lf 3959873587) (lf 954857684774584364) (lf 3959873587) (lf 3959873587)) (node (lf 1843297) (lf 123153758814298) (lf 1843297) (lf 1843297)) (node (lf 3375413) (lf 134705074176068) (lf 3375413) (lf 3375413))) (node (node (lf 10134659209) (lf 85765799608348) (lf 118759605174360) (lf 10134659209)) (node (lf 96114251527134608856825886) (lf 1026920777310191670) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 61030211084331) (lf 1103463281961631756) (lf 61030211084331) (lf 61030211084331)) (node (lf 3490145) (lf 999890385868472328) (lf 3490145) (lf 3490145))) (node (node (lf 999903581552459926) (lf 85769021210652) (lf 999906881227489328) (lf 999903581552459926)) (node (lf 48933166948361) (lf 125351439925306) (lf 48933166948361) (lf 48933166948361)) (node (lf 9224480056518695862450) (lf 134700241305622) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 774704907143184412) (lf 90169348980748) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 1368199) (lf 1116992772475125814) (lf 855766396733489174) (lf 1368199)) (node (lf 103915460010125) (lf 136347495612456) (lf 103915460010125) (lf 103915460010125)) (node (lf 119311307415701) (lf 1026937269984608340) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293455) (lf 134705073930278) (lf 3293455) (lf 3293455))) (node (node (lf 9731940489) (lf 116556688949259) (lf 114360215797792) (lf 9731940489)) (node (lf 65424633159703) (lf 8486529189186280128556) (lf 65424633159703) (lf 65424633159703)) (node (lf 1859683) (lf 9150621011627589025888) (lf 1859683) (lf 1859683)) (node (lf 3162431) (lf 134705074274384) (lf 3162431) (lf 3162431))) (node (node (lf 1269787) (lf 774704906270769180) (lf 122060287541336) (lf 1269787)) (node (lf 106115691389105) (lf 8486529194683838267446) (lf 106115691389105) (lf 106115691389105)) (node (lf 7315693613) (lf 1130511268005314572) (lf 7315693613) (lf 7315693613)) (node (lf 3457387) (lf 7969849198544423469064) (lf 3457387) (lf 3457387))) (node (node (lf 11476967587) (lf 9150620974244193681436) (lf 972885284000301124) (lf 11476967587)) (node (lf 7181393995) (lf 8265096213702441074752) (lf 7181393995) (lf 7181393995)) (node (lf 16712130743) (lf 138001058578458) (lf 16712130743) (lf 16712130743)) (node (lf 1116978478823964700) (lf 747674508655378444) (lf 1116978478823964700) (lf 1116978478823964700))))) (node (node (node (node (lf 286731) (lf 9329000488) (lf 999917873928011788) (lf 286731)) (node (lf 56628540203047) (lf 1008906378532012072) (lf 1071961172301365310) (lf 56628540203047)) (node (lf 5436465227) (lf 9150593972437638709312) (lf 5436465227) (lf 5436465227)) (node (lf 2056413) (lf 16844898336) (lf 2056413) (lf 2056413))) (node (node (lf 24740957921293) (lf 9060565050) (lf 8781442895090918227990) (lf 24740957921293)) (node (lf 11879702695) (lf 7379517379178834346028) (lf 11879702695) (lf 11879702695)) (node (lf 66526963769429) (lf 9150621005030519259220) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244321) (lf 1130517867491098672) (lf 3244321) (lf 3244321))) (node (node (lf 10403111059) (lf 136348502523994) (lf 14898741280) (lf 10403111059)) (node (lf 136902151184567) (lf 100064014319670) (lf 136902151184567) (lf 136902151184567)) (node (lf 9003074083391570215076) (lf 1103466580228128776) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195211) (lf 7674512142180183867400) (lf 3195211) (lf 3195211))) (node (node (lf 1279039888305635340) (lf 85770363158556) (lf 972868784883286054) (lf 1279039888305635340)) (node (lf 6778593349) (lf 109956934729786) (lf 6778593349) (lf 6778593349)) (node (lf 1712305) (lf 1130496974890811412) (lf 1712305) (lf 1712305)) (node (lf 3539321) (lf 738671712144621580) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1335443) (lf 1008900883859898412) (lf 101166076821524) (lf 1335443)) (node (lf 58827026571307) (lf 954868679756480552) (lf 972888576092618822) (lf 58827026571307)) (node (lf 12396644407632502259728) (lf 9150539933640156676168) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3195139) (lf 12349374587) (lf 3195139) (lf 3195139))) (node (node (lf 647215) (lf 105560230330379) (lf 747682203089240090) (lf 647215)) (node (lf 11215908654132681342992) (lf 8265006130714777223212) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1558312547387064346) (lf 125351439925334) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3260715) (lf 138001460543550) (lf 3260715) (lf 3260715))) (node (node (lf 954848892909928580) (lf 126450951569419) (lf 972870989006962730) (lf 954848892909928580)) (node (lf 1564735) (lf 8486403093894271664182) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 134699301781512) (lf 1892581) (lf 1892581)) (node (lf 3490135) (lf 122054917750792) (lf 3490135) (lf 3490135))) (node (node (lf 2214846491) (lf 900805695837372444) (lf 1071950177185087530) (lf 2214846491)) (node (lf 98530627489893313900199942) (lf 136347495612474) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2007251) (lf 134700240994326) (lf 2007251) (lf 2007251)) (node (lf 3539327) (lf 738675010679554060) (lf 3539327) (lf 3539327)))) (node (node (node (lf 13221601413) (lf 954863185621057590) (lf 936830091722801172) (lf 13221601413)) (node (lf 59926672416781) (lf 109959619084328) (lf 59926672416781) (lf 59926672416781)) (node (lf 116562394103954) (lf 8486529204579442917448) (lf 116562394103954) (lf 116562394103954)) (node (lf 3260681) (lf 1130496976098770982) (lf 3260681) (lf 3260681))) (node (node (lf 7600842271574581133446) (lf 1117002667811340360) (lf 855785094605422618) (lf 7600842271574581133446)) (node (lf 100067571941522) (lf 9150539918246993887276) (lf 100067571941522) (lf 100067571941522)) (node (lf 193520556703776) (lf 125352782102618) (lf 193520556703776) (lf 193520556703776)) (node (lf 3506485) (lf 134704133701702) (lf 3506485) (lf 3506485))) (node (node (lf 14563860617) (lf 1026906483658653724) (lf 104464611065918) (lf 14563860617)) (node (lf 864796144030826654) (lf 100064014549046) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 61030076604459) (lf 1130488178260787212) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424613) (lf 7231916385199915925512) (lf 3424613) (lf 3424613))) (node (node (lf 10625612834976808796176) (lf 1026906483659063324) (lf 1071953475719970864) (lf 10625612834976808796176)) (node (lf 119311039013061) (lf 126452293746746) (lf 119311039013061) (lf 119311039013061)) (node (lf 2023543) (lf 1130517865746268182) (lf 2023543) (lf 2023543)) (node (lf 900805696709787676) (lf 76970511826956) (lf 900805696709787676) (lf 900805696709787676)))) (node (node (node (lf 9740205138888510980100) (lf 109960223064122) (lf 765702106673135638) (lf 9740205138888510980100)) (node (lf 8707655931444491223180) (lf 7114276904) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 9002984002601856041108) (lf 116556688965716) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3227925) (lf 134702523826218) (lf 3227925) (lf 3227925))) (node (node (lf 14026940553) (lf 125353386082390) (lf 882796790993436704) (lf 14026940553)) (node (lf 101717107957927) (lf 1035922479409578028) (lf 101717107957927) (lf 101717107957927)) (node (lf 6913024067) (lf 1117015861346893920) (lf 6913024067) (lf 6913024067)) (node (lf 3350935) (lf 138003609223256) (lf 3350935) (lf 3350935))) (node (node (lf 50031738707987) (lf 7822239228152575868956) (lf 828759099599880230) (lf 50031738707987)) (node (lf 106115624304816) (lf 9150620988537844842550) (lf 106115624304816) (lf 106115624304816)) (node (lf 15906676909) (lf 1130514566540247052) (lf 15906676909) (lf 15906676909)) (node (lf 3244399) (lf 7969876220142187741192) (lf 3244399) (lf 3244399))) (node (node (lf 12013854883) (lf 1116978477951549468) (lf 118759604551750) (lf 12013854883)) (node (lf 113263322349706) (lf 9150539929242110165056) (lf 113263322349706) (lf 113263322349706)) (node (lf 206716307161176) (lf 1130514567479771162) (lf 206716307161176) (lf 206716307161176)) (node (lf 94560953106439) (lf 7453250294686092181516) (lf 94560953106439) (lf 94560953106439))))) (node (node (node (node (lf 548899) (lf 819749693805658123) (lf 7010456383720266088468) (lf 548899)) (node (lf 88859811120685952419553286) (lf 1116992771199516712) (lf 8781623061066245931070) (lf 88859811120685952419553286)) (node (lf 7449731147) (lf 1026926276613275712) (lf 7449731147) (lf 7449731147)) (node (lf 2007229) (lf 134704670638112) (lf 2007229) (lf 2007229))) (node (node (lf 6346382602072256233604) (lf 136347495383051) (lf 999903580947726358) (lf 6346382602072256233604)) (node (lf 12819226795) (lf 8412535047308448284716) (lf 12819226795) (lf 12819226795)) (node (lf 123709622493385) (lf 1117009264277127252) (lf 123709622493385) (lf 123709622493385)) (node (lf 3162407) (lf 138001461477438) (lf 3162407) (lf 3162407))) (node (node (lf 14161240211) (lf 8456454155) (lf 765703207124287526) (lf 14161240211)) (node (lf 34638576115755) (lf 864791190053584950) (lf 34638576115755) (lf 34638576115755)) (node (lf 65428391780423) (lf 134701181370376) (lf 65428391780423) (lf 65428391780423)) (node (lf 3211601) (lf 7231799291609604079624) (lf 3211601) (lf 3211601))) (node (node (lf 103914386186389) (lf 864776896402423836) (lf 999913477626265638) (lf 103914386186389)) (node (lf 125908377182341) (lf 1035937872303685690) (lf 125908377182341) (lf 125908377182341)) (node (lf 974931) (lf 1130507970007253012) (lf 974931) (lf 974931)) (node (lf 3391869) (lf 828743704692031500) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1089541) (lf 94567328989228) (lf 828753600833699860) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 1026926274868150312) (lf 122059749982278) (lf 90068884478223274941366282)) (node (lf 15101206729) (lf 1026930672914841672) (lf 15101206729) (lf 15101206729)) (node (lf 3260675) (lf 134703329083460) (lf 3260675) (lf 3260675))) (node (node (lf 1302673) (lf 105562176995392) (lf 84667093221402) (lf 1302673)) (node (lf 12953460909) (lf 9150449846254446313516) (lf 12953460909) (lf 12953460909)) (node (lf 15101304989) (lf 1117019159478976598) (lf 15101304989) (lf 15101304989)) (node (lf 3391789) (lf 134705074126910) (lf 3391789) (lf 3391789))) (node (node (lf 10256632915856606773254) (lf 136347495776267) (lf 96768029671472) (lf 10256632915856606773254)) (node (lf 69823350956087) (lf 954863182332723254) (lf 69823350956087) (lf 69823350956087)) (node (lf 1892553) (lf 1103496267042521096) (lf 1892553) (lf 1892553)) (node (lf 3440987) (lf 909817293809729544) (lf 3440987) (lf 3440987))) (node (node (lf 4228112411) (lf 8486457122796149047324) (lf 909828291610361904) (lf 4228112411)) (node (lf 44535120453701) (lf 7114276922) (lf 44535120453701) (lf 44535120453701)) (node (lf 2023635) (lf 1103473178237517846) (lf 2023635) (lf 2023635)) (node (lf 116557292929035) (lf 7010456379322219577356) (lf 116557292929035) (lf 116557292929035)))) (node (node (node (lf 7231862348606289805445) (lf 100064886997046) (lf 999913476418306068) (lf 7231862348606289805445)) (node (lf 97318390292645) (lf 1026937269984591912) (lf 97318390292645) (lf 97318390292645)) (node (lf 1531272257522515988) (lf 1035937872572366920) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3195149) (lf 138001058676774) (lf 3195149) (lf 3195149))) (node (node (lf 3288473613) (lf 116554273030155) (lf 882790194058133530) (lf 3288473613)) (node (lf 2523156) (lf 1116987273641639980) (lf 2523156) (lf 2523156)) (node (lf 123710025212113) (lf 136347495776346) (lf 123710025212113) (lf 123710025212113)) (node (lf 3424567) (lf 16846143558) (lf 3424567) (lf 3424567))) (node (node (lf 14564139157) (lf 774704901707366428) (lf 972885282658123844) (lf 14564139157)) (node (lf 864796144030826654) (lf 100062672404534) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 109412288176133265261412394) (lf 137999716286476) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3359079) (lf 101164197134344) (lf 3359079) (lf 3359079))) (node (node (lf 10625756967207516225552) (lf 8412724189696705167388) (lf 104465953243198) (lf 10625756967207516225552)) (node (lf 119310502109321) (lf 7822320312737077985344) (lf 119310502109321) (lf 119310502109321)) (node (lf 8121147447) (lf 138003608682518) (lf 8121147447) (lf 8121147447)) (node (lf 85771235803164) (lf 765702106002046988) (lf 85771235803164) (lf 85771235803164)))) (node (node (node (lf 13490069641) (lf 116553870163979) (lf 936838892513525782) (lf 13490069641)) (node (lf 1433647) (lf 123152416636968) (lf 1433647) (lf 1433647)) (node (lf 48934106488855) (lf 1117009263874228308) (lf 48934106488855) (lf 48934106488855)) (node (lf 3277079) (lf 138000118366250) (lf 3277079) (lf 3277079))) (node (node (lf 1543675923) (lf 9329000534) (lf 96761721258016) (lf 1543675923)) (node (lf 101717107859607) (lf 94566456573996) (lf 101717107859607) (lf 101717107859607)) (node (lf 15369789603) (lf 125352782151780) (lf 15369789603) (lf 15369789603)) (node (lf 3506497) (lf 5460866824533992112136) (lf 3506497) (lf 3506497))) (node (node (lf 85232590957989897410068490) (lf 8486322014807327686684) (lf 909828290939273254) (lf 85232590957989897410068490)) (node (lf 4765294659) (lf 1116992771602710582) (lf 4765294659) (lf 4765294659)) (node (lf 69826438324303) (lf 134705073717260) (lf 69826438324303) (lf 69826438324303)) (node (lf 3482023) (lf 936823494653034504) (lf 3482023) (lf 3482023))) (node (node (lf 125905692565667) (lf 94563771711528) (lf 122059348181066) (lf 125905692565667)) (node (lf 5436432453) (lf 1026926274868330560) (lf 5436432453) (lf 5436432453)) (node (lf 16712130777) (lf 1130534358689366042) (lf 16712130777) (lf 16712130777)) (node (lf 9060171816) (lf 909828289194442764) (lf 9060171816) (lf 9060171816))))) (node (node (node (node (lf 1204357) (lf 864785690750451723) (lf 7969687075554907602964) (lf 1204357)) (node (lf 1035923583015338118) (lf 116553870164008) (lf 122058944593988) (lf 1035923583015338118)) (node (lf 16040730831) (lf 1116998268758081600) (lf 16040730831) (lf 16040730831)) (node (lf 1126034063100707004) (lf 138004682096672) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 774704907278172292) (lf 900825487650652224) (lf 999906879482658838) (lf 774704907278172292)) (node (lf 16040583343) (lf 864785690750566444) (lf 16040583343) (lf 16040583343)) (node (lf 14564368585) (lf 7114276950) (lf 14564368585) (lf 14564368585)) (node (lf 3309863) (lf 138002266783818) (lf 3309863) (lf 3309863))) (node (node (lf 5704491029) (lf 1117015861950873696) (lf 909818395200405542) (lf 5704491029)) (node (lf 11585104751532957909034) (lf 864791191127326774) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 13208400242012121219110) (lf 1103475376321282056) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3391829) (lf 693629111553441800) (lf 3391829) (lf 3391829))) (node (node (lf 121506572181645) (lf 9150449837458353291292) (lf 855785095679164458) (lf 121506572181645)) (node (lf 8412670170696942895236) (lf 116554004594746) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1007667) (lf 1130514567077117972) (lf 1007667) (lf 1007667)) (node (lf 3506557) (lf 7453151215494289850380) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1409392645) (lf 94566456066059) (lf 882806691967041556) (lf 1409392645)) (node (lf 783720904639398026) (lf 954873077803057192) (lf 130856782774342) (lf 783720904639398026)) (node (lf 1008921229322158224) (lf 109959619199048) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3416479) (lf 138002266619978) (lf 3416479) (lf 3416479))) (node (node (lf 1433739) (lf 109960223211592) (lf 792723704705843226) (lf 1433739)) (node (lf 1466419) (lf 8265042159511796252716) (lf 1466419) (lf 1466419)) (node (lf 15034212510) (lf 136347898544214) (lf 15034212510) (lf 15034212510)) (node (lf 3211569) (lf 138001863196740) (lf 3211569) (lf 3211569))) (node (node (lf 10671546515) (lf 136348502573176) (lf 104465954013246) (lf 10671546515)) (node (lf 34638576148511) (lf 954863183674900534) (lf 34638576148511) (lf 34638576148511)) (node (lf 16711983305) (lf 134705073684488) (lf 16711983305) (lf 16711983305)) (node (lf 3318163) (lf 828753600028393480) (lf 3318163) (lf 3318163))) (node (node (lf 14966579355) (lf 85767947468828) (lf 855780690921766960) (lf 14966579355)) (node (lf 44535120453641) (lf 1035951066443415610) (lf 44535120453641) (lf 44535120453641)) (node (lf 2056371) (lf 134702523662358) (lf 2056371) (lf 2056371)) (node (lf 136348502523915) (lf 7674539165976971395084) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 319495) (lf 100062672109575) (lf 828747003898052630) (lf 319495)) (node (lf 103915728511141) (lf 116556688949288) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510330785989) (lf 109959619362888) (lf 121510330785989) (lf 121510330785989)) (node (lf 3162383) (lf 1130514568285077542) (lf 3162383) (lf 3162383))) (node (node (lf 5435957257) (lf 1035944471588290644) (lf 1071941381092065306) (lf 5435957257)) (node (lf 30239992635415) (lf 1116987273641672748) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709958095064) (lf 1026943867457142880) (lf 123709958095064) (lf 123709958095064)) (node (lf 3440955) (lf 138003609108554) (lf 3440955) (lf 3440955))) (node (node (lf 118759605059732) (lf 774704903586414620) (lf 14899511366) (lf 118759605059732)) (node (lf 175926223028272) (lf 8486511180285328752694) (lf 175926223028272) (lf 175926223028272)) (node (lf 7315742821) (lf 134702523580428) (lf 7315742821) (lf 7315742821)) (node (lf 3539303) (lf 1071957875511640072) (lf 3539303) (lf 3539303))) (node (node (lf 6644097059) (lf 1026906484061798428) (lf 1071961177267748926) (lf 6644097059)) (node (lf 14564270217) (lf 900825485704495168) (lf 14564270217) (lf 14564270217)) (node (lf 7986798679) (lf 137999716401178) (lf 7986798679) (lf 7986798679)) (node (lf 1035913685262712860) (lf 909817294078165004) (lf 1035913685262712860) (lf 1035913685262712860)))) (node (node (node (lf 221195) (lf 9060433978) (lf 747680006213517334) (lf 221195)) (node (lf 7449485359) (lf 125351439925288) (lf 7449485359) (lf 7449485359)) (node (lf 1777753) (lf 1008922871877861460) (lf 1777753) (lf 1777753)) (node (lf 3195163) (lf 1130522265135022122) (lf 3195163) (lf 3195163))) (node (node (lf 1812127763) (lf 123151745499147) (lf 114361557975072) (lf 1812127763)) (node (lf 135802505322647) (lf 954863182198292534) (lf 135802505322647) (lf 135802505322647)) (node (lf 195719848542276) (lf 136347898544234) (lf 195719848542276) (lf 195719848542276)) (node (lf 3211591) (lf 630578719320277000) (lf 3211591) (lf 3211591))) (node (node (lf 86871888846986) (lf 864776894657544220) (lf 1071957877524906022) (lf 86871888846986)) (node (lf 13624713411) (lf 105559156588602) (lf 13624713411) (lf 13624713411)) (node (lf 13503584176538181550126) (lf 1130485979774369812) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3506547) (lf 999913475612999688) (lf 3506547) (lf 3506547))) (node (node (lf 1026915284114751620) (lf 94565113888808) (lf 122060287705176) (lf 1026915284114751620)) (node (lf 5033730061) (lf 1008911876090445888) (lf 5033730061) (lf 5033730061)) (node (lf 2056315) (lf 138000118136864) (lf 2056315) (lf 2056315)) (node (lf 116557292929064) (lf 882782497476739084) (lf 116557292929064) (lf 116557292929064)))))) (node (node (node (node (node (lf 286725) (lf 126452897726504) (lf 972854491232124940) (lf 286725)) (node (lf 30239724216359) (lf 900819985864507432) (lf 936853181466984510) (lf 30239724216359)) (node (lf 1495254454881517580) (lf 105561572720704) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 1007725) (lf 134703328296992) (lf 1007725) (lf 1007725))) (node (node (lf 1400971) (lf 126452897726522) (lf 7453250300183650320406) (lf 1400971)) (node (lf 7449468967) (lf 136347495776296) (lf 7449468967) (lf 7449468967)) (node (lf 66526963769431) (lf 9150611997831264501844) (lf 66526963769431) (lf 66526963769431)) (node (lf 3522845) (lf 1130507971886301232) (lf 3522845) (lf 3522845))) (node (node (lf 10403094675) (lf 9060565082) (lf 972885277557686304) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 1035927976698921014) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15906676933) (lf 1130484879457419272) (lf 15906676933) (lf 15906676933)) (node (lf 3408201) (lf 828743704423596040) (lf 3408201) (lf 3408201))) (node (node (lf 18143888236557) (lf 1035913683047759900) (lf 999906880556400678) (lf 18143888236557)) (node (lf 1017928978064244931) (lf 1116998268757737530) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 16040730801) (lf 137999716352020) (lf 16040730801) (lf 16040730801)) (node (lf 3449251) (lf 5534689831825006821388) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597575) (lf 94564040146955) (lf 936830091722489876) (lf 1597575)) (node (lf 162730472685576) (lf 136347495383080) (lf 999917877686108228) (lf 162730472685576)) (node (lf 1712209) (lf 8265096218100487585864) (lf 1712209) (lf 1712209)) (node (lf 1720444884832075838) (lf 134701986906160) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 385035) (lf 1026926277217255488) (lf 999917874599100438) (lf 385035)) (node (lf 35737416572945) (lf 1116987273641410604) (lf 35737416572945) (lf 35737416572945)) (node (lf 1117015867454554312) (lf 1117015860944044118) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3162411) (lf 16846143672) (lf 3162411) (lf 3162411))) (node (node (lf 10537312389) (lf 1117018059967332363) (lf 855777398695116842) (lf 10537312389)) (node (lf 12953559197) (lf 900819987072614454) (lf 12953559197) (lf 12953559197)) (node (lf 16040911015) (lf 1130507969201946632) (lf 16040911015) (lf 16040911015)) (node (lf 3359063) (lf 74771488571400) (lf 3359063) (lf 3359063))) (node (node (lf 8117414155484147122316) (lf 8486403079600620503068) (lf 7453340383171314171946) (lf 8117414155484147122316)) (node (lf 56630687899719) (lf 6040502330) (lf 56630687899719) (lf 56630687899719)) (node (lf 2023669) (lf 138003608666132) (lf 2023669) (lf 2023669)) (node (lf 3441023) (lf 5682272791614206427148) (lf 3441023) (lf 3441023)))) (node (node (node (lf 13221568645) (lf 864791193073483830) (lf 7674728321559367811092) (lf 13221568645)) (node (lf 1417261) (lf 1035937872303685672) (lf 1417261) (lf 1417261)) (node (lf 5839151123) (lf 1008916274808094792) (lf 5839151123) (lf 5839151123)) (node (lf 3178761) (lf 16846143652) (lf 3178761) (lf 3178761))) (node (node (lf 1433759) (lf 1035937874518523976) (lf 828755800259641370) (lf 1433759)) (node (lf 3691405347) (lf 954857685043019820) (lf 3691405347) (lf 3691405347)) (node (lf 53332287299617) (lf 1035953265466703962) (lf 53332287299617) (lf 53332287299617)) (node (lf 3391797) (lf 138003609059396) (lf 3391797) (lf 3391797))) (node (node (lf 12416376981) (lf 900805692213231644) (lf 14899675300) (lf 12416376981)) (node (lf 96114251522628260181950494) (lf 1035927976699150390) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 59930564976683) (lf 1130484879725854732) (lf 59930564976683) (lf 59930564976683)) (node (lf 3514795) (lf 828755799051681800) (lf 3514795) (lf 3514795))) (node (node (lf 53330676293663) (lf 1116978477548617756) (lf 936845484885590064) (lf 53330676293663)) (node (lf 48933703852041) (lf 125352782102586) (lf 48933703852041) (lf 48933703852041)) (node (lf 2040053) (lf 137998776188950) (lf 2040053) (lf 2040053)) (node (lf 819740903416971292) (lf 101164465258508) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 1122313) (lf 100064618856502) (lf 82468069965846) (lf 1122313)) (node (lf 130303739076749) (lf 8456421416) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510330671253) (lf 1035944469373567060) (lf 121510330671253) (lf 121510330671253)) (node (lf 3326223) (lf 138003608813606) (lf 3326223) (lf 3326223))) (node (node (lf 11879456909) (lf 6040502283) (lf 118758262374432) (lf 11879456909)) (node (lf 11437512784544503578662) (lf 1026915280154820652) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6913040483) (lf 1035951068054077536) (lf 6913040483) (lf 6913040483)) (node (lf 3244351) (lf 138003609157712) (lf 3244351) (lf 3244351))) (node (node (lf 50029725442067) (lf 819740897981153308) (lf 1071975469576732760) (lf 50029725442067)) (node (lf 106115557171377) (lf 1026920777712959542) (lf 106115557171377) (lf 106115557171377)) (node (lf 892973) (lf 134699570216972) (lf 892973) (lf 892973)) (node (lf 3506539) (lf 999903580008202248) (lf 3506539) (lf 3506539))) (node (node (lf 12013838499) (lf 1035913684658733084) (lf 122058945527876) (lf 12013838499)) (node (lf 58829979639883) (lf 8412670166292385923136) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577781943) (lf 1130507970409906202) (lf 16577781943) (lf 16577781943)) (node (lf 85770967695388) (lf 7674593209172499939340) (lf 85770967695388) (lf 85770967695388))))) (node (node (node (node (lf 548875) (lf 136348502523944) (lf 5682272796012252938260) (lf 548875)) (node (lf 88858040197222780681601030) (lf 1026920777309929512) (lf 7969930293024530235454) (lf 88858040197222780681601030)) (node (lf 5436465223) (lf 1008911878103760960) (lf 5436465223) (lf 5436465223)) (node (lf 2056381) (lf 138002265882656) (lf 2056381) (lf 2056381))) (node (node (lf 3020136461) (lf 7114014731) (lf 101165136658454) (lf 3020136461)) (node (lf 12819243183) (lf 7822239236948668891180) (lf 12819243183) (lf 12819243183)) (node (lf 66526426865737) (lf 1035944470984310868) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277089) (lf 134705074012208) (lf 3277089) (lf 3277089))) (node (node (lf 12013723795) (lf 136347495645195) (lf 130849266253856) (lf 12013723795)) (node (lf 16711622839) (lf 7379562420672666271798) (lf 16711622839) (lf 16711622839)) (node (lf 1892455) (lf 1130488177992351752) (lf 1892455) (lf 1892455)) (node (lf 3457357) (lf 999880490263674888) (lf 3457357) (lf 3457357))) (node (node (lf 1279038238836817932) (lf 7379562406379015110684) (lf 122056931328038) (lf 1279038238836817932)) (node (lf 55531042054213) (lf 109957203165242) (lf 55531042054213) (lf 55531042054213)) (node (lf 130857723101360) (lf 1130500273425743892) (lf 130857723101360) (lf 130857723101360)) (node (lf 3187075) (lf 6124985642184786214924) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597587) (lf 1026915279751708683) (lf 90169886162964) (lf 1597587)) (node (lf 58827831877675) (lf 105558888153128) (lf 122059347279942) (lf 58827831877675)) (node (lf 123709085573321) (lf 954873080621727816) (lf 123709085573321) (lf 123709085573321)) (node (lf 3219847) (lf 16845832356) (lf 3219847) (lf 3219847))) (node (node (lf 81605370723245044590002182) (lf 105562445267008) (lf 101165404782618) (lf 81605370723245044590002182)) (node (lf 11215908654132681310224) (lf 8412580083304722071596) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1558312547386998810) (lf 1117018059967332438) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3309867) (lf 1130514569895690302) (lf 3309867) (lf 3309867))) (node (node (lf 1237015) (lf 126453166194790) (lf 101166882258992) (lf 1237015)) (node (lf 35738356244535) (lf 900819988146356278) (lf 35738356244535) (lf 35738356244535)) (node (lf 16711999717) (lf 137997836664840) (lf 16711999717) (lf 16711999717)) (node (lf 3277145) (lf 765702105733611528) (lf 3277145) (lf 3277145))) (node (node (lf 2214846487) (lf 954848888681562140) (lf 855785096081817648) (lf 2214846487)) (node (lf 98531217785703672605851654) (lf 8456421434) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2007219) (lf 137998775877654) (lf 2007219) (lf 2007219)) (node (lf 9060024331) (lf 6125012663782550487052) (lf 9060024331) (lf 9060024331)))) (node (node (node (lf 11074183301) (lf 954863185889493046) (lf 122055723368468) (lf 11074183301)) (node (lf 1351139265060642858) (lf 116554004594728) (lf 1351139265060642858) (lf 1351139265060642858)) (node (lf 1744981) (lf 1026930673317609544) (lf 1744981) (lf 1744981)) (node (lf 3293449) (lf 1130500274633703462) (lf 3293449) (lf 3293449))) (node (node (lf 1187857) (lf 109960223506504) (lf 909828290133966874) (lf 1187857)) (node (lf 2523186) (lf 954857687458938924) (lf 2523186) (lf 2523186)) (node (lf 1585320401054597152) (lf 126450951569498) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3522869) (lf 138002668585030) (lf 3522869) (lf 3522869))) (node (node (lf 14564139159) (lf 85769020833820) (lf 972881984123240510) (lf 14564139159)) (node (lf 105565935550638) (lf 1008906378532306998) (lf 105565935550638) (lf 105565935550638)) (node (lf 58830516477995) (lf 134699569905676) (lf 58830516477995) (lf 58830516477995)) (node (lf 3457381) (lf 7674638242969750470664) (lf 3457381) (lf 3457381))) (node (node (lf 10625756950164884652048) (lf 1035913683048022044) (lf 999917876343930928) (lf 10625756950164884652048)) (node (lf 14027399365) (lf 136347495776314) (lf 14027399365) (lf 14027399365)) (node (lf 8523817079) (lf 1103500666028621846) (lf 8523817079) (lf 8523817079)) (node (lf 954848891969896476) (lf 936825693675978764) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 79791760605864921497911300) (lf 109955995090955) (lf 792723704437407766) (lf 79791760605864921497911300)) (node (lf 8707709976289488486540) (lf 136347495645224) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 9003002017000365523092) (lf 1026937269984641108) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3162391) (lf 138001058709546) (lf 3162391) (lf 3162391))) (node (node (lf 14027202705) (lf 126452897726550) (lf 91264163037216) (lf 14027202705)) (node (lf 105015777091751) (lf 9150620983040286703660) (lf 105015777091751) (lf 105015777091751)) (node (lf 6913024035) (lf 1035953265735155812) (lf 6913024035) (lf 6913024035)) (node (lf 3375425) (lf 1103512765085892696) (lf 3375425) (lf 3375425))) (node (node (lf 85231410240267290920763402) (lf 819740899860201500) (lf 855785095410728998) (lf 85231410240267290920763402)) (node (lf 106115624272048) (lf 1035927978309894198) (lf 106115624272048) (lf 106115624272048)) (node (lf 1957999) (lf 1103496267310956556) (lf 1957999) (lf 1957999)) (node (lf 3285391) (lf 999906878543134728) (lf 3285391) (lf 3285391))) (node (node (lf 15235080355) (lf 94561892663336) (lf 14899675206) (lf 15235080355)) (node (lf 13826089098) (lf 954868682575216704) (lf 13826089098) (lf 13826089098)) (node (lf 25233924214) (lf 1130517866014703642) (lf 25233924214) (lf 25233924214)) (node (lf 94567060045864) (lf 999892585160196108) (lf 94567060045864) (lf 94567060045864))))) (node (node (node (node (lf 77978150488493595035746308) (lf 819749699509993516) (lf 7231817312605183361044) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 100064014286888) (lf 909834881834991684) (lf 88859811120685952352403462)) (node (lf 7449731143) (lf 1035933474525855808) (lf 7449731143) (lf 7449731143)) (node (lf 1941725) (lf 138003205521440) (lf 1941725) (lf 1941725))) (node (node (lf 702640716170477700) (lf 136348770959418) (lf 882787995034877974) (lf 702640716170477700)) (node (lf 16040452267) (lf 8486322023603420708908) (lf 16040452267) (lf 16040452267)) (node (lf 136904298930389) (lf 123151745499222) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211559) (lf 134703329247300) (lf 3211559) (lf 3211559))) (node (node (lf 7748434236364146507923) (lf 9329164378) (lf 101166211170342) (lf 7748434236364146507923)) (node (lf 34638576115739) (lf 8265006136212335362102) (lf 34638576115739) (lf 34638576115739)) (node (lf 61029808136231) (lf 137999716253704) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244369) (lf 675614715594063880) (lf 3244369) (lf 3244369))) (node (node (lf 103914386186381) (lf 8412580074508629049372) (lf 999917875672842278) (lf 103914386186381)) (node (lf 1026937276696404162) (lf 109958276907066) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 974899) (lf 1103489670777962516) (lf 974899) (lf 974899)) (node (lf 3416479) (lf 7010429357724455305228) (lf 3416479) (lf 3416479)))) (node (node (node (lf 872488965) (lf 1116987274648551468) (lf 747678906701889556) (lf 872488965)) (node (lf 90068884532267570048622602) (lf 105560230330408) (lf 1071971067906097222) (lf 90068884532267570048622602)) (node (lf 123709085524113) (lf 1035937872303800392) (lf 123709085524113) (lf 123709085524113)) (node (lf 3285391) (lf 16443015238) (lf 3285391) (lf 3285391))) (node (node (lf 1433745) (lf 105561572507659) (lf 936833390257373210) (lf 1433745)) (node (lf 11879686289) (lf 864785694911365164) (lf 11879686289) (lf 11879686289)) (node (lf 14832803997) (lf 126452293746774) (lf 14832803997) (lf 14832803997)) (node (lf 3457325) (lf 138003609010238) (lf 3457325) (lf 3457325))) (node (node (lf 10256777031044682629126) (lf 136348770959466) (lf 909823892758544432) (lf 10256777031044682629126)) (node (lf 69823350956079) (lf 954863182601158710) (lf 69823350956079) (lf 69823350956079)) (node (lf 16711999689) (lf 1130517864806744072) (lf 16711999689) (lf 16711999689)) (node (lf 3473755) (lf 936838891574001672) (lf 3473755) (lf 3473755))) (node (node (lf 4228112407) (lf 954848890023739420) (lf 972878686393663536) (lf 4228112407)) (node (lf 48933166964805) (lf 136347495645242) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023603) (lf 1130494776001740822) (lf 2023603) (lf 2023603)) (node (lf 9060401163) (lf 7231817308207136849932) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 1105927) (lf 1008906381149601846) (lf 999917874464882708) (lf 1105927)) (node (lf 97318390292621) (lf 1035944469373550632) (lf 97318390292621) (lf 97318390292621)) (node (lf 1531270608053633044) (lf 9150620998433449492552) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3244301) (lf 1130507971215212582) (lf 3244301) (lf 3244301))) (node (node (lf 5435957261) (lf 1008922873824018516) (lf 909811792090808346) (lf 5435957261)) (node (lf 1499191) (lf 94566456410156) (lf 1499191) (lf 1499191)) (node (lf 123710025179345) (lf 8456585306) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522871) (lf 138004682096710) (lf 3522871) (lf 3522871))) (node (node (lf 14564139145) (lf 7084324429206577840156) (lf 111061680865350) (lf 14564139145)) (node (lf 105015575691422) (lf 1116992771199811638) (lf 105015575691422) (lf 105015575691422)) (node (lf 109412288167125515646877738) (lf 1130494775330652172) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3408231) (lf 936849886690279432) (lf 3408231) (lf 3408231))) (node (node (lf 1335331) (lf 8486511165991677591580) (lf 909831590682116158) (lf 1335331)) (node (lf 13490495625) (lf 900825484362317888) (lf 13490495625) (lf 13490495625)) (node (lf 8523800679) (lf 1130534358420930582) (lf 8523800679) (lf 8523800679)) (node (lf 85767946993675) (lf 101166076755980) (lf 85767946993675) (lf 85767946993675)))) (node (node (node (lf 900799099506311300) (lf 9060401210) (lf 972867689532555286) (lf 900799099506311300)) (node (lf 3288719403) (lf 1117015860944044072) (lf 3288719403) (lf 3288719403)) (node (lf 47834326425623) (lf 116556688998484) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293463) (lf 1130514568553513002) (lf 3293463) (lf 3293463))) (node (node (lf 1812111379) (lf 136348502523990) (lf 107764488110112) (lf 1812111379)) (node (lf 135802102669479) (lf 1116987274044571692) (lf 135802102669479) (lf 135802102669479)) (node (lf 1876069) (lf 1117019159479009382) (lf 1876069) (lf 1876069)) (node (lf 3522881) (lf 5682227753418909384712) (lf 3522881) (lf 3522881))) (node (node (lf 87421711769747) (lf 819740901202378780) (lf 936849888703545382) (lf 87421711769747)) (node (lf 5033730115) (lf 900825483422728250) (lf 5033730115) (lf 5033730115)) (node (lf 69826438291535) (lf 138003608600588) (lf 69826438291535) (lf 69826438291535)) (node (lf 3359091) (lf 972852292208869384) (lf 3359091) (lf 3359091))) (node (node (lf 125905692565637) (lf 94564040146984) (lf 972891881070067792) (lf 125905692565637)) (node (lf 7315529803) (lf 105560230510656) (lf 7315529803) (lf 7315529803)) (node (lf 16712130745) (lf 16443015200) (lf 16712130745) (lf 16712130745)) (node (lf 3892641803) (lf 936849886958714892) (lf 3892641803) (lf 3892641803))))) (node (node (node (node (lf 1335429) (lf 900814492802809900) (lf 101165002129428) (lf 1335429)) (node (lf 1035927981061849222) (lf 5771837480) (lf 1071964470836248644) (lf 1035927981061849222)) (node (lf 14966972619) (lf 105561572851776) (lf 14966972619) (lf 14966972619)) (node (lf 69826975227967) (lf 134701315817510) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 139271) (lf 954868679756480519) (lf 936831191234428950) (lf 139271)) (node (lf 8781505959783715651750) (lf 94563771826220) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16711885013) (lf 136347495645270) (lf 16711885013) (lf 16711885013)) (node (lf 3326247) (lf 134704134553680) (lf 3326247) (lf 3326247))) (node (node (lf 5704425477) (lf 123153758814219) (lf 936839992964677670) (lf 5704425477)) (node (lf 11585104751532957909018) (lf 9150449851752004452406) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 13208400238163494748198) (lf 1130496974085505032) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3424597) (lf 7231817306008113594376) (lf 3424597) (lf 3424597))) (node (node (lf 846763051944411276) (lf 864776898818342940) (lf 882806693443436586) (lf 846763051944411276)) (node (lf 1026937276495052932) (lf 1035944469373550650) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 811091) (lf 1103496267847827476) (lf 811091) (lf 811091)) (node (lf 3539325) (lf 7674512144379207122956) (lf 3539325) (lf 3539325)))) (node (node (node (lf 4630683653) (lf 94567329153068) (lf 101165002440724) (lf 4630683653)) (node (lf 783720904639398026) (lf 109956934729768) (lf 999913480042184778) (lf 783720904639398026)) (node (lf 1728595) (lf 1035937872303833160) (lf 1728595) (lf 1728595)) (node (lf 3449251) (lf 134704134389840) (lf 3449251) (lf 3449251))) (node (node (lf 1695883) (lf 109957203165195) (lf 972867689800990746) (lf 1695883)) (node (lf 450611) (lf 900814490588217388) (lf 450611) (lf 450611)) (node (lf 123160269275294) (lf 1026943867054456922) (lf 123160269275294) (lf 123160269275294)) (node (lf 3244337) (lf 1130514570298343492) (lf 3244337) (lf 3244337))) (node (node (lf 12282159251) (lf 136348771008632) (lf 107764488896580) (lf 12282159251)) (node (lf 69823216705591) (lf 9150539923744552026166) (lf 69823216705591) (lf 69823216705591)) (node (lf 2040009) (lf 138003608567816) (lf 2040009) (lf 2040009)) (node (lf 3375457) (lf 7231871349203642138632) (lf 3375457) (lf 3375457))) (node (node (lf 12819095703) (lf 1008892084881113116) (lf 882802288686039088) (lf 12819095703)) (node (lf 48933166964745) (lf 123152416636986) (lf 48933166964745) (lf 48933166964745)) (node (lf 1859795) (lf 138001058545686) (lf 1859795) (lf 1859795)) (node (lf 9060728843) (lf 7969687071156861091852) (lf 9060728843) (lf 9060728843)))) (node (node (node (lf 581639) (lf 100064618692662) (lf 7010456384819777716246) (lf 581639)) (node (lf 97318390243469) (lf 123151745466408) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510330785941) (lf 1117002667207360584) (lf 121510330785941) (lf 121510330785941)) (node (lf 3211535) (lf 1130517866820010022) (lf 3211535) (lf 3211535))) (node (node (lf 3288604689) (lf 116555346771979) (lf 999917874867535898) (lf 3288604689)) (node (lf 34638307581975) (lf 94566456442924) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709958095056) (lf 9150612004428334268512) (lf 123709958095056) (lf 123709958095056)) (node (lf 3473723) (lf 1130534361910591562) (lf 3473723) (lf 3473723))) (node (node (lf 972878684649324680) (lf 8412490002516081475612) (lf 972888581193007178) (lf 972878684649324680)) (node (lf 175926223028256) (lf 1008906379203444790) (lf 175926223028256) (lf 175926223028256)) (node (lf 893035) (lf 138001058463756) (lf 893035) (lf 893035)) (node (lf 3359083) (lf 7231979435594699227144) (lf 3359083) (lf 3359083))) (node (node (lf 3422904355) (lf 9150611967044938924060) (lf 107764488126532) (lf 3422904355)) (node (lf 972891882211803272) (lf 9150485886046581620800) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 7986798647) (lf 1130494776270176282) (lf 7986798647) (lf 7986798647)) (node (lf 85769020735499) (lf 972867688861466636) (lf 85769020735499) (lf 85769020735499)))) (node (node (node (lf 352267) (lf 6040272907) (lf 7674593214670058078230) (lf 352267)) (node (lf 3154468903) (lf 1117018059967332392) (lf 3154468903) (lf 3154468903)) (node (lf 53332287348821) (lf 9150593983432754987092) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244315) (lf 138003608846378) (lf 3244315) (lf 3244315))) (node (node (lf 5570224147) (lf 125351037190155) (lf 14899675168) (lf 5570224147)) (node (lf 7010591510958326464662) (lf 100061329965110) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1603340847750594628) (lf 16442679328) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3227975) (lf 7674476113383164837896) (lf 3227975) (lf 3227975))) (node (node (lf 85772310036618) (lf 900805692213379100) (lf 999903582021468198) (lf 85772310036618)) (node (lf 14161584323) (lf 1008911876090232890) (lf 14161584323) (lf 14161584323)) (node (lf 131407076245678) (lf 1130488178797658132) (lf 131407076245678) (lf 131407076245678)) (node (lf 3252619) (lf 8781587002582412951560) (lf 3252619) (lf 3252619))) (node (node (lf 125355399856260) (lf 1116987273641295912) (lf 130856783380590) (lf 125355399856260)) (node (lf 7315480589) (lf 1026926274868363328) (lf 7315480589) (lf 7315480589)) (node (lf 1040507) (lf 138000520839200) (lf 1040507) (lf 1040507)) (node (lf 9060401192) (lf 7674728317161321299980) (lf 9060401192) (lf 9060401192)))))))
set_option maxRecDepth 524288 in
private def p39155 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d2984c27900ba02bc989866106b218cc1a7869905ae083a1a8d30906a14d7e1ac82d7069d4d760418096a6b74cb434a4531836604d21a8c351019614c29acc2a9252a083a993c78f0d290d46993835104be4d5e307835706a64d561858370a6a71e4433e532786a24d44147932726120d4a993c351264e4d46307860b04de09cc043829526994d3e139934d83ca09129a5c41f09851bee3c786faa69319f4754c7910cbd0d461a88ea8a68f18ac9a2c689039d4c163079304a6870d4c066835908164d060e6933f815e4c3c3445339810a05f2986d30d030e020c6bc53338c1e0d3c1ab828f06e119162de85b100c60194182864486a34ccc1a88e9306ca0d4c98dc0b505750d4698e8e8306a2392c1248d790096020c13b93331c3a4c6c99e8d432672060c04a80b5260e05f416b82f105de37d46eb8e6901fa4cde0ec9336a6734c2413b835706a60bbc1ac93391cd14cf602580830c1e183407281f9012a00b40a881a3267706ec97d533386a24c74741860f0c1a02dc05e80c704ea0a641478e691d2609247258d79009602540c19333069e0d6470e93391a8607e40a8802d25f6068a99cc22301be4c6c0e6868f0c6e1b041575333816e02f498e8e8306a20a3c7498e4b049235e40258095053239a40ec8275018e0b5c1788dd7009607e401692fb1bea06cc07e9333266e05446a1533780ba088c09a820f266b19d43b7869aa667183c30681a2a66304d4035932f8cde4cb63c78646a6571a2c335c7910cd50d461a881fb1c954ca63d18776a64f0d94754531d810e4c72992c0e11dd14a060449280a64718e434e53218f4a1e5c3b0531f8d3a02bc31c8664a63b0a5412041fb83f6007c100531b835606b40d78df51bae4c660429314a62f0764107453189863bca1a8c5310c8a0d4298ac10d03014c4e1549311815e1aec987c78f0cb94c360c18185030e36a46bc930b80920252322c0c101860d5a1a8c3510a624c1c2fe832d26160a641478e691d2619144ff925d140119161118d430c8a14ec03b530b8a620d5c984c1c31de54c1e05a80b706ad4c0e0328299106f078c10d43518a620d4231fc061260d14c631f85310bf23aa2320c0650532078c10e463f8a76190457b8af30a6217f41968ac1106e350c4ff852d15de13ac2eb93030eb218fc3d38622a607146c981851c906f20dc32293078c1e4c1a320c53108fa17f419692fd0c82174c56b530780ee055c05a9305816e03ac41dc37106a5191630585b90b520114023850c8c830cb42fe853108fa4bf429d8ac315ea20ec30585ed0f021e2432286410eaa1c242968a0115e213ac28d851d2606350c9828427076a163c76480eb008e01da982cd430c1616e42d48ee9079603b41c48077008a1432981c3bd04463ba42c68e92a5fb173c97086228a6314c429c92fd15e54c06010803103f14bf6298853b1de22b0457b852d15de175c27592fd0f4e18fc3ac851b077e0eec1db8d431dd23b2497fc04724e94bf657b85fd065a188a97cc7a10c8a1e4e3c986088a634be429852fb810a0602298c32d1bae3bc42fe925d15ea4bec561853115e213ac2e885ef0f0219143aa851b08ea2b5a97dcef109122b5a92ec5cf24b94be61788ea886a30d3c1888ea8869f0d44063834ea5ef0a742bf86d781920d4a321c6430dad4bd618f86d90c8a1e042f752b9a5721b620f6c1ed03de1712979c49f25e3171c18885faa5c34b843d052ef8232056a976c5cf257d4bae3c192e98f2e1b1a973c7830be14b963a192e38c7e1e142f652e18c8a1e042f852df8bba0e9c23c52dd884e163a96dc5e525b3171c18785faa5af070c1a980cb09814b562f285c7061a17ea969c1e900654b4632286eea59f132c2208743259b1c7c22a52cb8bb61892964c6ef258f1e8c36852c589921c743cb8740a58707241af52c18252068a95fc5ff0c494af6364835f0c7e1bca95dc7a125731e8c36252b785a24a0e30492830d914ad621584c8a5670afc10582e68ef71dec2d2471f8f0e1c7a398c7310f461a0a958c7390e8e1b82957c7a30e614ab623c871b0e4f1e8c39352ab8f0e1b22954c2b9056603322c0c5810c394a9e193861c847b0a5411e52a58bda4a8e26492a18f0a1e1c3a1529f8bb60cd4173529d89024a6e2208452a53300740178398a52f0aac94ac6950f1e1aea949c0b5017212ea948c1c109751b963c786e4a51f0c9430e400180120014000840f077611d41d68137251b1c04945c76f0ce94a2605f80c500654a1e28092858c121d34941c7870f3107a60f381e90b894a0620f83f2a4ff108c066527d80c249ee1ed8076a4f301840758076a4ef01841eb8076897b135430e43ed81120df41f644b9897a032425c527580c203b4939c3d100ed0fb620c83eca4a718241ae87950f2e1bc231ec7990c7e1b243ca863d0f06494a938c60307ca157c255926f8c121cc4936c7a30f2549ae14b8240a4d307ac11e52678bde13ec932c7830e971e5c3a552638c06159c12792618c121adc3ba879aa4bf10bc21b80cca4bb17bc311878124b71e8c3d0417b822a05ea92cc4910be5495e2ea85f0a4ab11242258032a4a717c42cb82cea4a3180c22284aaa49f12142159244a49b4934243848917b149365eb849117e5492e9258b2509222d0a925c48709122ca2924cbf9181a12145ef524784160892922c3a70791) (ReplayFast.packedGroup 6 0x27f43f8931308160f9c2bf83f30a1e4f1473b53e18c660a740d58dd186ae0c2c1a94633854218cc6e893fb03564bec017808526324f841a8931d0c161a9c2a693ff07e6505e20c858ea7ff383c0d78dc8a7c318cc56d8aa502d64f829fdc14b26594f865529367865a17f499ec2c127e1374631981ab06a2080c2dc85b11ba24cb497d802d003a07e4a029416a65b4f846d581ad1b5d37461a8863303560bc498c8357019637440d684c31c35374610185b90b62343c11194168d4f06ac6fe81ad035e378498c8db88c67506c1118351263a50843538d1f27f618ca353d4210d4e50641a8932d04f2017498e81511ba238946d98d8700fe076407a86378c6e508a6e8d31d1ba201fc03d933d1ab13746a1086a706a24cb413c805d263a37446dc9367026a19d43b78663015e105c73a4dd1808a055c2d4860d0b76054423593ff28421a9ca0c8351265a09e402e860f03b24cf410081f9035200ac016817f28461dbc33a94251ba235f42858dc308a2352c0c5895aa84b04d407e80f51afd508e02e86630d3602bc2bb8216a7ff506ca1082230d4e0d44996805d263a183c3068daf1bfa344c9ff8df900fe05446c180f5026a19bc99e81f90f1e35440d4802b005a194c01e817f012206246ec5421819e4f9c07180df1c264e5c6fc541b86a2080c2dc85b1282d1a9ea0c8351040616e42d886a7282f14ac9b446a785ae0d3c1ac930704f2017498e8223040a506c3538d1f1c4a4cf49cb8d59282e39e2a0fc235283b02bc75486a88d4f01fc13c805d270a0ab42ba86bb046a1e3c353541b81aa4f9c06f8d51267a37e2a0cc351065a2aa4a0c8a9b069e0b141888af70baa4f92a0ccaf5155217f41878af705820b3c36786c50df21e8c3a9878d0db217bc18e85930ba2151457884fb0a5a2baaa01d4031aa94b7630592dca82f01ec9ca54158386130a9fdc4171a5d18ce02e835104fa01fc05786610c661a640ec8d2f0a2e085c16b938506b20d3a315c05d04fa02bc33086330d32197431586bb27f5504e04382950482091412381d726114fee9fd9316a823076428b8216a81f017498b82150a2e39d2a06d38b262d502e3bf8698a81304d46dc54078a664da2a02c2231a2d500e1248e24a7ff01146fc532d837e0bc41a7835706b2032c14a932d02964f9a996d31926fa4cb46fe93191bc2052c0a38d1f1b1a4ffc9ef94018d1a4fb63bf864aa65b4c64a00814b028e343c9f68d7f265a4f7aa00c14b028e4fb431586470d124ffc68993df1b054ffe0e681d5030a131425f8da6a7db017413e865d0d2a02bc20b8d2f04464eac2b9857715114f7e02e822327bd4e8e1a8827d0c5e4fe49ff93a327da06fc98c82f11bbe0d3c6fd8359035a052c0a38d1b1b1601640c29340a7db18bc9d193ff1b6e4fb40d78dfaa74701e403e807f1bbe39340dd93a2a7ff037c6fd53ed8c5e36dc02d835127f209f4057865d0cc218ac31986890ce637ec9f6805b026a0b5c1a7835903aa131425c8e66a7fb153472e53fb85ae0d3c1ac82aea70f18cc9c353f9882e396a9fbc05b015e4e3409d53ed81e603f49f653f58986399a9f9c0e3015d4fc616792b9063d4fbe3d186d8a7db4cec6ef53eb81920d5a9f4c08907dd4f9e06f80db1a254f9616792eba5d617ba9f1c08301314f860d781b31bb14f7e01c806aa7bb1b1c16753db9cba145c76546558f221952988d31105554f6616b9316a7af377c28b8deaa4db1694304926d0eed4f5632e86a7015e05ac11c53d3a5f218929e8d2f925d94ca627d85a526521d229e7c04b01294f369df93c0a7971a5c9e4c7910d514e2e9c58698a78f01749d553c59cba34cc9d580db252d4f0e0268098a783020c0208094a77f183c30693bd828a068a9ddc60f0c1a010402181a6a75310649d4537f882a105c765463b8e0a02bc31d86668c731a5434e862b0c72191c381937ea773198405753b7815e1974330862b0c66191c37f937fa6fe01ba9dac375015e0ebc33093b38efe1bfa9d8c25b04814ebe02e805f1cb54eb60eb8244a757076410853a981060fba9d3c60f0b7a16c41828371069d4e9603e807f1bc639ac9d1d2fb052a4e860168244a73f0a541225315835a06bc6f193151b754e7620b8e88a70f19cc09a536781e603f499d8de08c5f0d449b3862f270d4e6e07e9388a73301ac0028134a72f011493e539581c610449c2536d88164e129b5c08908320332317d351263a0a6403282ef06ae086c05d80c90356070c01881d703c60fcc9b58e9100b639fc76e862f049235529b3c29900ca4d9c0f1936d270f4e1c9c9c1c31d4d4e469c680aea7134e24057538f8efe19ca9c6c67327171dfc33053898c6e198a9c3c2990c1e20ea9c2c0af0cca0ab4361c6390d854e0e6f99381836637529bfc009075d4df603e807f1bc14dee02581f8a6cf0a64307936706a60d5c1778370a6f31e3c337537780824dd629a8076a6e7020c0c18185012a01246c3537180d602bc987d30f0c8d4d9e14c9367038601949b68ea6a6df0a64032936d85de086a317c28300fe10542a682350d5218bc32f80af01be386a9b5c1c3037e37529b3c60f0c160a64041936704d6007c041860b0b1e03a404c4a23845e28a42b88a22a6d327f4500857113f54d9e0f58244a6cb1bec344536386ca0bbc1a7435186a2392a9b0c2d706b24d6231bc6370cea)) (q (ReplayFast.packedGroup 6 0x50c4196836b0c1a16a42dd94511a7e0c440ab846b28b9519e97a94671b7e183ca149431065a510c1b65467a5ea36ca0bbd2f528ce51bc05a833f010a183ca149431065a0db4306817702fe06a46d980850c1e50a4a18832d06da012ca38c25f013105de05a92f51afa021400e81771b6627ac0c58d4b04be0252a37d2f528ce183ca149431065a0db4a218db2a8db0a3410d546b8bde51a630487830f2e1e52a33c2df058a183ca149431065a0db41509465859e518e36594618eea1a8c1124b718eea1a8a42fc88d0da2217ca149431065a183c5b8836d1bb24bd46d782df1bf64ccc6fc530f815e4c3c0364b7192722234a149431065a183c1b58dd925ea51445b88d12a8af00740208e17835205fa5b8cd830c1a16a42dd831102ae2dc42358e17167a1144246848f1c122d7ca2b8b2ea8a3183c446942928620cb41b586d116e624e4033831102b62dc423e82c10b9e515249cc88d0da224e4042810702fe4bec0de9450a67f4cfc0e9545f8ede198aa28c60f285250c4196836b02520c440aa945d067e324c67e94511975517659e8b71169251462418eec9273223419694292862516c6d581191bca0c44a28485f92720cfc42f54518da251745b98b7105825144168545d8da22234162833f05c633f4a2cd2eb05a14fc6307815106d51b46446942928620cb49f886d11b565164a2dc60f028e0daaa2cc6d11afe37cc25c860d0b5216eca2c8ba1093211aaa2cc60f0c1a068c08e89888da34bd49f886d1020e4bec6dfc1bd1ba91b469f892f516122f442ed860d0b5216ec368846b1b7e51645e74dbf892e12e46ea46d1a5ea4fc46be8b0917a2176c4469429286218345d086d105b236fc1888bcf28aa11f4246848f08a2056c5df8b971b86515e1e884e2a8ab17c4a25c78327bb1e5c9ee46d197424fc45848bd10bb62234a149431057e0bac6df86d106221e8c5e78781289617c29f8cb0917a2176c5da888d285250c419685fd27e251541888bcf28b22e84221944b28ae17c2a2ccbb50c1a16a42fe85bb08d611f45d585f1088a515e3c1873309595156307836aa7e32234a149431065a183c9f88bcf28a70c441b553f1911a2c2416d8bd127e2514636786f90f1a4e92a25c48317554fc608c82d0a6670a3441b5273a542132a446d3f12666284c6f38891025e51446ca944d030200740be888d0c1e18342d485bb28963acc2358ba108a23aaca298bbf0352056c27180e524e5514e23f8baaa8973a54a2584b91d6d512e251944b06255146083944fa5f651360de8eb6a6674ccc9f8834f28972f441889447179d51261b2834ea88f4e943f6c7ed0f0151160e18df2a7e34fc42fe82c1063e1b8c37c87ad16e617f4a138b48a74b173c2f75333a66606ec6f253938c1637fc11193931a254c569d293151cd64e74690823501b25072a21c085030205f4307860d005a007408381f904be06a29d1d3a31c9d51063d287338f2e1cca9f8c5fd058a4fc2a1fd38f0d5550f636282cea8770c2c18147858f0e1e1251bc665015d284e6f392f51b8118965128a890c1e18941968333067e28dc509943986160daaa1bc43509c550d6261841b09c536fe6df8a63a5ea37923f8c72d0e8e1eaa312ca25151217f453185d90c4a1e943cb86db0fe11c763cb871ca8570b04168542986b250aca148bd0a8672a9457a8333156550c6a158b84a85f377c6f385bd0b6236ac18482df28562c22a16c3651bc950aea15832f067e307aa15cb7306662c72968c31f06ba4b4436c5429866a2c22a13c5d90c49506e16082cea80f3abc20a8eb8a633021498c536983760d5a98cc243048200b406392faa60b50946d5463d8c7a182297ac1b9263127fe0428107032605fa41dc2c5067e0c7a3f8c2c1063d1fb63d187a125d9049e19685fd024e20ec1a8827d283628044f789f713fa1fc43f69369280e15d44ff85cf0a6a14b44fc855d09d24c14a1382c125e9509e0b593e7262150866f0854d1bd94c164fb89ef0c8a18342d485fd0b764c1403b8043008e11bc16089f3088649b2a0dc2a1107618bc0938e55044638bc692941b260b02d4982541b8542182c9c9d3970b1d20ee09382a10c1e0a749c9883aa83305ac6f95393824e4e4a9fdc27704f239324b2c1bf05e20d5a319c0e527810806083933a824f0a8431993a3053a0cb4307860d26da374406481bb0afe25940d1812705424e8c14e8dd1019215fc9fd8e210a5a08029fdc29d1ba2032494bc5270afd25962b785fd12ca02d405d929727c24feca0c81870a4e37eaa0cc5271bbd4fee2938d56a7c302d405d930aa52f026c56fcadf252e351c0c28d4ca52f062c0c38d7e95bf360c6ec81891aa118ce196860f0c1a18cc2b7829d252e05449b68dd10376068c9f0856f065a17f456f8add27f62a9a56fc5fd24ba2aa456f93fb82d24cf29f0c5fd12cb259492e8962a6db0c44187834ea52f4c749b6801d26764df431993e1053a4a5a9b6d31d0c664f8414e93fb26764df494bcdd127ce070c94b82231a7d4a5e0e1931d252e39fa984d36d0afd4a5e14e827900ba0764984840b0afe143c94b93aaa7f718cc14e93e727c209e4101805d263a00b4014802f27f603240e1857f07e6143c0dd937d03f2501473f89f713fa4c441f393c4a7f700bc014802d0c660a749f393e104f2080c02e931d06a60d640fc940513ee) (q (ReplayFast.packedGroup 6 0x519c0de8e7f00fe032405d94b71dba0fcc76a802f06fa103c20b817f1d8e3b9c779818300760ee49d48d770b0e1b241248e90a96f104c76a54b5837a0b5c6df8e6728ce39fc0b2817d0192031c06080bb043600c4a5283f329673bcc2a68edca96300dc01c8d5713fe362aa57c2891d0552b61ad82ae906f031c0608836a9570ee41d754a98a1e0872a53d2f51b7e36dca338db902ca05f406480bb294a375c2a683ef1b91529606480c7252d36fe0de92f51b7e3752a50c0c701764c5c10793ad1b7136fe03394a11b7e03649f38dfe9b7f52840de8dbf2923088c7484dbf9b7e06aca48828526614e6606380bb262e083c9d68dfca66301649cc873d0d3a083c008800726614e6602c864f0cee4e629c5d38b04295286a5081bd0b0a3bcaa51cb5906662c02a50c16502fa03240de94a1017615341f78edca943391c9c98e7ea93f37f49c98df8a92b036406e858d1c25524e0d580bb00b204d40e680f3292536fea4a8dbea93b02bc32e878f0d760abaa4dcdcd0b0e375aa4cc359292f091c15d4dbfa5ea36faa4ac2df2921524e0c1817ea92306eca26548f9d0e0b7c6dd548d84fe076403f86630d3602bc10b850f0ae615fc779548b851e4da2a44c0fd036601fc18c82df02de1a8c9c7867ea69b50a45c24ea9802e02bc754862c9c5338a473580872699521e1789448a90b52146fa539383ca4e4aa42c3191d05520e0f2826e8e0b1bb438254818106095c120547fa7f21614734547d8096096c0f281f8a8f71e44a3cc65f015d4d2618c80af269205baa12d425026a0214079817ea8e739ac18c8e86a8cf021c368485d90ba0d82a30c0e7057550fe0c1818710be357a9c9c08704aa090a9b7d40103994c5615a826e9c2f078c9b74d87863205ba364c05901a21b2236cc0370072361c6a3885f1b1d1b26048806d0d8f4fb432b46a381fa04d2312c319046517c622284ac862b0194999420383760a3c1a9417d911a17c470b817728ce07fc97a85bd0b6205f406080c703760c24296821c82fb22342f881770c4a019c364831528761b6412392f5010a0164307860d0b7a16c42fe817d25f6510c08381a904b6024c1018309065a374492e8275053a4e8c11193931cd6076498a4203862a17c43128177111a1b24307808502fa183497d81070352096c079806728760c2c36c93a50f061e5c36394610f121dd4351824725ea0b5c02c820305de089415194731b5e37f4702807f036e0ccc09a943f046d51ce9d287810f461e841ad92eca8bf517c0575461a8362e122f8c88d25ea0c54364808502ee1894033860f0b7a16c430586d92876173ca39830904061b44138826b13fe0a840ad847d0be251843c454738c1e182c0dd8dd1052a0a3c13543158d9222340bb862500ce51cc36c943b06160c5417781bb1ba2388414782231c510c5698c8e2525ea16f42d883091c6650cca3b8e29054a4e945c28783062a4f72a3bc0850c1e183414682bb016a039c0be9475a5f6041c0d45473911a05dc70b81f928cf4bd42de85b1005a078c99d83089c2f0214307860d003a013c0258e16a8cb0ccc1ae53678516091236cc6c902ee2234033943b061e0c2c2fe8c1d179e0ccc99e46c997a20b0416793670bfa18940bb888d00ce50ec5e8830b183e0c3c67e933d05824bd4307860b0d9e1b1436486f90f461e1c3c686d90de60c8c1b0822b05420a942f9943308fa09bc4ff815aa6cf17f43128177111a019ca1d8bd10616307c99e92f50b7a16c49b3830904060b041ad9464a8774bd42de85b102b20804181542f8f4a1b6e3cb86daa5a3016406c81af039a04d46bfd38f0d1924e63b786ac911b22346bf8939285e343a49cc62502ee22346bf89391bb2378c1118de51bbe0c2c0aa814705de36ac6f392d106b62fdaa17c1511bc924e64468d7f02ee16f42d8893900c2010c075807702a2054c0a28303285e0d2c6f9842f8c1a12e4261842f09c524e66878939285a50eaa22c6ff075d50ee49c81770b7a16c4a22943aa8b70ad40fc544592722234a2d8d7e927324e44468d7f02aa379249ccdf1285e24e41df8deaa85f0a3ca228352927337c44468d7f02ee16f42d889390602051ca17545d8d5e1cf432d493980b20a34a2e893900da192c3bf87170b1a16146f78df5082210b42638dd8a8bb00dc6a694519bba4f3e073825f05754b466f884751bd524e606e858d1bdd22364468de30c1e183408c81a31bca05dc185893915be217c6ee49398bfa266c4f5898905820ccc968488d8c1e183408c81a31bb205dc6f2830b0bfa22344cd898906b64cf2446cdd90c1e183408c81a302ee379418585a90b762b7c041893908d622341ad8de705e2056c02080e5012d24e608c8adf1bb2037c0bb8de505ae18940a781571b564cb4687805b284a088c3378ddd1bbe1e3c02582ef03c61aec6f381f904f60d6c12382ac911b04745f5485f8106039c12f93ce90bb1e1437946d183d60a4c12241778c1e183449c817703461b44446885d067e27ac6bf85a90b760474649846b093212e46f9485d8c1e183449c8177034635fc446942928620cb41b585a90b7625dc08e8b3d08d6053c0ab94511a1d05dea2e81bd25f603cc042817d0306189444686d11272217ca33817710ba50a40d881350cde1e3c34481d128df131425c545d8c4a2234368893910be05dc97a860f2852) (ReplayFast.packedGroup 6 0x383234dd495065a183c1b6869aa93f091c1204215a52a0852a4ac9ff1bb1508e4ff8dd904460b7c14281ab0192031c02c807d1bfe5254a4f81d906322c341a186e70dd21dfc3b786992846085ca5f8e1ca9af09e406480c70afe143c1089295a52a0abaa6ac21329a6386aa64c2b52639280e1098a032992534e0e18e04a993084c70d47798f2e1de42d24a0386b236fc10989ff0d363762356c33314051a6e03e82df050a06ac05a80c700b21a8c33a876f0d361ab49cc82231bfe527c15d94b583b20c641238232a9471dfca24c6730d4536fe1098dfa9b17528c603c32f066a2ee2360cb15180e0cfc5be42139b16070c6df8e670386084ca24868f0ede1b04a488e9101b209e41575449835603640e68183038627fc05a80bb1be6061c6bb8e470096025a710c24727c1084e10982d71abf070ca248ea68427070c06c89ff03560324063805928a2357c0be8de31bba4e4c6f0948d0ede1a3c6f281cd06ca060c1094d5f8356514406c805900fa03f435192d10cea060c0c3876f0426198c34d94b506ca357c42f8e2e9b1736fc4ff81ab1c42362ca2894c91bce3a1c07e92d1030653460c38d6110be38caa64c1ab1c42362ca288dbf01b2031c05d80590c1e0a14a64824129a203f435192d10ce6060c0c3877f04261b9c1b683430632356442f8e24a9a327fc06380bb04824df40d580591bc637840ec858d0b0a37bc6fa8411015e4f5c330940b042d53266c581ab1c4251446df89ff0c1e1834a648de31bba097c0d282b50425532630780fd25a2060c10994a7856a0db26c5ce21025e27fc0e28dbf035601646ef8e5701fa1a8ca5392d10ce6355c0c181850efe362c37393e1299a39341408e6386320d0a710c12f13fe07142de85b1061236fc06c8e631bbe395ca538d572992060c0c28d8b27c25334a68885f1c4153464ff8ddf1cae393414082471caa01f40d580590c1e393c1b68313299e39a49fc9384a99f032406385330afd533612d8e20a9974fb435f54c993fe377c06c81ab018e02eca3883191c9a531e12281e51c41529e4ff8ddf00fa36fc06c81ab018e02ec0c381cd28e21a3c18c876f1c9a19641208247006e0242a38c0fd00fa530c0b74e6393fe183c30682df1cc6068c0d294a700920db405a80bb28e238ca731c2df298d36fe1ac8dbf05ae0d3c73182df294e531ea6289ff025e0714a6484b9098a531aa64c0b5017600d401b80971ac1531e4ff8de701b206ac02c806d0c961dfc34694c9039d53161d994c71d6227fc6f380fd025e071406c81ab019202d402c94c5026e19bc3c786892992073c262843ca99302d405d8185030e3654a5e8d60a98b532425c54a793fe0b5c1a782df1bce03f409781c501b206ac02c8183298a073c346877f0c9619cca5381370972531c75894c989ae3acc23a8eaca98f0ef475654c593fe0b5c1a7812f28de0712a53c60f0c1a27fc0d2818305ae0d3c16f8de7025e036402c80710446529ca4754c38cfa1e4434594c1a8de073a731c3591b7e0b5c1a780d913fe06ac02c860f0c1a377c72b807d01fa0cbc19a8e552982060c0d1816f0252055433f867d174a398c3bf87910ce61a2c09b847f039d53064ff8ddf016a02ec4c68185030e362c6ab94bd8092025a6dfc35901b227fc0d580591b7e084c6ef807d0d4619bc33a878f0ede194c323866328fe02bc71080d9016a02ec02c94bd00d600d401b8d5710be0254727825b27f552f64ff8ddf00fa0d6406c80b5018e0a8c727885f0576355c12394bb806e52f2a3fce670386395c1ad947f1c9d084e4ff81ab019202eca2882131bc605f46ee93930b0a37d41f79420842706aca2880d900b201f435186750ede198c34d82132969514606c822304f24cc2109c05903561a8c33a876f0cde1e3c329821328a252eaa5fc50f0afd52ee06c80b5018e016415d8247297e52ec1438585297152fe03e80c70176075c00382451ab252f60c38090a977198c03e81ab015e1a6c06480c7042e143c2bf94b90ae6508c66b8bd102d227aaa5cce832726392aa28c05903561a8c33a876f0d5a1a6c331807d01b2032405a80c703b209fc05782170a1e0aec2bf8247046a08cca4685730632070c75c421381b206ac05a80c700b2514403e86a30cde19d43c7876f0c8e198c34d86ad0426088ca5a948105764f3c1238e2503b209fc2c28235015e085c2b98e4aa96b06ac06480c71c52076413f80af042e4e74287857f1d2536fe1ac89ff0c1e18340d28dbf28a201f4307860d13fe069402c81ab28a21a8c337878f0c8e19d43b7869b0426088c339877f0cfe03f40c180c702de529c7148e910456070ca3954a7818e52049e78e471c4a070ca448e32842703640d580c9018e0164998806b04f209fc14380071c52084ca40850f0afe3a0aa28c0d913fe06ac0639451266209e413f8de329023782a28c9ff018e088ca288de29b7f27fc0c180d9025e06ac06480bb00b2377c03e80fd0d4619d4339876f0efe198c33f816f02e236fc1f78e5c9b7f01f40d585bd0b62399c0e183091cae50a419883e7015d27fe0de8dbf13fe399aa49c28104ee3a1a4ffd467296a529c0de81bb035602d406380bb00b23adc70d8e7f01b201fc14094b9015e1974330878f0efe194c3448673292604d41ac835b01e6001407a8e9102fe369c15d818313fe091c0488d76a973)))) (q (q (ReplayFast.packedGroup 6 0x384ca75c3bd00d9152e0b389ff0426519c9be93e10356016434e949b015e19843bf8673030a53b46be84450a9536cea6f860d1b4e137c0e084c50426519c4ff937d0d3a526c9f081ab00b202bc0b482e30cc21dfca7194e702ce060c33980b5017635946d994eb08ee152c04b8d508a97537c4ff821328ce4df49f081ab00b21a74a4d80af0cc21dfc339865d0f1e1a2432385fd0d4601b40ea82d7077a50a47748e790a8a152c16d4da78972369aa76c18529d235f2a75c1ab1b6653a602c8136a9cf061c6fc4da782d2060c70d8185030e369c6b294e5816a02ec04b8d769acb084ca33869d29364f8417189ff26fa06ac05a80c7018201440248d5929323592a71c183042627fc06380c103c6217c10e8adf009e538629681fea9bf163417154dd93fe084ca33937d27c206ac02c869d293602bc331876f0dd219843bf86ff05c602d406380c1075e536e28794d984420aec16b83590685526602c80af0cc61dbc37486610efe1bfc32f87910d520ee41ba83af0a1e087411081d705ae08cca4c8342a9ab007c10e54c58426519c4ff94bb82fa52bea108df487d715341f554ab816a02ec04b54a5862e49b2a38c9ff0426519c6f081ab00b207046dc86a328e20cbc0e6549b850252baa24c6610efe1bfc1b9803100b20ee4a5483aea8670b5c10d53e18d3a084ca3389ff0356105c207937f1bea3a0c1a88ef31dd24ea475c81c11af20c6470e8dd7030e51c29dbd46f085920de9b18ea685c7084c17188371d0e5294317483785c6032405d88371d12104c1f78e8a9ab707840ef856724d90fa61408319002600540ba83e9047120de4ff821328ce4df41718e6b050206ac02c80af0cc21dfc33989ff05c6378c10994671cd60c640d580590c1e182c6ff8e91038236ec07e813528e20b5c0c18185030e363c6ad883704d64f82171c213294a0b8a704d3e91d952ade02c93b685c72adc109862f1c0a0b8c10994670c5e0d1455b89ff26fa06ac02c860f1c3a536405786611bb237f41b6877f06322e245c286ff0a9a3822171cab71c3a01644ff8213156e18bca3383451c0a4df40d594331bfa1534a6c80af0cc21dfc37f8e0905c63762704d4d9019202ec02c85711c1e0fcc706837306fa0ebc1dc8e0885c70c6455b89ff0426519c9be81ab00b202bc331876f0dd20d1c16b88371bf10b6e17182db24d950ce9be888d1bfa06ac18c94330d521e4432f94d9015d50ce11b82a514492ade4ff821328ce4df40d580c701820164307860b0d3a18bc2c7836d068a2adc123826b04de078c9d4821b05ae4dfc05793850cc20d6c3bf8de728924dca9bfd37f1dae104c76f53739d6e07046e04ab793fe084ca33937d03560164307860d29564dcc0e0808b006e0694a4d8249156e379c6e094c5030e1b2255bc35b153a50cc9c28ab70aea37d2a4dc60f0c1a27fc04581a50382084ca3381ab1bc239c46dc818706b603f4a3892d1067e267a9b9c21328ce27fc0d580b529560704a4d8db31c6637746aa93731c4a0c64a38549b8426031c060949aa957031c060949b1c8d528632e80ae953b0d6c18c8a9ca937078c10e94958a5a07ea34ed4a504250d16a49827b1ce1084e1a28e67018e1a741a280bb00b2084c70d80d929361614748835b29ae075c0ec9494a9371a741a282230b0a3a42a4ac2451cfd51169be8de103b2196aa11c5851bc536fe1de842c8427084c0df83451d6d1a7610981bf0d3a280e50182870512395a501ce69050a3ae234ec3451de61a7410981bf068a27fc7338eb71be6280c73f83191b7e4e6620b8ed49b7f280c73f81d913fe37cc03e81ab019202ec02c80af0cbe19843c8877f0d521bfc11c854d1dba0fcc76a837306fa145ca558ec69407031c05d86e7848a0b860f28e4685b30b8416c926c8d3b0d1434ac0d91c35084e1a282131ba9196e98f8210868b084c4ff85bd0b62070c0e083091b8236ac6db8345044636ec6d993931b720c642c28dd70cb6082c58685711611196e10981c11b6e0d141118dbb0b0a27fc6d581c31b8236cc9c98db906321a6c32d869517991a6e2dc85b10a562f2234ac1c1042636dc1a282231b7616146eb89ff1b56070c6e08db3272636e403e82851b5e03640d580c9017601642a685751b9202bc2c683f30cc237346e383730efe0ef4a22465b8b7216c42954345842607046db81c31b8236bc2de85b106120d14a148d8b0cb627fc6d5807d050a03640d580c900b21a5434e873d0cca02bc1f393e91b911a56142820f065e0cd45144345842607046db865b0386370414280c9018e01641a282110a1e15fc6eb85171b8d196e06380bb03ae07641228db8868b016410981c1038637044ff8dab1b6e36bc06c869b050a1a543c786bb068a0abca4743458382084c6d780d913fe36ac03e8db70386370414281ab00b21a7439e8665015e1a643bf86e70d56196c5018db903b20c641a282390aea16146eb4a0393fe07046d5807d1b5e036406380bb0482520412394bb1a951a6e03e82850356032406380bb29421a7434a86990e7a1e3c3bf86650d761b9c0578343063236e412282410062091c1f982a91b9236ec20a840d2935084e0d580c700b216f42d8812f042636fc50194d5065a0a1416f830928465254a6d80d10d364e646a8869929021dfc6fe86e71cc5536e0d582df050a508c99854d9882e) (q (ReplayFast.packedGroup 6 0x534c34acef3106e0a0c20b807d00b2076436c85172922196a1a3c21300fa06d418c83468427034406e8212868f02241a392dd29ea3b9a1a3cec71de63b5420b828300b202bc32e878f0c8e19843bf86ff0d2a0194331876f0dd2197c3c886a9038a0a34a738ee7156e530c287821d0442075c16b82390ae20d1a55bc08929c51a567798ed5082e016473385171b4e0eba1f1c16d1de60b8476a8417011201f473f86d11cce0a1c28b8ab707c63adc0da8694956f39fc17080db27860a2c748469581121b447338ec71daa1a54a488ab69d8f3b541dc83bd1d8e0fb4773469581120a2c37342e18d2a0b82a60ce671de616e42d88ed5290314aca0cc517179118ae145948085c305b47798edd082a0b8475b83e31cfe153431588379cce20dc317462b82da3bcc1f18e7f00fa059436c8e91044618aca0c8a248db3071414794c106a50f8e04382950dcd0b860b68ef3082a01f402c81b5051202bc32f87910d520b84a3386d91cfd0b860b68ef3082a01f40da8059051202bc32f87910d52399c1708e7f0a9a0c640ec823885c3399c0b68ef3082a01f40da8059051202bc1f18e9104460b82a7cc54924d90b8604382892622091c170824287c7021c32f87910c5a19743c7865300fa01641459481048209146bb824703ae00dc04883e302cf059c00b54f7a9ce384aa7ac41907dd4e8e9d18e54a9e73ab41a983651d3553c60e294df9cae537c1a954ef85ae0d5aa73c08929cd53b620c93e8a9cf10640779373a6e60fcaa71c37307e1537e1b28e549d730d4475c54dd8112032c1f754bd8c16163a764c0591cd23b5c7498ec9044600ec1dc806ea78702240e280cf01b6034406e8e7f048a009406684191d1a52046b8496581b2383a125cedf0b7216c412542d9844618aa125c52b27b62f320b6ce210b063b74254816d00fa01642fe8ee701ba10344b2827505220a6c14e82971d22399c75b8e7f044607640da80af0cbe19843c8877f0d521a649888239262e092c2a782d892cb3b9c4b293c31cfe52f4a69c1ad1c3553461119294a97b15fc2878edd038a531475b8357297a3b54a54c40d00b20de4a5454c58afe143c20680dd00fa016414080af0cbe19843c8877f0cfa1aa437f83e91daa530e02c94a9877a0eba9e1c0870dcd259676e8ee7017e02e4a548eb70dce39fc9e1896527014a5694a9316a78707141a98edd01ba05b403e8059278609dc74894c186ca3a9a9e1c40d278552f616b8edd081a037403e80590dfe1c043bf876f0cc219d4057827f1cce0bec3518dd4a95302e405f840d01ba05b403e8059036a1b9c73f8281278702bc32f87910d520f941fa83f9046e3b1c6bb8247278552660ec94718446196a99bc1c506ae0b5c745852704ee4cdc72e5449a5520d9432253e19ada09bc54ec24915394d7e002806ca61701640eb801503b20ebca548e5c9cdf060c05c80bf030a061c6ce930b1ad905b60b4816d26be4f8414e8e6f1d6d4f866ea81c51cde3adc1ab835305ae0d649bdd2d11c354dce01380cca6bf39bc75b829d12cb25947534ee387f235da737c3191cfe021c14b86e69c4b021c14b8245006210841f949ff9cee021c14b89fe9c43022421083ee93ff09140f28e3c85c73a242c38ece842735dc9d48ee6838b071406c80d11aa2084c06d8dff1bf2078c12f937a838b27fc0e282e31bd536ce9f4937e9b4f00240364d99a6c639ba6c3d4671cdd356e70e8eb9261a0c641238175002208ca42fc667015d1b6618c854b8bfa15342548bd1046e08e430f8d5a85c7152c17181c1038607144ff821328ce4df40d58e0d2986371c73a8ead01fa361a34ed49b1b650b8e0e282e3030638340c38d6910be38e22a5ced5038b27fc109946726fa06ac02c869d27c207146fa8de10db20a0c05741c59b32369c2a593e10d3a27fc109946726fa06ac02c8e21015e07140e18db39ce20a0c75c41c58426519c4ff81c51b660d42710c54b035619743c786891c425304a694e218cc21dfc339865d0f1e1a246d382e3042627fc0d58059038a4d8c7018e21039a4d7c3514e219baa369e2a5812f037e4dca6cccd990386369a6d9c2831cfd369e6cc82e3106e084a6ccc1830a960b8ca688e048a974f8434e89ff0426519c9be81ab00b2526c057854b0db1359607e8dd48db34f8434e821313fe032406380c1017653141f9944906fa37a22a5c9ff0426519c9be93e10356016434e949b015e19843bf86730cba1e3c344854b0db2152ca6f89ff0426519c9be93e10356016434e949b015e197c3c886a90cfa0c640b78013002203f4119824729ba0efc1de8ee31b9a052407b8da08db337f4a388e7e8a9727fc109946726fa4f840d580590d3a526c057865f0f221aa433e82e3016a031c06080bb0306152c36c8adf1aca0c64a4c8175002203dc1198d99048e013404a4d659bfa06146c646d98a96060ca6f89ff0426519c9be93e10356016434e949b015e197c3c886a90cfa0b8c05a80bb0db20c64a71817529ce004c0088d650466091c04a94dd077a35c236cc1830426519c05a80bb1bfa061ca5e8d588a97060c4ff821328ce4df49f081ab00b21a74a4d80af0cbe1e4435482e3054205a4a7194e70a96001c36c8e251aaa3884119454ba9be27fc109946726fa4f840d580590d3a526c057865d0f1e191c3068da7098a137c0e08db30a96) (ReplayFast.packedGroup 6 0x197c3c8867d0cba1e3c32381672a1601f40da8059015e19843bf86ff297253d428b9393295238f2a85c31926bf4d7c0ba54fd8516021c12094f7856e0332a79c3f91ac153c61f58e7107f218ac6b054e3a9c63b52a5ac62b1dc53af614280b9017e01f41fa83f91d7a35a4315804d1cea52d404c54e39d6e1614501840f00fa01640da94e3015d14561f58514a9df39343158d56a9c71614330877f0dfe19743c786471de60ef4207854b2986145c73349ff805e0fc228ace4d0c56077e1fc8d5682db06d40b3807d00260de40ba831913fd059e0e2816d03be059c06780d901b6034406e8e051bfe354414783530106384c1b2841b0a294d5e75c829d038a4d5aa6fc0af271a04da10ac1c500b20a741a983570afe0d6416b850f1d12396c111821482cf05b40e2816709854f560b281ad265a3814985c2fb06ad1e8614794f68c8b02241f945158c8a03320b3c16d0c16106c211858f038a032c0ef94f302da108c20d860b0b1e071406581df02da106c0b38eb106a60d94750416782da108c20d860b0b1e077c0b6841f2616059c75793631d39059ea6f930b03be05b42118eb902ce0a0c1de840b0196031403e805906f215345e88b9729c62f2428a853f043a2f3c0eb92ed04724f543d086ab0f1e1e8c3bf87130f021bfc21685ed090e0eb2a71c3bd0a6a2e5aa6fc40b00fa077c0b684231d72059c141805902d602bc32e878f0e2653f2985c1df02da059c20f80cb038a4c2ca6f8eaf06a60d9474e54df82da108c2d885b90a56077c75c80cb038a15345e4851729bd4c2e0ef816d08463ae40b38283083e102c065807d038a01640b580af0cc21dfc37f869929e2076428b94a9042e53bc757416782da108c20d860b02ce163a6ccc27d050e393a0b3c1df02ce519c6cc8e7082cf077c0b684231d72107c20580cb017e01f40e2805926160fe40b3862b1c9a0a1ca7186a70c75059e0b381ad1aa14c2e73b8eaf04820ad41a9416783be05b42118eb9083e102c6ac8d57050e059a0efc1df01b24c2c70655078a9a2c22a6dc41b1d9d4c2e0ef80d901a2354404180db1bfe536c18c80cf038a4c2ca8483ef2a0d5426032828d0199541e2dc85b10b0a14ac7078e1d1bf61534a0c52dd9db23ba42a692dca9b737f43158d50a90335c43158e78a6973a0c3158d78a617077c06e80d902da106c709424b8d52092a96ec5b90b62520472f41df82da07149a5816d038a077c20584c29de30d6c5c241df9de20a040da807d00b202bc32f87910d52077c96e824b1d954b760ef816d1cdf07143b084c29b4f0164287865b04463a22109c1b500fa084a3b0c4231dad077e0b681c503be130a28cc3bf077a3b6c26b8ed883bf3bc4140807d036a0164057865f0f221aa428c824b03be01942b786610efe1bfc18c816d0196106c76c83bd261608cc12392dd077a02e4065806500fa06d402c80af0cc61dbc37486610efe1bfc32e878f0c8e152ca6d94c28a9701646d3424b86320a0403e854a83c3187c93641df8a3215bc778828100fa06d402c80af0cc21dfc34c86ff0cbe1e44354867d063207142dc85b10a56077c72e824b27b6076432d8217110e22241198223066a091c7458b830b1a4aa476c8e0f298639bc009816e83bf15bc2d885b90a560c64140807d0bfa12a42a68239179208dc2b381e103be1454936451982da14643b08edf2a0b108c6dfc29b252d1d860b681c5298e541228ccdbf1de20a0403e81b500b202bc330877f0d32197c3c886a9063217f4a838e5d1d160764111823904664eac2b084eb0aa214643b087970f4a18845144dbf9de20a0403e81b500b202bc32e878f0e2605b40e29509051a541476f84230b0612fc76c84c51b7d54160328ef1050201f40da8059015e19843bf86ff0cbe1e44354831902da0714a8294a90a1e0f941fc94d5112208dc26182470172108c04c8d78aa13541c2c28edeaa0f3bc4140807d036a0164057865f0f221aa418c816d038a0f9411c84c303b2108c7345505838a130ca7dc41b08463ba2778c16d29f63bc2a81c089083e0fbaa7dc1c526953bc60b683e326fe3bc414481b502da01f402c80af0cba1e3c38994fb28ce39d4a7fd46729fe54060e284c2a9ff106c73c94fd877a4edaa7dcef1051206d40b694f502ce53ec0b681b500fa396c1448059015e0714a6380870482091c32e878f0d760a247448223055553ee144807d036a016405786610efe1a6432e878f0c8e53ec72e93db1d16088c108800700d553ee03e81c51aaa38e4a63c0cb098538e604394c69aab021c02c80af0cc21dfc37f81c50a2e52a426180cb0836091474681d728e1059e043828b272618ac1208245048e075c71c807d00b202bc32f87910c5a19743c7865300fa016471e8d5506f200dc0b38090a9eb0a2403e81b500b202bc330877f0dfe39dc7268e7529c7071428b94a91cf24ec620d84c29de305b41f1937f1d06021c3688e69065a280c0da807d00b202bc32e878f0c8e52e474982231dae07149d883bf077a3bc477494d38836524626b84bea763021c0e2805900de00dc2618d791c96032c9d853c385be4cc2763cec71d9610342c18ece9d8f104c20785831db12ade13d82851c9d20de02c8e5b1cea3a240438297048a088c0eb821087c70714170c4230985084e07e82df27ed05b60b682e11daa0f8c10983471d6e))) (q (ReplayFast.packedGroup 6 0x40c1778e9a82070b8c7448103042a09e472d410182da04046df810388463b52080c16d07c6071428a8d8702da3ab40b683e30ade0b8c0b3807d00b217f413d80af0cbe1e4433e883706322ed45dc81750022040c0808da7176613ac2eb851b0ef21d5a6d3cda71cb520de171807d00b205b41f1827b015e19843bf86990a2a39d414b857f0a1e20da28ac16700fa016405f80cb08461b6472d8ead050a088c057865d0cc21e3c3bf86bb0d324c4415782471b16090416b93171ce90f8e1718e8882db109c171860b0b1e14541de81670bfa15bc0b6832d053a15fc29a8533188a4974621416d8a2a36fc0e28d87077a0b8c03e805902da524c057865d0cbe1e3c3c886470cfa0f8c94a83191cae088c038529582ce01f402c935e87c701f402c82e3292602bc32f87910cfa19743c786470456059ca39935e82db0b8c1f1816d156e09e472b416d87c614541de807d00b202bc94a8e25052e52fc0b6529580fa016405786610efe1a6432f87910cfa19743c786bb0c8e059c7268e71044601bc002800702ea083c19782ae87c70b8c1f18e908a2b109c171860b0b1e145406581c508464a5436c930b27014a5621185150196071494a835705de3a9a9b1c70507594a5621084230a2a02e406580c5017e0b8c0b3807d00b24a54a4980af0cbe05b43c8850f0cfa535476e8eb707f20c646bb81732613060c04b529588461454a338e7e8a2b109c171860b0a2a163a6ccca031b320d4228ac0cb05c6071402c84230a2a02a436c8e671d220d4c1ab822306b20b5c37392951cfd1b9e06580bf048a09040eb824726b1145621180cb05c601f40e280590a2a0d5c16b8e671d22088c13c80af281a1b9a714d3fb04fe393a373c0cb017e07141a983590dce0904123842100b202bc330877f0dfe38a498493130a1e088ca548e5c9c53032c71446e780b239ac72682790446527228ac423019602fc17181671cce3a4475b82230dce39fc1f7c31914410b8e0e282a10a2a0fbc34a936305c636ca9b1c69508160a342098e0929ce161c9bf4e09a7d23b6234ac40b081e103470443ef8a2a0a340e293d50d2a0fbc9cc8ea1a9b63b5234ac3ef0a2a519c0e2943f26c6531475084c30d295316a1f851507de519c0b3807d00b253fc1a886950836107c73c8ed9050602bc1f594b90cbd50fe1f78515051a519c0b3807d038a0164a1f85850d3a02bc32f87910e1a5314a7e543f87de1454a33807d00b253fc34e80af287e3ac420d8eb6a87f197c3c8870d07de53fc28a946702ce01f4a1f83470836107ca7d83eb1db153fe211841d1dcd53f67388eb11d72539c1f58eaea9eb0c5ca78c5490a8649b21f7c515051a07141f793d5836a4f526c3c4c30db10fbe1f785151b0e4d8ca808ea687df361c1f79399838a4e621f7cd870a2a519c0b3807d00b20fbc34e80af0cbe1e4438694c51ce23ae41f593e91d5d531632f87910e1a1454a3381c51b83130c1a3c16700fa3bcc73f834707d63b721f7c515051a519ca808eb702ce39fca6283191dba22041f74d878a2a37049b18e9b1b8214540e2828d06a60d6419693d528ce059c03e805929e20d4434a841f1b0e0a0c057865d0cbe1e3c3c886890e1a12e426283eb03aa383a1f5c37907d5361e28a93631b0d1a5634a8e7ea9e3370428a936308463a9a9d6c2b5013137066e08ead0a2a519c2c28dc102ce3b5c73a8319176a153476a841f1d95370628a81c529e206d40d993ad1b8153c628a94670b0a1a740b3807d00b202bc32f87910e1a53d475b8eb9083e3abc1bc94f0a9eb1454a3385850d3a01f402c80af0cc61dbc37486610efe1bfc32f87910d5219f405c828d00ca059ca1f831902ea004c00894c30466143c12394d8a87f519c73f865d0f1e1c4ca7f53ad9d2a019417a946d005a050a36cc1b51d6d05b6330877f0dfe197c3c8867d2952530c0b68eae8a2b071428a86d9275a16141478351082e3b3ca73937ea75b102c207939989863b52750c5871d411b669cc8515038a130c36c4e03838a0a3c1a983651c054e6628a81c5051e0d4c1b29399035a380a9ccd3990a2a0d4414781c506a60d9472a81c50a2a0a3c1a9836506b201f402c8287015e19743c78e031c5e1a24a1f81cca7174e2c057539988461b6428a4ad984fe4c5a482ceb91cae16e42d885170a5624044828ccf176603341458e71056208bc56c45158a2a4e642c68eb0a73307149d6840b09864e626d9c40b1b654e662c293991de54eb69d685152a02059c2dc85b1017e032c20d8423083e53eca6d8e5f1db214ac28b8ccf1766334c2a6833329ea3004a71c2b504814eb673393ad0b0a059c0e285b90b6214ac76a8ef30a2e24045d9831929fa39fa9d6c58514063b542dc85b10a56399c0da807d00b202bc330877f0d32032c05f81671de6145c5d98cd306320cfc73f93ad042d1456a7185150816540228ac5151cae538c0e2950b09855436389842caa17059c03e8423083e3ab475c8eaf0a2e0de4a5494f10dfa52e63c8870c8a2b145420784110b0a3b5a28ad4e3038a14542614ebd810e0a2c0664515836a538c0b3807d00b2108c20f8a03015e197c3c8870d1d7a396c72e8e6906f2145275ec07d036a0164057865f0f221aa420f94b9077a3af2a5cc07d036a0164057865f0f221aa4211841f29723af675e8ecaa97301f40da8059015e) (q (ReplayFast.packedGroup 6 0x37ca373c10102fa07142c2870d1bce3ae40428181005e1b9c2a6925d9d5e0fcc20f8eb68dcf1c34373828b1ce13b2604281c5030203cc97a810102fa016404084150a9a39346dc82df026a19d43b78663015e03646fe470d8e1a0714261870d02020714764808907e600bc97d8df29d931614386810102fa07146d38a6d05163b1ea598e7e94db183c3068a6c8ec30404a5d470d8e1a032c2c281c510fa1d8474d4ea180fe4fda74dc58d084936ce6dc92d11bf921f606580bf020205f40e2841b29f6107c6f78ed90302153401682451cf11d86a738ee68e1b102c06280bf0b0a04040e2805901ba36cc386863b0ec2519ca4d8e0325ea060401680f31cea371c03f80af28da198416b93868ec304046d9870d0c7616145018e9a8e1b032c05f810102fa1d8420f870d10f93a6e06e840b019602fc0e280591c064bd40c0802d01e6091473a8e5b1b8e01fc16f9388906f102c080817d00b220dc03f80af0cc21dfc3398e9b0a9a39747048dc89d3701646eb8e091cd120de20580cb017e016441b8e4d1b72020416f80af271a5022701c1011bd536ce06580c5017e1614080817d038a36cc97a8181005a041c122949b0c6e08742878e03083e39bc1de80dd0816032c05f8059020620dc6ce807f00724c3a701c5851c0636ca31bc0cb017e07140c0802d048a03cc97a810102fa16f42d883091c06107c31b8e6f836e375c6e48d878a9a36e231bd49b01ba102c080817d00b218dc6e0807f015e19843bf86731b0e016428b8dd71c130b7c09a46378b6216e429580dd0816032c05f805902063b7c72e88371b92076403f86369c0702fc0e28181005e109c1f884248c6f0b7c31b8b6e9b833a0c28b8e4c9b6704046fa817d1b66508420f8da69b6704049c98ddc9b4f04046f94d8b850a3932536c08526720604011810714da0332667c0d901ba384a368c42308421b4476e4a6d81ce06a2535c6fb0c8d1b9e08081c51bce39c404286e690fb04040e28deb0dce39d241bc101038a37b473b86e7a7420602368c10107ca05f231dc1b71baa4bd46f9410380b2020431d94a88203040406c80db1bfe040c08080d91c05059e72b8eb90b7216c42958ead0a2e333a081c10101b603646ff81670202036c06880dd020616347468eb11dd2520418c8bb51dce153476c841f1c11040e081858702021b0606d80d91bfd040e08080dd01a2036c0678167038a3a347588d7129020a4418c808310fa53fc0664101820636cc2c181008a2b130c75b410182023b3c081810108263b64a818ee687df362c36043e386b61b02171c60f1d723a0c04386d11cd20db470e822306b628c20bad39d1d2505b67128ec682070b8c0b383ef020605d41a8862f02da16e42d88a7114da15c42958a6a868f016411186e682eb04040ba85831cbe53fc6df417587de05d413b81c502060aa614e835705ae0d4c1ac805929a105d6081829d07de04042c181c506ae0b5c1a9835900b239e404386d1263a091472f824703ae088c13c935882070fbc08082e302ce01f402c83e30206519c1a280af0cbe1e4433e86a9055214541a38ead1d420d141f1807d06322ed4440817502e652f400880f7030608cc123824927d220dc386c54d1d950d1e28a82a902020f8c03e805907de0b8c0819467068a02bc32f87910e1a059c1a38eb11d720faca768eae868f0aa41f1807d00b20fbc171810328ce0d14057865f0f221c340e294bd068e370241bcda91af2392c02788368a2b040ca338e750a2a040c0e28da69c73362c1b686c09b4f519c603c4c31cfd14560819467020239e473882a907c601f402c83ef05c60d14057865f0f221c341a3c41b068d0aa608083e300fa01641f782e30206519c1a280af0cbe1e44354867d0536145460382a91d61301e080816700fa0c64440817502e6004407b81830466091c12485831b4235c47208dbf009e02e404a45158536519c73c82a9883a4a5a081c3e307de01f402c8103140602bc32e865f0f1e1e44323867d0a2a0aa4756816702023a8418c8bb527d2301c6c3d3fd1cd1301e1f1807d02ce0c640ba800500b2088c03542a98a2a3ab428a8e5b0a2a0f8c03e80590206280c057865d0f1e1aec1f781670446301c1548ed714e215c45da8333055d301e28a8e748553021c057865d0f1e1aec9c5865b05ae075c6c58243048e0aa228ac3e300fa01640818a03015e19843bf86990cbe1e44354867d0cba1e3c32383ef05c652f428a8c070632395c75c82230a2e4eaa603c5b10b7214ac171816700fa2ed45dc888102ea05cc5d9801101ee060c2b882331b523b24123824900a235e441bc0e9012914560818a0307c60fbc03e80590a2a395c7388eb90446021c28b865b03ae090c12393108a2b145472688372a02399a41bc0cb1c7114560b381030b6216e429583e300fa016450180af0cc21dfc34c865d0f1e1aec1f782230a2a021c98882af048e362c12182d703ae083a28ace83281e145c5d9833f19a50f8e0da81ad1c09040e081858307de04040b38e5f07c63ac2081c58307de040472f8e791d620a140438297048a09040da81d7048e040a1f7c2e302023a34748841b2a010406080840f082239bc76a43e384460fba080c42705c6182c080858e82db088c9d1410380fa016405786610efe1a640b382232626301c107410182da0714080829d06ae) (ReplayFast.packedGroup 6 0xb641a88519842a04040be86a70a9a4ffa16cc2e3038a0a741a9835706b20b5c1708231810a07140c080f32672060c97a937b1ba908b628a8215014202a41718101038a01646ef8de3044608b4043931d052a0914123835306ae075c9b0422d8202085405080a905c607143b082a91bc108561718215046208b416c8e210c5d0b661718215046208b40e2829906ae0bec16b835306b2519c04482d9267206043738a6d030603cc2108db305060d4216cc1c5042a0b8c1188699045908c617181c501b203743d086c0845b085404481c50a2a08b40c0802f07e6032c20584211b3221f2116c2150a2a0b8c08080590b7216c46ef8deb1bc6088c13c851906a214ac20b8517288a2024a09421585c604040be81c5042a519c14c835306ae0d6416b82fb045a333c4b282d9010a4ce40c086c1030603cc2c38db30a9a0d42116c2e3042a071414c835705de519c4ff822d038a0b8c1ab8067287508b617181c506a604040be87611bc209dc118822d1bc61c34a2482b5103527fe1718215038a0a641ab82ef06a6183c4ff83710dcf02140e2818101e600b499c818305c60a641ab82fb05ae0d4c1ac946700ca01645368db30172102c03f9343015e1b9c6d749ff85c608540e2869985320d5c17781011bc9085617185bd0b62085416c92f50d8215ce101948b06ca0c1216cc0d90202376210ac2e3038a16f42d8821504ea0d4c1ab835905ae0b6404292f5267206041828183005a03cc1b282451c5236ca16cc2e3038a09d41a981011bbe09e4a168de2842b0b8c0e28699010a0604016939f05b21454171810102fa0164033821506a218ec20b841527f215cc2ba8e75044628a411793c4842b0b642058699010a07140c080f32672060c17192f50a2a0a742bf835306ae0d6416b8db3042a104c99b8dc885b31a64171887d052a0b6403f80811ced0b66080817d0a2a0b8c34c887d052a0a7431d835100b202bc32e878f0c8e36342a682d91cb921f604281c5030203cc016933903064bd4171805906a60d5c122835905ae36cc03f80af0cba19843c7877f0d1219cc0e681351b5d1a6628a82e3065a04046f18ded1bbe1a6420a93568d33088c0808ded01020b8c0e28059015e504c33087611bc21dfc14e869927b20d5a28ac2e3020207142de85b1051e0d4c1ab836514c60c12171c101038a0b8c6f38085030200bc92e810105c605f428a8e5728ce39c42a68eb9106f541475b46e780b219843bf8673286604d228ac10105c6284c28a81af1c09145637382e31d0e04046f38085038a06040838d950d824f7c323878f0cba09e40408059015e102c28a42e38dce0b8c368ce210112071436889ff03011b4608081c50da2130c6f946d18c16505a28cc101038a01642108e250c8a00bc1be92fb1bd2378c6f58ddf26fa00ec1dc80db044601bc323878f0cba02bc20785831bdd0b8e28c82e31d9518de2618edc85c71b441718519020205f4a338ed70a9a39d2171c5191c064bd417181b71b8d0b8e37386d10a32280c70186c125ea0b8c9af8e8885c71b4450186e70a32380c04292f50d8207140c0802d01e620dc080817d0c6e08ac43e8175082a0f9c171487da632091c0408085038a0604079933903061b0497a8059015e1974330878f0efe194c339887d1b0e52c404894cd1aad361e0408da690fb01646dd8e091c9d18de76495011de50aae12382aa8a331b44373810102fa18dca33876125ea1b0431d8e6f0ec202140e28181020e526c9bf80591b0e38e473b8d9d00fe00e4057865d0f1e191c03683bd0a3221f425f4e39838a130ca4d8059010202bc32e878f0d12191c080817d010a07140c081072672060c20d8e390a9a38746c7c35b0399361e0808ec702f935f673f854d1de535566c38dd68c773a2c735854d1d2518de36886e70202280c6aa8d7d0c76363c31b887c9afb1b9c3688a031aaa02140e2818101e600b497a86c1106e130c3688a030dce355404292f50d8207140c0802d01e620dc9fa86d10dce280c6aa8e5b0d824dfc6be8e912632369e1238da69cb7020476e4da7844601649884d7d9aaa021497a86c1038a060401680f3106e4dfc02c8d7d1cfe3bcc745807f03b24f6ca3848378196091441b4d55a6fe04046fa87611bda377c6aa81b11bb1355604081011bc6036c6aa8df28da31b446df86e70da24a546d392f50d822adc7448e5b1b1e4c5c6e34da7838a130c6d352958da236fc368929525ea363c37386c1156e4d6414b8d7d1d164d7e72e8dc9262f088c9e14d8f82020714261863a9afb0de42098081156e071402c80af0cba197c330878f0f221dfc323862d0d3236349fa8085038a060408380f325ea01640ec80170072363c6be822305be4c5a6c6c085038a06040838e6b1b1a4f7c7265359810a07140c08023005a15fc06682450a1e033c2c184c3156e040431d8edd00b2020420981031cf2397ca4c8e8ca52b1b440808ded1b7e1b9c0808de3038a130c0808ddf04464a5414b8de103b2104c040827b01b605f402c863b015e1974330878f0efe1aec34c82ab055e083c117833507ca2ee294ac10102fa15fc29a85831bde0ef41f28a408da3032c05f81c5252a060401680c50da24a5e293821c868b524c1a28e6a9c73333c02c8d8d1cf200e4a7546d18dce4a5497a85bd0b620c2430786d11c714a56080870d8846))))) (q (q (q (ReplayFast.packedGroup 6 0x7160e28e6682e705cc1708edc999f39dc745860f0c164f820b9c1670c1e0db40b98e4d1c9e37ec603c31906b62e141f28b7c82e705cc20e84c30389026613580988ec306d403e8e6b1ab237f40c380d506b6074c4cd89950d1e0f9ca2f42d98cc602ba0e2c05d0c1e059c1b68ab7036a01f43d08e7f06323a443b08e1b06b6037c5c283e7015e198c3b786e91cc60b640e247618c1e0db42de85b10ec2301c1f743e387c61d84603c14b061129b6307860b04de39fc7488e1b153a35da531cb7d15420d6c1248d5082e705cc1708e6692cf10349f947618c1e16f42d8830106d20fba0b9c16702e62adc3b082e101ca01740da807d1cfe0c640ec8a230cbe1e4433e86a90466091c9e08967030635940b74a239dce27fe20680af01c603846ff496781ca4f323b0c2e10ec105ce17087a082cf05cc05d80c702ce37b44b385150c5609146a6801f13c7040468783fd07f237a493a8dee92cf0a84a11470d80ee011471946e7808252aa368c54d26991b0602e94888d4f02d406081010c1a347c0208699897201dc31bc4a109c5077e1a383190d821c3416f81de868f39e41fc8d5882cf16141a38eaf1d72059c2a686d11ce1059e2d88e570b0a3ae475685170202349c2dc852b0c1e18340b38bc902d2278c74a83f382a2068a1a3c58d0b6205cc2c285b90a56031c05d85bd068e397476f93db07e60c246e482df160e2dbc18c83331cee538c58d43f383823b721a3c1730b0a280c2d885b90a564dfc9d7807d035616f434c83090d4e022c31586e70c6e0fcca778e5f1bf60c642a680e1068e2ed21f9c2df07e60c646dc46378c6e241618c95068dcf39a46eb948505be1b0658483e516011a9e2d885b90a561a9c36081df83be397a360c9ff120a1b9a353cee907f235e234cc1730b0a070434c8e7f296a3b9a0b9c1730b0a37d46ef8ded1bce16f42dc85b10a5637ac28b86c1061236ac16f86e682e705cc35386d1a72638ca353c585140605cc043828b048a009431585bd0b7216c49bf852b0d820c24353887d0da239746e48edf27b63b646b682df16a62dac06b821312cb111493846d18c5616c42dc852b04561b444b3896513ff0b7c38649678c5608ac373890512cb53bc1fc8e5e8dcf1b9c5a949058a2e3b3c1fc8d688dcf0f945b546d19dd20fe49a546a782e6021c1458245004a18ac2c286a701d63a6c06641e1862e0782353c1011a661a9c43e87a08d8316c40b980870516091401680250c5616f4368887d0d821b9a43ec0ef1013106c06646d182e6021c14582450da21e860808d3e8ec33b8c773470d9b9a0fe46a546e782021a9c69946d1805a00942de85b10d83052c18081428d4f040469b83f91a0505ce2dc85b102e6161428a81b51d5e395c7388eb90a9a14ac75681670a2e05ac5e441c59baa0b7c73341738d4e161428a85b1020216e429581731a4e3abc72b8ead1d72018407585170a9a059c5e481691d6e3a544f193bb00ee055c21741738b6216142dc852b0d4e14542de817306120c640e28e5d1b923b7c9ed82df160d071635385850a2a16f42d88173061206049be86990986106c0e2469b92ce0cd44be43f385be371c6eb8d552831071618c81c5176a2c042a6869b1cd1071618c937f275e071434d8e691cbe0fcc6fd469b85be371c6eb8d550a2e1a6a353c5850a2a16f42d88173061239c473b8e4d1b720b7c31bce830b7216c42fe8e750a5637045838b5316de2dac18b84a90c3e53c2171ceaf29e63ac20e2c3e5161105ce0e285850a2a05cc2d885b90a560b8c075860f0c1a18dc7578e571d5a3ae448285170a9a2f240b493bd13c518de31b84c30d330c64779854d29811456a57888c82e707142c282e302e6052c74e41738b6216142dc937d038a0b8c74d852b083606040b98e571d5a3ae428b854d02ce2f240b493bf13c505ce9d7840b01720c6428c8515176a153470e80e1015e197c3c8867d0d52356c0b94519a5ba3b3a28ac3190b6216e429593af081614542a6824b17921e4432f80af01c237ec28b8e0c8a2b102c05c8e691c3a076407080af0cbe1e4433e86a90466091c986816f01ee05146d443f381c20d1ea3d824a85c704042dc85b11a36349c6998d430632153429594191a5d0b660a58ea685533b640708e0e84633ac40708e04845b040468980e11a6d07162c2937d038a301a10ad3bd012d07166fe8e771d061054726805d0302071405780e11cf2106c73f41c59d061054726805d0202347c330877f0dfe39fc73a841b06f2370473c83af0776053473e418183020a0413f8e568303362c738417d87ca0fba080c1c505c60854080829906a60d5c1ac82d705f605f40c0932d0462107c53641818da205f61718101038a0a641ab82ef06a6183c1b8817d05c604040e2829906ae0bec16b835306b2519c53685190462108c1a8417d85c604040e2829906ae0beca338215270654143b0410185c6071411680890202060401783f30196107c1a9835706b20b5c1184101845a022428a8215014202a41718101038a377c6f1817d1bc20a541a98357048a0d6416b8031068e0fca0bec5150202378c6ef8223045a37ac10a80ab014202a4171817d00b216e42d882a906a214ac9eb8a2313f64eac9a8863927520ef46f742a9842a028405482e3038a0aa2116c2e3038a08b40428181005a4e7c11692f505c6) (ReplayFast.packedGroup 6 0x519c1a2937d00ca182c6df80bf0172108c5368e7f02ea0104511865f0cc21e443bf867d0d521bfc1f4816d043a078c04c416d82ea0194287816d076601da0b6c16d075e3b520efd4670202347c6908c071a25027e2c6809f1d5e059c0808d2701d6019475882e3008201dc1eb83f51d55027e2c6809f045a040469980eb02ce161476f94671cee06d434e828d26fa3b641548411015e077c109422d80be3b2a109c0eb051a197c33187910ede1aa4374862505b6525a0efc1011a6601940eb821d1c7a01149ba409f8b0a027c0b3946726fa084c11681df0b1a0c6405180eb28ce1a7414680650c1a08dc2a68bb504961e443b5857b0a1e087400f8698846f4c9470e41df81d6519c0328dfd01c2034c73c81df1ab108b62c6816728ce4df404f8585042606d434e822d063208dc9bf80af00be222c2a68ed6846f0c64075828d00ca197c33187910ede1aa437482db0576091c11b862503ae08749ba80450a9a392a16dc31901d606d4146806506b20ad473194d905ae4dd400f946c845b519c34e8e831cf2105473a80eb00be02bc32e878f0e264edca33806507660ed403b80471ce5084e0da94670d3a04046a18d1f082a153418c8bb51116092c3c8865f015e163411640d782e6384c06b8d5082e703840698d7082db104c2068ece813f3adc76e86d902ce0a34a33937d0b0a526c3d080eb02da0aec12382db1d4e084c04f8ef31cfe153418c8173046e0b5c17a86ab2946375216dc4151de5084ea33949b0db24df47798e7f0a9a0c64445941d046d05b6307836b02da391a0efc04124f505d602f8ed482db0194185933282cf05b46f681671bce2adc6f1860f06da37640ef81752979077e6f38ddf03be10340ba8dee83bf020406f81b100ba02bc331876f0dd219743c786bb06b652b49c2824703be3784043926a83bf04046878061111a08bc12483431a9a082c0729377170505d60808d0f01da4e5c6ee416d82da059c757807d1c0a06b40ba94071d2a3a1c70280df1cae017413c80af0cbe1e443548eb90202349c03094bd01da0f6c10980771ce2006c0ef421384f20404693860f0c1a07642a68235048e09246b083f32781077e07680610c1e182c1ed939700ee007c0208273048505d60808d271d6e05d4076821303bd0a7e14b857e83c301840f04233818e130a109c43509710786022807683bf018438641758846040469380611d62130c06380b50afe4ddca79417386321b420b6c16d02ce2adc0da807d0c1e16f42d8836d02e602ec06381751cba3a2c76f8e0f00ba0d6c06f8edd03820c246e4943105be2be459083190aea39dca4f938482eb05cc06380bb0c1e059c1b6816d02ea07040ef8241038a096c6fc82470b7a16c418483ef09522adc0da807d0bfa084c1ad80df28620f9c72585490a8608cc6db82db03c108ce02e9384842716f42d8830907de12a47278e93291e0784938942883c30fbc25485fd03c250c20efc5bd0b620c24307836d156e077c1098dfb1bfa38746d782df1209084e1f784a9036a01f42fe835b01be50c41f38d5500b602bc331876f0dd208cc2a685490a86393416f821315f22c842ec94a4846706d47348e8305be398a0efc63b28e64d320bac16703be3a420b9c60f02ce0db40b68ab7036a01f40b98e5d1d163b7c707805d06b605d476e829f0466130a14fce8b1c1e037c03e860f0c1a35b40d281c5030e032c4cf899b097e15d4262933e82eb383c0808d3300c2183c1b6860b053e333c04180e50a323b720b9c16702da05cc0ba831703bd07862a4854315f2078459043178986182c18b423380ba021c065841b0482091c12d93951c81074e26280e500824c240e941df82ce05b43d08e1b1cce183c1b685bd0b623bcc1f181b500fa037c02e8ab7082a02bc330877f0dfe183c1b6835b0952105402e85b90b6217f42958ed506f2145c1d88b831836305c2ec94f482eb2adc0da807d0202348472781751d263a440ef804101ca130c02e81011a42018420d8e8d1d1227fc1bc85170cc21dfc37f807707660eba0efd4c7038b021c307860b269e09020b9c60f02ce0db40b6860b053e05cc0e281df00c208cc04180e50a33033418bc41b0b1d08ce0b3816d0c1e0db40b9860d0c1609bc0d28317153a07149d8816702da183c1b681730c1a069418b83190c1609bc53181d900ba0c6455b81b500fa08cc3c8865f13fe1462119c31900fa1aa41258233049235e218bc60f0c1609bc2fe8e831bfa35641ad8187132a255c4be899f133612a42b083170c3e53e20efc1011a86347c689854d06323bc20b9cab70c76393c73594731d26222c5e88bb5170a0cd412587910d2e5044744416d82ce05cc0438297048a07940eb8025003e05b405a80c90afe077c9ba81011a36344c9f3940500ba0d6ca6b41df804a007c08093751a4105b6305860f010e0a5c120824503ca09cc0128247156e06d403e810102da391c21180cd01ca34840808d1b1a264f9ca02805d06b64c4a0b9c16702e6077c0808d330192031c2bf80b50182183c1b68e0f26ee333a0efc1730192031c2bf80b50182059c30785bd0b620db46a581c10612077c353831926ee040468d8d211a26342c1ad82df15f11a9e2c186a683bf16f42d88173018202d406480c70afe352c0e083090b06077a54ecdfb153a355a6a5c60f02ce0db43d0937714d9)) (q (ReplayFast.packedGroup 6 0x20407e83e502e105ce3c7867a815f0264147836506a6070c0bb80af02e609fc73341738132393414383510b0e05cc1a340af81320a3c1b28353290e05dc0b381c3010239fc2a683510b0e05cc0578e1307f235420b9c099051e0d941a9860f0c1a0fcc37340af81924cb40ef860f0c1a06940b98151284a2b7c33786750f1e1dbc3448663291a0734a3f80ae82ef0404116416781320a3c1b283530386521c6ea40d787fe494a04cc1671d3a026406b816702ca16f42d892f5060605dc307836902fa3a520b3c09902020b6c0b38d2702a2055c759944d013205945098e0501ae3a1c06f8eaf0102040469383e3035e016ca33834500ca0214307860d2672060c0d482e501ca3ac403b927507660fa47558ead015e0ddc23a93630ccd059e16d8065013204040b38d3302a2055c15481bd1db90aa60808d3307c6183c30693390352039403b842f1db9059e06b82db28ce0d1404c816702a2055c1548317018e06f4a5b8e1b036e3a4406f835b00b6020404283ef02fe060c9a043ef80b60204032802d01e6086c16b81350cea1dbc33180af01be3a4218bc09901ae183ca33834502ce0f8c03280850c1a4ce40d480e500ee0fa418b842f1c350fa6032840b019a0a6c9bf431781324ce40c180d728ce0d140b382a9036e016c040831701be0d6c9a0431780ca02641f1860f0c1a4ce40d480e500ee035c2178e908553020406b9467068a026497a83170552104c6e3431780be371a0b3d2f5020234849f38d0b1a2606dc1ad816702024bd4685805b01024ce40c181cd0d1e1dbc33180af0816130c69f42db81ae026497a816502020b6c5098d271d5e3a1c1f1815102ae0c5ca269338862f18347598e051cae09e40808d2700c206bc0ef860f030606a4072807705ca0f6c75842e581be02044b384c7268e197216dc09925ea077c2de85b10612183c06b836d020218342d485bb05b634cc72e8e8b27fe383c6e483e302a20b7c06f835b1b3a074c0ab866f08d63b6c3c78b110d1211440ea8ebf098e49d476c42db8132035c97a85bd0b620c24307836d07de05941f2817685534bd46d78dbb0362037c1ad80af0cba1e3c34481cd03063754118c1bd2671074e07a813481af035c04c81d31d5e3a54032828d0462092c75b423182ca284c0808d2707c6019407581511b2a03d40ab8eb300ee0ecc70281af1d6208c420684c7055251b4016944e8553016c16b81350cde1e3ca8641d381ae019404c92f50b7a16c40e9830328da00b497d81bd1d4d074e04c80d700ca074ca36802d25f606f40b281771dba519c2c28d7c845b347c2c2854d1a85074e06b946700ca026497a82d703a603ac1f1807702a208b49ff8e771b923674140805b01ea04d433a876f0cc60f6c97a8dc900b6519c73b807f27fe0aa476c8695015d08b606b81d301d602641f1806500ee0f6c04080d7051a074c075809907c601941859477048e05440ab807705ae519c97a860d09c6161434e822d26ea0f5c10e82db03ae12e402d81b7062e1cf43578d7d046a39fa171c02f073d074e0e98098849702140de887c83a7040469f81bd2886345a0c0c1011a49035e04c80d71d5e040469380850c1e18340c0862b05160914016817f0352054474a4181810238140b28a13035e395c97a81df0b7a16c41848177030239c42a685470a9e3ae42c38eb10462103405786610efe19cc74a81af0202349c2fe815102ae365475980f5026a04dc16e82e508e649b206bc09925ea16f42d8830903a605940bb80850c1e183406b862b05160b8a06bc09925ea16f42d883090b0a280c30780d706d6092a1f1c04307c5092e0b2824b02ed035e0e980eb00c2054406b927b07c70214307860d28ad035e0e9815101d6018406b804100ee084c0758041010a4eb206bc60f0c1a06a499c81bd035605940bb92f5010a183c30680d7035205fc0798edd03be02046aa822d015e19843bf8673026a0b7c726854d1cd10c5e3328677015e04d407a8d8301c23682171c245005a05fc0d493f102a2092a16dcdcd07ea370a125c17d1d39084e29f831283bf016c02e8db683a705940bb8085020234cc2c28d430a9a347c1458245005a4bec0b3c1bd1a7d02660b39467013237b428a8deb08260de40e9946726fa379c6ec81b11bd6017c6f082811bc6037c05786610efe19cc37f865d0f1e1a241ad829b0202343c03285bd0b6237740f181df04360874181850f03aa05341d783b1090a37c20efcdeb00be0a6c0808d0f00ca078c10d815102960b5c98241d38132059ca3385850a2905b60f1829b013f019494b409982ce519c03281010c1e182c04f80991a4e3abc7438e71106e3ae42a6816d01da074c03b8043008a01049dd826b28062b7c4b041d382020f6c693416d8132059c04f883729790266307809f06da059ca338065020202646998e8b1c1e39dc667835b063201040728b89170a3b74a828edf0ae24dd45c1409982ce027c307836d03be026410981d303be0c640b680ed00ca49ea11bc1e303fd074e307836d28ce0d1474194671cd637f41ad8e7f01be10540da937d1cea017c057865d0f1e1a2411b808303a612e211bc05f1cfe183c30681a528de1d82116c40d082a3ba2109c09f013252f20bac0b50172130a04cc583013105b6021804127762b7c4c183e5131102660b3829b013e183c1b681df036a) (q (ReplayFast.packedGroup 6 0x1ec0e4818c9a5717c497187349a4f106c21d80cc9a4b13a42ab4d21888612c268fc29526d1346e02e870327664c8c68bd3b9001a0842689c081082a1afa687c01d03f1342e026935c9a0f013c0ff4a6b836606d484a406f875e29ac0374d03807a016c0698ccf03a64de43294ccf83160242603c5c903fd2e2625a81a8964300ec1dc83af15f329ac0364adf95b247241e291be95b30ee41df91c2956f06e40868178953b1284270479181221e440e74a6d81d6298e0239276944706dc16f81348e5709fc0ec872a942701349f14a03883613024ffd23f081e48ba4f1c2630c39260e25b861c92fb01fc140934892cf1b8c39a84aa92af110c255493983be093a482c063037e0332446c3670c39222e1e3806d10771944337842c906f162c30e47a385064ee23cfc0cb08791e7600c935c8f3701249ae479781ce012c3cb4799851e070c43e479784be4f8a3c3c1c30f0d1e5608281428f231954345478f85fa0be42e24787853a49fa3bfd401039d1df6160831c8ef7506c95c831c8eef03b493e4775898e073a00bd28b002d099e2c4861c84cb099c132861c8ee70b5c189477180620e6a3b7c5c70c391dae35f93448ecb070c25d4761804a07e23afc04b26b91d6e31a86c48eb301049ae426d8d761822134c26d0c3209a23aac29d06a91d3e94284fe8e9b142c1ce47478d4e16923a2c04b0e7b03a49ae473981fa06b432b8659271e198c09a81cd05ae0d641a6472f8122195c9f6806a8e5b03a49f1472b8122517411a47238c120e0635d835e86ff0e041bf85c48e334b1c36245b7a5f21882183c6610d56132217fc2ff0b6e0c1a32dc05d0cb51c462ff93d28207104c081463980be18e206bc28101ad189603f86248e1f09eca5643eb81020faa386c05f28211b2603d86c88e17493492441d3835e074a384c1af29d11bfe0d794508df3103ca6146f78c0a4cf2376c60510751bae02781f88dd317fc97e46e78bfe4b2a037c05900dd01ae02c806a80db0164036407180b201c22acc6010ab1155630085548aaf18042ab45538c02154a2a8c6010aa112be30184ae8957180c255416f80fa05ba107c05d041d08d603f8234875f017c1d7409180f602421d6c05f07590ec602f83b0842f017410b421180ba084209dc05b027504de02d81368273016c09c413580b604d211cc07f047118862ff8620863b181418e44b18c0612c2256c60309590c8e302832286431814190431f8c0a0c7a311c5ff0c45189e2ff86268dc71e1c3bd46d98f0e1d6236ac7870e551b463c386d48d9f1e1c3a6465f8f2e197a35ac7970d6918c63bf86308cdb1dfc33646bf8f1e5282314c78f0c511aee37c86f68d731be437146b78df21b3a357c6f90d711a9637c86a48d0f1be434346ab8e8e1d12354c7470e711a9e3a3872c8d471d1c391469d8e8e1c4234cc7470e151a5e3ba87648d2b1dd43ad468f8eea1c3a340c7750e1119f63ba874e8c6b1e8c31a467b8f461d7a33ac7a30ea919ce37687728cdf1bb438c46678e7a1dc2332c76f0e5d198e3b7868e8c5b1e4431646098f3e1822330c79d0c11197e3ca86088cbb1e6c304464b8f3218222d2c77d0b4918d63bb85a4802f18d400b46318c62005a316c62d002d18a6314801686870c640da8281068518ee02e8ad88a6303f402d85308c5712dc960422d835a08b230fc06528d917c630185f08bf717fca13423d810e08f204ec0830139086e032821a87e302241f8421f80ca087a10ec065043908860328220848b021c122423f810e08fa120c087048116a604392688487021c121446b8b9611aa0a1c0630285025604180948137020c04d450d8b921432238c5cb08e111b62e5846c88d3172c234446f8b9611ba03bc06100ed15d62e385fa82f702140bd4179810a05e20bfc08502fd025e1f080968ae7011493c454f81da4e5a2a3c1011a85150e0808d3a8a33040469b4515820234ca239c1011a5d10be0808d2a87ff040469043f38202347a1f7c1011a350fa60808d1687c7040468943518202342a1a3c1011a0d0d160808d02862f040468742e58202349a16dc4f3070d0aa612381f8845b01f407b818502dd085612881df8d9606863ba86b6833f192c3bf86bf295905f606d93de82ef0c9413541718342186c0cf40d780fe06d418c80d702dd059e0da81671afe07320b3c1b500ba0b7c35140d7847224e434040af8e7a1baa04bc0990b7a16c404b92f50ae5025e04b8099051e357c1ab409781320a3c2de85b1012e0c140df8353299202bc04c828f0b6216f404b8305037e0d4c196816701ae183c30681a50bfa051456f89eb056a25842b393d113d2053496a41678b6216f418280eb01060104307860d0429035e04c85b10c1e18342dc81a50b0a14ac1a885150a9a39346fe8d591cea061c28b83e5139d02be0c0809785ae0264147832d0c1e18342fe836506a602ec0e180af012e18ac9b381a5003e1e849b6815115be27ac4f494e507fe4f4204bc2d7015e0264147836506a602d405d860f0c1a059c06b804102a2068c04b40d781320a3c1b28353016a0aec0e182a1065a183c30685fd0c160694138804502a22b7c4cd80d729c9059e04c828f06ca0d4c0e187a0815f059c04c828f06ca0d4c0e180bb290e4cb40ef860f0c1a02bc3159367034a007c3d08151284a2b7c339877f0cfe05c44f18d4c82e3) (ReplayFast.packedGroup 6 0xcf404685d50fa21234779433d858a1814041808502e2046416886b71da9023626286050106021473887c7011a39bc42786610d4605c408c8eb2811b0c9c72e4079834e181403c8e710f264abc42a81690be2214a03ccead0f86069c2ea86050112020c03c8087010a159c330865f0d561e0c2f6848711ea0b141178e87218e420c7f491a3067a0cec04681871c3a103426641a78f86205c0d3882310521f14041802900360214096811d105b407c80981871f2920a62ea892f105a12342f687830e3a3aba0d3c8170f863ab405e808300560214414821b10ca069c40b8ead017a02ec042816920ba430c16f83572199219641482c50c0a021425b87c502d23aac82e90c30c120b7c73941a78f8a0c9c0d347c3862221943e1887b101a205c2ea86051d5651aa76bc2d11d7f1adc3c685ec9d5f020c042817102323adc4144eab8abe20d274dc083010e09bc134856d1d193a2624a84689ceb13ec441c67d0d9521ee3e1881b101b0c940418087056a3a6a3e4c2bf05a11f0e18888651dba3ab405e802b0f86211410d87c9125e220c43d880d0f05397604180851b5f12dc0d3c129034d24be1938e6a901b203449747c9901a1f24441887b0f0624be32f88818c02224243dd257090e21ea406c56111211f263e4880d1cea091c00d802b011e07e404180851f5a3e340c28fc4901b091c041801b0056172c2598881101a18741b1836703f236bc773808f1f520b7c7e9480d848e0224041801b005615a444881fd1007023c1f28fdc8f873ab40418087010a3b64406892f1cba1f0c4018169011e3ec272ec02b048e006c0fc80bd0056086c058801b010e44547449123044639747974e89810a021c85d80bd0056086c7d74e5d8a7601da6d7c087010a3b7c85d492f848e00ac00d81fd101a3ab476c80bd0176021c4978357224d24be123802b003607f419680bd0056086c04380851dae42ea406cead1db202f4015821b045e20341b2860510c21f84744892f0232159c0478daf0c1124be04180851d5e3972406c22f1db202f4015821b048e006c7d38ebf03fa1bac430880d0fc23aac105852d125d3e9e76c8fa69f7b159c6974fb5a506506a7d7c3651daf3b5c76f87c69f4f08bc7444ef38bda3bc63c18ee9a5d2506a773cfd9049244c2771c4e909f5242e117890a9dbf020c0438fd5030e438276ec0bd017602241ab80989db7023c7d64e899d121f8276cc083010a05c408c942b0d6e181476a4ed7a24e41b416f91149dab159c3044eb788861152759c45508862152745c20b20d5219644b88651d161f940b489109d173acc75b8ed51d1620e276ac0830056021412386eb02e13b3e11783e51d9e469a759ceb3107224440448087126e08bc1f2912a9d9f421c16f916a9d971154764c2d11d8f1adc3924ebf8106021c0428fad2176092485e4eb7864e020c04281a49d670c9c0418087010a09c430b81a49d63006c01581f890cb219437b833f127d3abe75582df201e41640c58fa69d5b02ec01481428a4314842e24eab81060214856901103163eba74ecc0704e13a6e2b5826e9d2b1a5c36f4e938d2e154a48bc917067e2152748c2711d1b006c01581fe925b24b42a94e8b8c36185c041808726293a260b4890a9d0f181471e4e5d8106021472dce5b1cb939f62ea8e7c9cb7396c81081891f913a0e36d86d29cbb39748584e7d85d217b473cc6430f1939d6014801b025939ce35c831e9ce315844304e6f909e123442c4e6b8106021425a81a49cd3062c0c28fbc9ccf4b343254e639b1a114a72fc61b06e1397680a818b1f69396e0c281871f2d393e0c48fd09c9b0a4c0f5821c9c970a347194e4794aa0e3451e4e41a5d20b5271ec561045e1e4c9f7831c83e707c40f985c49c7301fc13b8a369c67078c10e4e298e5a0ca49ae4e21882a0de428b83b09c3b03f46f84e1b81ce095c9f14e13837605e2707c28b047d13fe27484fe9c1b0e441c588c49c130fe41fa8f9895f32be41d64e05a88212b20b7c1b301fa05ba363c24902fa1b1c0484e038d5619826ffc087052a03326fec299043537ee07a80fd1f1137e62b593e29be718b43244df180b6537a6f7c0530a1607fa6f4c0cb0172087400f80769bcf06e408681429bcb06bc9c881389bc706ec14a834c9bbb039c9f146f3a5561bca6eacdd506e137661fa84c89baf0cb41b54dd58f32138a6e6c20b22dd372627384fa9b8f110423f84549b7f11046df4dc389ce4ca26e0c6ab0f5536fe23f85fb08aa1c7c3d34dbb894636e625a84dc9b6f12cc30e4db3896611a26d7c687031d36ae36787629b5315a430e4da78b8e3686194856b0c390e862ff865c872f0e5c01083a09b3b014c1d04d998b7218726cac2bf0d6e0b3a6c6c6a30cc1362e08e84589b0f15746924d838e3a1d2c27c859f08a535fe19983208aab15843c9867b0aa935f615f833505d1155e32e86970aad35e66b484549aef01f403f8d329ae31d042644d6d8b9e35a63518d658f1617b26b0d2cd0e69357e2e785ec9ab70a541a94d5789ea13cc0194d55856253da6a8c12908d5353608e818e9a971abc128492d8d2e1972481c9030abe24b2481c92d0c0201f4040807f0cc21e4c354867b0aae167c25889029a8705540d14d3f8c1216442f64d3b8d1e1cda69bc2b50b1d34ce16083229a4b020403f8d249a5f51a42f6418d80fa)))) (q (q (ReplayFast.packedGroup 6 0x42d421e8f1ca22b1f8c0e488b09e3b10ac1638061222a3c747bd511580c210ac868c1551ead42d6868911502aa42d288ac42b222a0efc85d912285bb1bfc16e82d0a263139c27c512b850a4f0a891d115077e0ee4868842b058e019401291311262448c8b5912b2327142c683516ba446160c914513180ca00942968d072257203c893d12122c2088c2c6913aa2470efc1d980c50166019428b843d232544561638f1d08560b1c0329233231a16348e482232179438621e9232a1a310ac1d980c50166434421e904ca1a310ac1d983b91d5e433682390cd1db240c2866c50b206142f640790bba54617ca85ac42b0766031405990b5087a410285ac06300c205841d982c7094e11941d9842b1d5e42b68f590838772478a83fc22323611d3601380190e993b7e03291730b1a3b7a836c50b1db11e76059879c9f733ee485a81891f993ee60c581851f71410e2d1859708f136a62e48da8a01f173c310426384c60aea78ec491090a23da781c2c7094d3c0619992ec9df3116c2534ef7818603041b183549be724847818ef5030e3c02490c9211df2062478e49218316061477b48578aca1402283c50707350b1e42b89210bf20b1c24f83b300c2009c00c8df320863d526f9c3b300c2009c00c83bd076a403a3d9c3b30bf201840138019093e23a4299853912360e741d385a59e5e3d52163c921210641fc29f88bb0bc2127c45c8441118617e485687b310ae0194031806100ae009c00c87fb0a6614e483688c5073a082c27391731e7a41ec72991710752037409885a500760b1c6f9806ca10714fc03189210bf217d40328305057a230c24f88b9117642b4366806300c2420c168406f802a001c03750ad80c6018435190879b8e420e08c8158a0ff1294425506d894a231a831c44125bd417619282b506e1410e1de83c30a720e748ef5021835e1afa80ac06300c20562807d00f1ea53c2678483bd0786410a784c0611e160ed47844f2f877a0f0c8ef4ee78ada1872490cfd5124200640128eb322c9248677392db0a7e248442b8061004e006429c8f2f07760f1c1e0839b1ed1403e29c839c9fd311d48354b2186ea2c82490c53f12413f66032911a9243215c49080651186131c877806500c622ec23a90629243019403083bb078e3d0242bcfe9061e24847738857018a02cc29f843d00ca018c0308f4320fe403c8c54fa780ca447a773c805202a12143ff48579dce14cc42b84851fb13b9e299853f1f4d2486490853f1dcd407e44182ce9dcf019400c80250a7207fc8908019004a14e40ff85331dce018479c91610446407a773c807003200940ff8ee722b5407e00c80250b1a14e40ff913a90af215c105891a9e5f212c2998f2ea02b14fc3fd501380c601847c08f1b08ea3de2808c33522fd3fa60308fd51eb624847ea8fe8a01f0efc23a88ba9fd3018c8fe91ef21260efc23a853f11753f66477885104161ffa7eac0c5018213027e9c217266a04ea490c5f9018a030403284c122f6248406080c5098217e48fc858323de145c8ff49218bf2031406084a5093e130401380190a6614e446388dd12420e741c791e69fa30cd4373835d1f931aec3d64fc58c3a3ebe25b83989f5b3b1ca154fa9844644ba7d3c84b1e5f082c4634ee78ffe0e9c3fd4edf80c23d5476ec22323653b6600c802503fd3b562ee874725bd3ace29c81fe9d5f0314059843c9d5b031401386449d3b122424387fb086a2012739c6151d39152e3268701077a152c1d64e7184f2196a31cc639042139be1ba83b70759397614382109c3b12dc2344e0385324c2a6d7c0b9016e15fa48bc1b301fa04ea485c27f042d23d608881428d63039403b4673846a1ac4339857a91130e54027850c90f7197434b855090cb1a5c39b48618cf61b1242cc027003250dc1cd485580c601840ad485380ca087401580cc9053158c414484f91060b42422c5a105a520fe1c784fe906b16542cb8eca906312d426f4829871a13e2411c5970bdd206e2a893210c41205e34e87508ff31974347840885c7007417147e1866a0d7a04ec04d01391f4632592ab059d1f1e24f85748f87020c042817080f31f0c03c88451d5a02f400d802b04361fe43e3820b111214b40fe9071108a02f405d82df06ae44f23e3c81b0112020c00d8087005645a47f09175049245b488b858d03fa142c8bb833d87ea45c203cc7c3067a1f1c03c87d1094615d441a80bf017a02ec2f188310afe0d5c41f8571067e47723e8c7c3125e02f405d80870fa21f8411783570fd60cfc8ce47d18f8602fc05d80850fa205a426190d08fa31f0c48b890b017a02ec0438357233901e63e3892f00f21f0c41c87e5011e1f4411789368fa3020c0438fe88f8f1f1c19387c3017a02ec1ab836a8f8f0cf43e180bf017a02ec04284bb06ae43448ed833f122e05a43f5433d90aa020c042833d0f8e0c9c6d787d08fab380c26547d1909e110c9388860867b05a440b8e710c0a214c93785f0834f128c2ba40798f86069c03c833d0fa21f543e347d9802e074a3eac85502d2020c042808f1f651f4675687c3034e17542b386050c12197c35b8783285617b408c847d02b90cf6497833d10b113362d2808d8d46114a03cc1a70106021403c808d099a0c9c6d744cd834e01e43ec8605099a1e4c95787e10faa1f161f29250899b15843f0408d811a) (q (ReplayFast.packedGroup 6 0x3b7c21e51ada71e03d40e982050c611dce3b98d02a15b186c30a806108e61d848e49134a06f110476a4f27850e09fc8d64263818602cc1314edf85ba42b476f806108e604640318f2702b6136481b4f27803200946038e369dbf0b74213811900c6018476f8b891e4e056c23e849909461f3c3e987e30ba617b43c4868107160f2276fc42905ba036401c868d27da01ac345865500c211cc30c86150c36471466782471dbe472491dc7611fb33f6489a476180321d828e4c0c30166223415d51c580ca3f940be858d1fe142b6262842901b2073c793c0c10306008c16e8f271e8305e47dc4f2783061e7278bc0b30032096c04a462d80fe0764316442980c20ecc85691c51eea10a47bb83c11ed2138c3fec027003212cc1cc442985ba42b48e2849900c210a479347b58032009413281f8885301847ba80e100c63c5c0d780f500ca3d041d9802700320e647b488d90a5a015c214838b0f6a23743fe820904164e228e2d0ad00c234b423982dd02320ecc06280270032215426c8499073240dc7b48efd0c8a0ff47b951938b7e11ba856c061018a030425d8f78a13712142448f29858e2472792c0611e4a3ca41da8f269e870ed47a14f4f9dfe0ed477d4f4d9e9a0ed47a74f1980c6018478a83b51e3123661d988d8a0ff0b7c37f477f8efe01aa4f1c0c3016622344f182ba9e3b0ecc8d388589e13030401192fa9e0b1adc16a4ef7804e006474ec463073138362e985ec9a2707242684ad981b6088c13c86bf1be2191c002806a90b30ecc757480b877a47da283c3c723d50d8e76683c31d750b761d98f051e1238348e282dd077a0ee41df850706c616342714507a0fe489c26a922286c73c2470684e31c1a471416e8363077e0ee403280630a0e441c8f2909b230a2b6406c81af0dfe088c13c93c305ae3bdc90247f583b2196a283cf051c1a471416e83bf004a141c8c9913a8a0f3c1470691c505ba0efc03280250a0e464c89045079c1a471416e82230a0d1fbe44185008a0f0efc1d9802700320e6c2c1852d0a16201c28b916686c70ecc1dc83bf0fde141c1b147efa4923b0a283c10104cd0d8e1df83b9077a04041d9802700323b8491185070c390b767828f091c1a47141d982dd06c60f141e3925324310d8e1d992330786494c90d434d84fe4f1a16ed1c51c1a0d3488580d900ca463478e82dd243600ec1b1806b0446163456f436380c6428488581af01b201948c680c50182015c01386470c9a198c0ea83590b1a472413c86ff06b60b5c90487552476344c322922c85bb3834031834d214247148858065231a109c1c483c90e0e4ba42c682dd23910d36706806300c205848e283c51e123c1470690ad09aa0ecc012925d06c60d348c988591fb214e44078e9d0ffd0d3606180c100ca018c881909723021bfc16f82d7069a48021b1c10100ca018c3f79103212e460475d86ff05be099c1b192008fdf162408080c3004a49248c9903704ce4a3c7ec8327047e1fd43f787c1011e202c1178feaa4bb16340128adf232644d27ecc2231fb142b61d99239078a42b490e5253a0fe138a8e2cf091e0a383492991c4a06f02cc00c9036a4a7031406084c2a49b4bac3e443cb8d020f2a924c0270032172c2e4839ca38b0ecc0308f811ef20edc7b790ad89ba41fe013801908ce0e62706cf091e0a018483f8e0d09ae05547ad4e0d9e0a3c2483f90ad1c1a055424c83b500c23d4c870c3b31e154346062806500c2009c3228097812e1452706cf0520fe018486848d99c1a0e3446c50ada0fe4924782507f9e123c1483f83b907860e2485684d721c142b60aa90aca0ff3c2478283b320fe135c0aa84991e163cbc8f14ebf9d7e50aa893d103077a4412870c15523dd41fe1d9849920fd43362c691c4a0ff3c2c0aa91e69e17009c00c83989e133c747848f0b21c2246a785cf1d1e0a3c24785907f00c243342968ed91e61433678581551e0941fe1d98027003241fc232852d073941fe1dc83bd00ca20140aa90ad22e2163483f4f0b9e123c747828f0b077a0efc89390cc9e17031406080611e1613047c050e1874e23a2866c3b9077a019491191850b1a48a456c4f09a49a3c14870847d1e123c74163891d00ca018c0aa8f2f215a45cc84790f911d216342e991b30bda433437f524d9e0a4384924c06102aa3d52870c06121c23c2c7bb50e19e120ecc06280b31e16486c1e190e09e133c74163891d1e123c12893c065004a464c8938804a47f165c1684f0b9e3a0b1c785891ca19b1e0c97487c8a0af0b7c9034f099e123c2e24488e89e130ecc06280b3087a009c00c839908ca01840128f772326456c1e391589e0b0ecc01380191e0a3c2c8268f090736142c8174f0b80c23c14827806323ba3c2a81bce2904cd3c2e78e8f0500c23c2c03290370b1a48a481d4f059e0a0ecc82b8eaf219948a61118804a19b0ee41de90cca0af0ecc78283b9077e0ef482b9229208e414c24c874d206148a6031806123bb135c0ad5057a0ae412c8d3c0270032467624c839883b707740ed8634a16b17b431a87809e0b018478780630766056c85a84d709323c34784874d1e0942d60308fd51e1d3c761d980c501660184262842b216a3c7421e8f0c8e031c049d9928b2772002c09b4f1d898a3c728b5c6cb16e2089a06bc1d901ad448e274855d09f53c761d980c50166) (ReplayFast.packedGroup 6 0x1ecc15483a3230641b47d343a387660ee41de87b500ae1ee41d181010cd244e23dcc1af01b203d40be822304f2191c9f69379264e1c241d383a51a2d0e8e0d780d907660ee41de87b5020203d402b906d0cd247040be822304f2191c9f687af27724de41d2870885530ee41de87db055241b47ff42a9877a0ee403282a920da460a154c18b00f6036401c83b300ae006401287b900d60e8c3388655055202421d1c1af01b200e407a81d30e12081c10283a3074a3aa23edc7db077a031406084c120151f6e1de8fa70bf20ecc1dc83bd0f6a04043dc817d227220dc2c5836723921dce12387728f73062c6b247b387720ef4893906d21c91e7616e816724761b1c3a683b90766009c00c879d1d3a449a3cec6c707663bdc363923b0bf20ecc3ce84b7094d1e76363923b02ce0ee41de85f908fa0b74059801926ba3ffc0c587db21761f8a3a6c3bd07720ecc3a687fd09a648923a6c49907660ee41de87b502021e743d9874d21c21ee476c91528f73030c05988370a5a0aec19487b9023a1f4c1d387dc8f7323441d388dc8f671ed408087b30e9b47043a691388f6b492476047b386ce20da3cec499077a0ee41d9879d00ca088c7d3874d23051e7606d803900d6191c24c83bd0772019402b879d20da1ebc3ff9183220a0e9413c90208f3b43841de83b922a51dfe22685c48e73062c0c28fbe8d8f0b7408c88548d8316d42e183088cdb150c30e464fa33a10f2214d1ff23ea15348d242ab871e120490d416788520b740b382ab21ea193c336825f21c519b6059801927c519a62c589e28c9f00e47e680d10c9e19a432b8091048e1d8487146698c9e018c83380f500720ecc336812121c6113c3a6858d22060f0c884464f8182008c0c18f4085570b740b384290182008c33481831e820b7421481670cd2060c03290ef02fa193c36182790446036c059801905560252334c06320ce03d403290ef02fa19243358039076604842278f0b0716440a0b3c2dd085200e41d9806500c63b7c3ce81670cd202a40d781b1211e41f484f908907860f1c215817d0446425c85086470c9217e4993866b1e16113c090801101f2083c73e8499123919a621482dd01b200e41d9806500c619a48c5909f238e03d40be82230c8e1dfc9bc84c50e12426c6b292328cd310a416e80d900720ecc0328063078610ac0e7868d27da19b40358fd90d8205f483e866923011b0603191bf211219a63a680f5089e04820b3d23b0d8210ac21483c70786059c3ce86c705ba036401c83b300ae009c00c882b01ea06bc3348365039e1a34336938f0242074c22782d707320c4c90d84a30f6519a6363816708521b041e187b505ba0ecc41580f50f3a00e408c80c30e720d643dc844f096e04840d48669279e4de4511914c8f730ecc16e84290f3a1b041e18edf0d8e059c3da882b01ea1ce41ac81af01b2018423980c30166015c0138019057615ac2c2839906c6480490f861d050a0b7c20884b5271210ac3dc47b580c211cc1d98065004e006472c87b5230120ae030847300c6009c00c8dc5212e1ed67d788368e73036401c81af25a2073416f868d240219b48a68121089e1d32360c79d1dbe10a416e806500c647ac8c5909f01ea1b041ac836520ae4b42360c6c11e1243620b3c79d1dbe10a416e80d902320194031806102b2056c41587b52316427c86c86c106b20d940b392068d8300e4031909f00ca462c06c80c3018202cc8ac82bb04be4e4c1239005235602443608739240d1ed63da92289acb06bc07a80d900721924326866b0cc604840e7844f098a3c0a3cecedf05ba060c0c2879d21b220ae01180c102f11e7616e818b030602cc03180190f3a4d747d5479d83060b740c580b300ca00643ce935d1fc91e760d782dd0306008c21483c310560f1c0c586c701b2018423983b30f3a3ff46b390071dee20dc7f88d6504464f0c7098ff89acb008c13c82851c2646f2415c183016600648e246c79dbe10a416e83b30166006430d86c709c620ac8308183030a42b41e18d65238b4d747dc50ada00a421486c50619dbe186c36384e3098a10a416e80d90072018c3da9061213e42b40d7877ea0c310a416e86c71dbe186c27187b51056131406c80390766018c1e18d65215a01ac3268663039e06bc0d69060a15b0c9c19480c3016642b26b2c027003242148ce8ffc90573b7c30d86c709c60b7408c80c10046022c0c587b525f605c23e0c333288d1ed623e849909461f3c3e987e30882174c23c86a71ac91b1e76f842905ba00e408c923b0d8e1ed4045818b105605c48e2842b00ca462c3e0915904461d8412e91c68f6b3b7c91d86c705ba04643da81711f724014914c42b0fb51ed630d86150c3210a403084730f6a456421588051fb2223413146c78852019484286c7200a3f94215925324523fc2929c61b0c2a18640308473018602cc44682bb04ba3f6a91dc2dd23bb046480a46c785ba062c842882b085200e40608023238a10ac0bc80652316030c059802506520c9c11f91ab0d8e0aec8e346c78316036401c86c6a38b06bc06c80c301661e443ed877f048e0c9c856c2bb247520ae16e8063211e427c7d5842b105542160608023032e05e2415c6190186018c012818b0fb60ca411f882b210a09248564edf9dbe06bc03190a305ba018408c91dd10b13b7e1d980c50166))) (q (ReplayFast.packedGroup 6 0x1432790c78527491b8e37187629e3f197c3c193a49bcb016c6f245578c02155a78ec30b05fd1bde19986f69e33123423f88f69e2f173c9334f15823a3c523e5c1670f953c5622c8ec705a922e60b388b89e17122c246847f18753c265de857117853c0e77584c71c313bde300855d1ded3bfe22a8efb8b460b4277bc4e90aad3b7e2ff85cf1a5d3b661898ea29d13121c697479181a61e42739c1c1028525f60da897c8f7703743dd4e298c2239ca2a5c0dd0a95040e06e8102900b1574402462d80ba18b241fc55d107d37e60748df8999f00f46674e25888a12c2312c2810c491c3e06f870e87d7104c1f5470d85061c32364c0370d91380e2598e8883fb014c0fe47b3837a1eca6fac1bd02f137b62ae84fe9bd706fc7014de1866a1b9a3aac1c30ea9377e0748e2883a7016c0e94d2580fa02046f68deb00fe3784a338ddf1c4a37d42dc85b11a493abe0bf802f2672032432281bb01313ab60608061018a130c3d047cf837a1f3a3b0c5230ec13aae2b38eaa9103181444046b180821ac274ec1bd02f516a614985a89cfb032c3224d4b8a2e01ba419c59f096120be01886448d67156c03e808100f601fc417883304a21acc95784af121120be2ad807b00fe18043048d4b105d397679a8223226d349628b852b120520be2ad807d010215ac2b4882f1a4a1d9c35484af104d393e094846e906715ac4194e138bfe180c48a48f3810223cc92889089ba3078c10d4da18bb218826b2c5651b91345e146822093c71d2c3504921805a00740ff490b83c6087a474c0db00dd23662e1830491af4cbc03648598f2a058a31cc0e9013501be0378638906f108c3b2482b83b2242a403c04f025920161c884fe8e731ce472790b88fff12cc23547fd8bba174c2ec8cfa8fbb03bc27047db823a36fa397c0370e5d1f3e08a92fa8f770f1c263842c8eb303943ac47b992be0e444ad41fd84aa142c0f281fc84c7173c131472f81a21cba3dad11b044644d23d9c41f097d1ec625a8da08f3b1e745f2848318191e7623f848717d91dce193836a8ec316cc2d585b90b7e07b43a6c28d0439025602680948d8f01f407e81b31d511a462b184f889b3136446b848711a11366246848311d10e9615f926c85bb158c933417d8a2e39720b3c6c7074a05f40b383b3018a02cc16e8389077210f478c42dd874a018c030817d02ce0b7478a806102fa018c8368f1085bb018c1de885905ba41b483a43a582fa059c1d284d90772135c031909d20da41e2335c22304f24dc2327c64700d51366031806102fa0e9426b8f1a874b0ecc0b3817d234e0b760318f1907720ef484c42a9876a3df2133c44308a5098e970862082fb1b1c13183b3004e00648ce81670d8e05f413182670766009c00c842b11d20e9c48d852d0735099e1d9864f076601847be91a71fa9098e75686c702fa098c16e80b30032099c71483b3018a02cc030843d09ae12641548f6e874706bc06f8df085533c24154436783f21432154c11900c224840b8838b0f9d099e91d86c702fa098c1d980c5016610f415484d90932099c03085c911b234a2154c0c30182374404c426382fa059c03083a304c601ec03e8f4f210a3c841da8f1e84c70e8c0b3817d055201841318f4d04f23c9406f81af05ba03d402b83670d223dac1d28375007e18b21d2c0611e963cdc12c87608747059c0be82a900c2098c7a6827924763c9406f81af05ba03d402b86911ed60dd401f83a50cd60e8c1b381cd0c5a060c0c58f4b1e9e3c5c79b466b80c201fc03e87b11e963c841858d1f06d90e96154827901be030c030802506b63d8c1d2807f048a3d2a1d2c0611ed600fc0d780f500ae0d9c33583a5071604821b3c67106ce51e2348c16702fa0aa403082631e9a09e479280df035e0b7407a80b300320ed4215869106b20d6c7af874d039e060c0c5935d1e9d1a4613c80df035e018402b802503aa1a3434883a3271e1b0c03f8a23055a3d247af824704791d360d780f500c2015c34683a3271e01fc03e81d31e923c7c334c2d71bc50e960308023030606147098f2087471a34344938f0d7e0d9e1d2813684c705f4363923b02ce0b742c68f250bf20e8c2c590d100c2185430d836704c647243b98f4e8747059c030817d05ba48ec2c685850cd2105c1548f25035e03d400c83a31ed603843a6807f00f63d2470d8efa8e9b0a1c06180c100c2015c9c482d705be3d7c2bec36506a90e8e0b3806102fa48ec363858d0b0a19a415485f91e4a434415083b51a6a20dc2be852d0e9a059c1da817d0d8e11f40308f7d09a60e8c85e88048e9b018400c807f00f63d2c70d8efe87470b740b3817d00ae0e8c1c689248cd33dfc1da8f708afb059c0be82dd24761b1c2c682a90bf23c9403082a100ae145c3dd880712620e8c7b5842b1236134c7b743a3850e145c20b8375007e46b43b6857d274a1e245b88228855301940308f431e7d05f61d182a902ce0ee436383b300ca05f432790ec82fb0aa42c682a90d8e3c740be464f818a02cc01380190c9d05f61d1816707720b74363923b01ea43cc2fc817d0446191c9bc880f1446511c40843a38552059c1dc82dd0d8e0ecc06280b300ae0e8c3dc843d004e006426b8499073243321d1c2a902ce0ee436383b31d5e126436384d700ca43848c342a982ce0ef41dc82dd0d8e48ec032874d0f3a) (q (ReplayFast.packedGroup 6 0x47229e0c7ef059d4efe21984c2a77b175c65a53bb816e02d41aa515fa25a457c2a69166a76f1284a1b53af9d8e099a9d6c43309c512b625687928fe317643f88620969717642ed8b4a9c0b17642228e050c414b2e22192caa75717fc6ca53a3a5520dc2929c55d24a5407e80f84fa8fe31fc423d47ed8b9e1fb2932c6011b293b8e2ae8ee29a57121c695509f8aca157457946afa13e1aba85ac5d521693b8e2f692651dc54e863938780a48f176c2f08ca89a771d4c3529246880b34ec202539f8bb2111470292bea6e702249b952f3896e4bca9cec16503451a6634c8750a5e74bcc2da9396a73711fc8a65263854a498a1c0c3810bf54e666f092bba57646f29cbc129093e11aa558c57115611abe274855284a3215c12886af0ea54e56301860115b5278e4f18228a723180c3008cc89d2719742748e9290cb082c28e455190ca154227fc45720c213fa620c60318814e361f2840495cf157c57352218716488c91083f9200134ae2e98d2aa717032421e44ada55e12b29c3c48b258a4a729c1c38b0856122c9c0d2c504cd4dfe016803108994df61528fd0a6f70e2c94e5377880213229bac44307ca122c1c5842b08a610143478720a6d3165469753678baa51aa565c5670abe2b2a63ecc7f190231f47f8526fa4de4d629b1c01f00620e629b0c6030c023302995c5951cc5335e3008cd69a7f34fc35b932b059d208e304865f0d6e1e0c411535f8e664d6499ec55f26794d6622184ac95c3157c2b38ae098fb157c63e482390460b3a10ac215059d4d5e301860118e54d3e2ea85d116754d366408491185d318e15f85d505cd2f966318be4a4af0a941ae4f0b9986110c63f4c6389222f52611cc631e16308c9a64c6398c6495c9a74c6398c631fc2448c26a69f31242408ca6a69b31ac2428c2ca423173c2ea85d116dd440690884c722014d2e301860119a94d261f28d7096ab180c3008b549a7f1e3469f532b8b3a165c697412182424cac0e74af58abe159c57a5325896e4c929a3c487092230f26b8cd7124a14d1602d939aa687157c2b38af2a68312dc094849d08e14cfe09481a8a67b159c56d5337890e098a992c49f2649335e2ff860319ad4a263019288a6431bc41b0419183924c840c852cf88fe4b3a999c37d07e14cbe93387830b424f7280fc597203d4cb62b18660a653158c6095225a44a48d41dc8f7ca64f139c16e5325825211c2990c6850d0e4aac304859d05a14c5e243849118714c564ee856512c14c3619a85fa908b4aac422530b81ce163a984c55f28d5393e25b8e4ea60b15742748f16a5fb17442e98cb6a5cb01441cd4abd957a122456852e38aba15844af52e1893a317a96ec1c90fc14b6e029804f08dd0d9e2b483669a6f4aac8de44198ad24fa41f88419084234dc1b352d18abe48fa966c56b1a6d4b0e2af92c2a597111463552c3a43e4c8494a483f871e20fc046c08d0ea14ae62208c9ea563122c1c78452a54711f427052978ba234ba94ac5710bae1882944c4431cc546b630091aca16b0afc85a527f8722360a7a7cf4f27d149f62418ca8a4f7180431e5277a5560b5293ac4351539402e2408441201549b627385d124cd49ae15f85df0c693d2627585711e9141f683e8c789f7f1aac35386a30bb211047df47258e4a371a92bc483091e30ca866d0cd24ad49a615f94549ceb39d48de525d857e494e92986cb059d494e274867d09f549262e885eea47f1804a354f1f8abe180478f4f059e0a182291dc65d0d2e487a914c483091a328a1b3c03100420d9a90fc4eb0ae215428e4c4e90c021d3a6cacd950c112b9e2b1856715cd471e08c8834870b159c76f4367870a0df41b351c58a1a14ec1cc51c1823a20d28dfc167109546f615f82ce8e4707243914eff87221a423cec79d17e520d641a8efe9ff30cd47fc51ad8abe18f28d5c37d251219127a7c4191e9d469e2ff85cf233b158ca355187823a49328a9c6cd0d6e1a8c304859b08ad41e62208e6699bf41e466f514d87224a6a89bc3910ac6398a1c1c3830c894416300855f0cbd0e061c087aca1e70c4c0ac50efa19a4e92876c60121c313a42ae90d1a50a13ea866c2bf289542f614e858e90f71804274855d10f532762438c9ca1733f342f650ad81920d52850d2e509951b7636e85cf25c5427e3b186cf09fd32962488489194942760b388cea137059c466489d82ce227284cd2b106453a262e98e889cfb00b40178e7d0489415e06380c920ad425e14a81bb06a535c63998d70a11f03b403b50858ae2331a42ec85d0bd941f62438c64a0f311fc657506d8b460b3a833c5db066a188a3bed2b90ef91b8e30084eb0bae1b8a830c6a30ea120ce3c98557255e20ca82bc82f04893c8679087a6a043120c2478c388eb70afc3ad87c89dff17b43c192e90e3a3bfa805cec708a93ffea2585f29ff34af43e44ff18bfe3c7a7f2c32d25853f6632f864b0f064aac91f85ee9fab07240c84d8d9b1a115a791c5f91e45308e243849118453f3672087829f7f114c23c83b509913ebe08e89d09f570cb4a234fa79b061e0a7bfc05303fd3dc601081fe9e9f10842c7485990b205827a6c025018609127a5d2a10be534ce69992b928351b8e37185588fdb1fb42f64f49874e146a2acc4eb0ae215627a1c38f25393d0606180329e6b11f42ba47258e4a1adc3e44f2583ee) (ReplayFast.packedGroup 6 0x79c23e86b109c61cb46dc8049086611f426187f98382056a0f3c545047614b42b481e70a1a13d412187f91452325462f8af1071644a2514caf51a7d1fe666b84e514524d0c55187f9180a2f7c5c38c1917da2fe422182c11da91fe63fc871083cf151402581f90062079a551c7fd277928a61c28aa28ff350c41998d432806398a35ac301042b053c18441e781ee151429686b10ad2172402581f9005a079c35a804b03f200b422682148d6b12d49e681810a862de4189421580961cb40fc808b0c1e07a42e686b5159e1fe42f68cfd17a62bc42b082c104291fe63c1878125d21c9ca0d8bcd174a2e6c8318bae8d6b17fc35a937517be30745c38c1917da2fe416084eb206d1ad635a8aa914521fe43104a298f4a1e9c97486d528362eb45e5906317311ad69d28aa3288e098c3c18781066615bc35a87270b1e0a8451482530ac22eac5e4906317412f6614c821c977f0a742bf4af19bba2bda554d43b159918be2ed8d7c8c4f1cb49f184bf81ce507207bc5450a5a2aa407b8bd919ae4f642e78fbd15e103de2968545155203dc2b4852d0a8a189c55440f781ce0aec1478c230196031c25f84a7177e03da313c6270b1e03a421e92f7019603241a98c23094e18ba313c56f1846335c5df93430f26496c3134aa98a8a14b49a68cd715522bd431e92629fff0ccc1af4b85a4ae1bcca0d462fa222484c1ad91ce81ef4f84199921281af03dc06b4545847614b435885690b92091c1948b850a8a12d49e685b90a1a0fc412d825f2842145404c83f307fe151c1a7862f04ee153416b83ef08e6076438693cb0469350e96592b897a34b2c95c8c74970b0ca411d852d0d6215a42e484f30a1a2e142a293cd030216ec25a802f06262de427193a9070d2de62d88d43029e4cec97d8309018e38ca2a2cc230a891c668de87191af9151629685448ff34afc199940c8a8b022c2a287f905824f823fcc7f9177e2de23fcc59719ae34bc1608bd08a8b335c3fc8b791ffe0b3c36286b724b61824313940d06661df42fd854519712e162b484f30476143412f8f4f17094dd62f982630f064ba4a0d9410970b170c1c34b79a7b24e943c192e928362de45bb8b7f16fa4dd45c247f9a7ae4ffc7ff87f8a87f0bf40ac423b8a5a08eaa1dcbed17463244117877ca867179ca0485c4a82f157c6494a298f061e3435a86bb04a615845ee9465172d28661998afa940b285c514832f14751ab650c86ad14093c2678494169f533cc47d49116a4c737746108a8b24c63362a18cbed06662e8aa16d3e3285302dc05a8352a83b36bc2c74ddd99fa08bc5e9423b809a08ec6ee941ca84f129c0b154258932138a551caa304c5508e9088d2ea8130b24a0453d180ca030c9e85421a1fe1872a0ec23b252e15a4a0e858ea52f01343964ab195822b8c2458acc95472ac43e08aa29f8b07040b04aa3954615c45524af195522bc45588bbf15e615c45774ab195622aca578c5ff04c62bcc577862715c64d0c27585d71f8a206a554caa915ee2bc457a8605252d507611d804d281f36bc9f153a1862604fc0ad4acf95ee2b3c5618ad715e217b422093a125bd08ee285823aa8130b2c01952f7883610f250cc335067e28628dcc29b043943fe97b80988c4f188431385d717960ccc60c4ad980ba2b627e2c7ab0d56496c26483f70f251fe667e8c5f26961fe211dd3330475356e8bd8f5b2372424c37f90fe89a310ac268423b865215a42e4823b04d6356c25b81290c3a026410181a29ab70ca42b4823b04d60ac402686b10b920e64018821d012e4f342538c230972459211dc04d065215a42e4823b019603246ad82449e9b0ccc95f942f064108ee7a68093009a1ac4041941d096e04a411d846b0932013404982571f8a15a4a0c4bbfa74a098ca23878b06661aac5df940f099108ee094925508b608eca0480cc97a3157c5e8541d84ae01347e28093065215a42e483990062091414a8099279a506621e858ea82f098ca239413067e5042a09cb1d0ae22c6aa08cb850ae22e0a784d3a5288e1e04199833524b62c2494a8b06977f3c245df540f8bfe173ca2383331a5e10ac2af8b96a81b2f3c2b88bca8ff3157c21587f8a6eb157c9ba4fc5865215a47e2858504d53f162b485c9052e0a7c12280c90842356e0188d5b01323f129fdc8e308fe23e29fcc44525bd4f669ec8c0ca69b4fec9fc934ca7ff3ffc9ff540982c60c4ca03c14102b5500e5d1838b17314ffe62f838b19294ff60a9817097cb317c66c8c95270633b257fc333066a2bfa5eccbd917be2fb42458c0c97b32f94247848d17b14fee62f8c95091633b29fcc48f091a312a9fac48f17190b36166837ea7e72de419f8b10a7e30cd41998b0aa7c32e8c5db8bc127062e6259fcb57167e2cc49c18b60a7bf1b443d3410b896a1dba084c109021617125a5c5cf16951df6a0d83330ef94f6e16082bf16052c368de8b0c9de33bc49d252bba576419a9eccc0517da4e0c5ef53d79ffe33b29eac2cf0d6e1e3497e53d394ee082c67253d180c603041a982fea5fb17bc9d292fc996f174465b53cd896a1872790cf21201d4f1e0df93c5894e056a810c019004e01841cf83de986331742448cba95732ae4247848315752ae65628489157130ae8108c2b091231a25f1cbd509122f8a612cc25091e120c6184c2598c2122461253c3871e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e5a667c0d3199d069e2f2830f034d2be602d93888e03016c3804709878600ec036454b8a960ef494587090026001457c4cb79e0a09361268e4126412f8e2648dc1257d2f6e95493a30c32163a1ccc051073105be9a9816e971312643ff4af5851e42f2551c1c90995218609f83048e5f03949f1466d97b615c45ee40bd817a3d0206bc5cf1545024e04980d7065219b425b933e8dc70cbc0f3466d8a5a035c19480930ad21724336826f04e607943718b8915e91b8e25a80d7012615a4194866d04e607dc1378e4d048e060c2538c230972473c8cb900d0e5e3e0403b854f283919b606b8329012615a42e48be30dc621845c4857301ae0ca42b4866c8dc712d45f180930b1a129c61184b90dc52f8e285856901ae024c1948503055a1f02336c5c9094e308c3364b89a79a2e240d286eb02464cec5ebc0c9170b4fa404c4af5a7262bd2397c2230e5d2de627a82ac95eb09bc12280b701960a5ca0c48618ad209c4139850d056213d412247fd8ffa32da3e0c27104e60ac412243458252126426e81710f9e11aa06bc52d01ad09b61998b7881af035c1a2934304da21821a2c3450cf72bd433d946925f9093e117824e868b035c1a28b850f812bde5f18483091e2f5a3e0c7c11a1d0d165c28344954f1744975493989321372430cc2115ee2a2c5e98af1054a24e4a0d426d84da2a9a2aac22f283621842a9426d84da17fc60e8c19170e3014117857107ca1552687cf1f15490d1678f8ab2824f0ffc093834495630b045584ce5874e32f259fc6051f6919ee3018605177109b62ff826d0bfe2f3c5db83e50cf509b6136833324ae0b0459f4b858ace3fc233dcb850ac21e4c325867b2556487c64fd41b17952e165438bcf06662e12553caa7156a2bbc5798be58666175c2b88b798c463ba43d24b3f944e2a1c1998e86961b0ccc92b42ad8ad20ab2315c0890c552b3e89d8fdf049244b2558c333063d1baea3a81a481ef032c07b462d816a4e2a114c2a50451150e063931a81ef02e415d40d7812615a419380d7096a06940d480f70402529a06bc327012615a42e480d7096e18742a18569096e03da1b3c3670c89049e98e812704920fca07bc5c9064e18742dc862d01ee14322a1c2b526a20db21a3c1e5048503de19381a5035208ec37540d781ae024c07b83270ad20ad413781f50a8503de61180f683a302dc065941881ef0c9c049852d03a20dac19680f683a30c2c0e8834717c92aa61178d32942700b468746e3a01a489c20192428d7b088c8e7468b993e0f9465c462d9d5a06940d480850476041c1008051013218ae1be80328c4f4cf47f8423587e213cc1be850c81af15a40498327033a14b411a836b065a335c07b934d0c5a18ac06b40f78c4e1a2c5708edf19d22f0407b8ae28d17335ca2380d6846b308c11a462d95c23fc45588ce9178203de7858ce5198608bc16080f68c5712345658ff0846b024c11a8569064e0674313ccd715ea18f45f24235861608d21bbcbbf053a4faa156c01f0062471211ac56901260c9c0ce852d03a308d40e882ad1dbe059456591c702e108d611a8376855b07449d28edf0f064d7c56541d18bfe035c9f0833f167d067615a827281ef0f94371409381ee0c9c35885690b92024c25b861d07d203dc2e48569064e024c25b861d258216ec25b81930a1611ba06bd343055a4f8438885970bae38f467b409381ee0c9c2b48183012614b40e884b5033a066406b804d073200c43138569252e12fc50940d78ad214b4358850d09e613d431380d7284d189e15a854584d6150e1b6844b852a091206bc3f10d62090c06b83650a86163c074843d0196112a2a1cbbf053a112e064842986160d5a06bc36d0b0a1d8406b93c4868f2bd466b9422855b2b742a28acc846b2b8476f40d7829e308c896912122be40cc85f80d7229d07462b483270d6217241f4861c812703dc19386b10ad2060c2e4947d012612d49e6850b07c606041f9852d055a064c18b81ad07c613140258359061605540e8890b09c61a2c1f785830e5a4ea49e4827f03b2151c12385150337153411a409381ee0c9c35885690b92024c0ce861d030205546118542812714b407b83270d62066c04982b506da0d1c82e830b278e0d5a1bbcc7f1892330c5e0838b275e506a1a3c0cb053a10f4966419b8ad2066a156d47d00960c9c1ac85690b921874217818107e60d1c01f842903f2091c15a841907fe026428a82771c2e0ddc1f781a327ce4cec15680f30c5a1af2214c327034608ee018802d25f64cec06481b98c8a02620cdc04b0c4d03de07b84b7047615a4094846f033616fc286419b809617240cd80f7096e08ec23785bb04ca1cb426f817527c5066e07b823b033610a40dc85c31c9d10a625b85690b92366428641b981ee12dc11d8083009606e40fa8429032611bc225925501824bea0dcc04b01ee08ec0fc802d03c610a425b86b103264bec2378471037606e42da821502b110a607b862b033703dc25b823b0a5a15a40cd832908de11c42da85bf0b861124225850d0096503c554942d009607e40f1947d09721ac410a81590602050c064864523b610a45788c5f233e3d1c1dc91a088534fc42148c1c9553012ca16847d0be61e0c974804b03f2078c10a83011e1228a6a0d8b0c842b08541894545a7062b020f3d2bd059d03de2a280f7096a) (ReplayFast.packedGroup 6 0xb1c059890d018a0304260815f088a176416385ff023204a41798863057e1f24362925b255e18d431092510a9224ca0afc06302be424a179c2c7018a030426082dd06164454179911082bf47f423a91ee8167176416e8119090e42e2013c027016611f403180610bee0582013c0b3004e0b740af848711460cc416e80b302be121c23e806300c21f4c0ad81c91e8e23e408c8ff911de179c42843318166057c2da847d1aa213620afc0b3004e16d416e833102be4452198c0b305e723dc06280c100c6130483484752219057e0af88f6841b3f247ff415f88fa354448e40b3841a02cc16382dd0b9a24f42ff815f099e238422084790e521b5438e865f0e864ddc94d42c3893a426a0afc0270166083419882c72136127410682c70166009c0af80c50182130416183a90bce24c41d582d700ca018c8408331127a1ef416e806111c20bcc196833706720bfc0aa90f12072072c08d8af885e736fc8bf811905e605621d4c93d01860304032886306aa4042161c20d058e02cc49e802702be0b7426788e105864e6443142c3888217fc3de85cd00ae0b5c2f389310752145c28986210fe21e943d5871d0ef21aac6e380ff0586132c08f87d8899f009c05982c7041a426c24e8331818a030426082c7127a0b740af85b500ca018c7459239232e429c4708e870f561aac5518d510fc50836059816f858e23da0afc2c7116102ce16e80270b9a031406085ed0f02496c059815f0bce13040b788a9116a4a54455416f85ae17342f6878d0d7601940318061099e05bc1af835d0542356c179917f1ece1bfc84a416f8b9a17b43c586ab15460d8416b87810e4e244c2228d2b08f606cc298820d0ce20cc40b744cf8b9a17b41b085e705ae1e0492d87ed06720cdc1068901252a241a106c5ed0f161aac3c087270f061ccc2228d2b24a2132423d807d081a4d120afc15f041a219c3f68333108108362e685eb004e018c030820c86c31e3435d878b0d56072c26780e306c1111e07a844708f5057e05982dd004e17340318061108e227415f815f114212749778ed682bf17ac2f687830e3a018c030815f1b8d02ce01380b30b9a17ac031806110a2083615f8ed702bf046487940b38bce23e447782630ae223c2013d0a1018a030426082dd02be17ac1ac85cd00c2015c0118019004e02cc25383b30d7a17a4106850f0bda1e2c35581dd0fda098c19f83d30d8e1edc71e88d08d8f0d642e6904b10e507762f6878b0d561e0439387830e661c7402b88f911c6244c4088dc70882377430192510be2132408f90b508f611e407081af06f2104c0b2903303ba081c36346bd804e17341858f1d065a1fb447c8d691e1502ce0318061016608341858160841b219c426908710a102ce0308f8100ca465c84591fd0fda484c1b286bd1021009e06280c1098216d4059806500c6018402b80270046006485588bd076612748cb90a71f0248e46a8864526ba05e4920900d21be02041bc8413006e03440d9806d0c8e1bec9bc86bf075e083429848bd818a030426082dd0bd61734032806300c242740b385ed04c61fb445e87830f021e2c144832d088a34ac39987270d563c74535925108f611e426485e91096143c16f81031e8942ae47c90ab093a059c45d50ab80ca465c91c8ed511de179c428908b0fd942860af82dd090e124445d8f470a6a23ba6a8c4b71aa1422e0328063232e0b7c85350878bd617a428783590b9a17b4825c4410f061e043c5871d24b61c9c3558fbf1b8e4a6c976900f08f21324265811d06ea06c420b80e1039a4d941d74f1d80ca018c78e503782d217c27c2c0611ef2145c7c2503380ca01847a290c500da06149b74fbd823a1f2207fc0ff01ea11527a3c1671176173429d932711d93d06160831e9e53158c7444f0f893a3c2e16e806300c2421c4714f09858a0b9a774c56f04c53b5628b82629d5b018c16f90929bb3047408f892581b20734a00806c82bf057c49288f711c2110416e891d0f7a0d642e680c501820194030805700460064260893d121a3a2c25383b307b20f4c6ec92bf0c420a2471e87410e861c7439986d51b8e4d64255847b08f2047c0d984131d0e3d148ca80dd261d376622087a50f561c7439986ab08a637642554e8b888201940318061232e429c91c8e870f4a1eac38e86ab1f7e114c26488cd0712109c1ef4e878b9a4afc31082df0a2e218c2f389309c7b0a2426484cb082203840d882d90d7e198c32381cd030604740968f0f0e12412a492c5f50bca0304030831110b1057e163816700ca018c47b88cd1d0e057c83d917308ea12748bc415f9d0e059c466806500c6018424e815f023238f4745886305fe24f419689249d170b7c3e486c524b61b9c49e4e3d901e059c71e88cc9d0f203c0b388cd11ee00640128e3d0a6a14ec49881ff1d0e082c18588629d0f019488d8475093a4482727c475224138f671e886300ca018c00c80250a6a14ec49881ff1d1538f606280c100ca018c03085e7126213048408f1b2146145c11190ab0b0a422a492c5cd0e22158c29d89249bbb12348504dc1a0ce4f7c94f4d9980ca45ea6bec605058218d248dcf3d0a2e3d5216ec2dd1e512466162832f05cd230e2ae874b1b910b760b388c30a7624646be891b09ce174416e4d7d82ce14d44614d43a326143248ec4d911c211fc48e4d0f896e)) (q (ReplayFast.packedGroup 6 0x46445e84510c26172430a85c70352022c40b848d195e158c2049287098e33fa40bc119117a114430a86130352022c46b847d0c2617242e38817195e123ca1b8c34902f11f430984e3084e10262b18409102e140246bc5c90b8e328c65388d18ac60af2467c5a1059d22f62e485c70b9631ac45e8c648ebb190c3ae48bd857a157463448ab8b9201140ff81e503f6185430886b10ae609ba451c5650579228623e8f031c22131c77248658b92171c43289de9133139c3a7489381ba1c22431c5c910c5221e2ae91c890ef171c2e58c6b023a271a439c9d9023a31fa433c0cd037a1f9a432c5c90b9626cc24689d490c704744e044378c2610dc271485b88ea3b4a191c2c1045e0c8a42ac5df10c921460838df4909b172c19489828ef70b043bd48479b064b9a3b8c01f0ee1210619f85d5106639e49d2483384163c22408c1e31a0d203e2e992a490131264238412181ea06bc09047f3896a05e23f8c6170c3609ba397c0410e5d1cb6025872c837306e41be80988fc70144234473fa536110495647298fc61ca439f47e78c2a184c0d147e383161cfa3f0cc1b17060cfc58d47db882e352a3ecc29704891f4e2ef820b12311efe30088328f7b3f243f047b78f6e06240c28fca8f6f3edc0c590b28eeb1dd47cd47a99f4240740c390288ef3405c0c390228eeb40940c390188e7f3f1c0c28fb28e53062485740918a9a232a01bc03701210eae1d5846508c2354238cc0fd026d1c1e975942a8d8f07a468346bd864e06920f9c1f3047d07ae0f5809e8ce316341b7465b8a4617122f4c1b120bd15267578316892711d424944f1806e01b226cc5d50ba62c921d5c3ab099f12cc24c816309ba056c235830b0993070447a44798966509222ac01d08a90c7e162831e88ef0bec17a836e88ab00bc1cd42cd806200bc16643ab8966126497f84e2875303843ba437b9242050a1b0d10124250ce60f5829304350cc668d83af002b003c00a865a85d71d84725850c858f0df494042159926126467541778ad605da00bc2eb042a016c00b42c38536088215ec2bd0b26407a15ed32f0bdd098e22084831ada115210ac2e705d606dc09b420786960dba102c6950f510776185836e83b70c94a5341d38bb61c620e5c27911d1071e2b18cf282bf021c04182690fe504ce20784751cdd04c607680610386202207fc10d1be9031626b92f681671c743834057a8563b1c6e34027804e02cc02b80ff026211f416e8e0d0f064ba4062813328362262099c47d1c1a1e0492d81670bd601942fd8263065a15bc0af8359066608542e0852b110d031609980b300ae03fc098847d018a03042608155038e3ba40e541c7826211f416e81670f7e219c46788110616127445a88e31c1a1e0c38e8dc7023611043c586ab0f021c9c3c48b710ba60d846ee84c908f611e40e3840f15f2082415182248397059c032806300c2098c0e5908121e23d140b790388397018c28b8f85221a428c827816f81b2074c01c88d68267009c059805701fe11f416e8e0d0f02496c0b385d3018a03042608063057e04cc2ff85fb261a098c2b7815f02de0b7c28b90a282df0194031918f2102144423b863482bf174c23e80652096057c463852b09e2139446488c50aba499a0afc49d0a6a2372099c2d70166015c07f813108fa059c2f588cf093a0c4c0b385d306b2031406084c103ba0b72098c47d1c1a1e0492d87830e3a059c06280c1098204cc098815e826711f470687830e3a059c06280c1098204cc0afcf0f119d04ce706878124b6059c03280630bf647bc8bd832d1daa0bfc42d8535109504c603283310bf503fe059805702ce22ec47c847d1dbe158c29d88ec80af05bc05980c50182130416e806500c6015c08c8155058e24f407f886305fe0cb42fd8dbf11261e9447086db02523d043f18169121903fe0aa811908fa0af449e81db1b7e081c16f8d9880af02cc06280c109820b7480a82c708fa0194031806100ae24f43de909b093a23840af8207026206bc45881cb273222c484d849d11c211042ec87bd08fa203c09985fb17c61e943d387ad0e3a1b5435d835d054603fc23c840f15f104ce4588333112504c610387bd02ce0194030805706b20c2c431880f026604c416f8f451bb240e2098c131057e11043ed8dbf023e0812103c4410bb20194031806108f61fc478d908121461ca420b851701b21c74590929a840b04cc4928f791e8a04cc2ec85ff05be081c10285fb17c61e94070840f0ef20dec754415f9e5a40ac878910d20d200e408d815e857b0b0c47041db89961d0438e91dd1b8d057e23b85d90bfe132c3a0873f0e3a496c0ed929b0bf60dd400b8a228167215401380b306720cdc47c815f02320b74032806302521f9c1d4893d0ba63b5c70682bd057e1e3443386bb06160c247f288b48753059c29f88ce82bf0b74243815e867302cc47c811905ba4fec4718dc70d461e2c47c8e0d02bf0b1c49e40b38232031406084c105ba0194031802300320094059812d0306057c80982c7123a465c853816722220ce483f91cf22ca07e4123825f0d92403219cc7ed1b7e23820afc0b30232057c468433780c601840b0415f85ba0b1c78c883511ed02ce16380b302be23da198cead22f5057e0af88510b9e0bce08c924c82bf057ca23887706660c2c451415f80ca018c7d582fe8167) (q (ReplayFast.packedGroup 6 0x34ac25383d514d501ce15a85c700020b5c189890c80030f4c123863b056234240008d051a060b8a000c5a70b5e18ec15a83d305622e0c0398155060634242c68d350002019409182b71a5a103c07e800107a60ac42b5861504e234042c68d3500e6019429a8657038604f420f83f91a6103f60d780e10b96020c12b85ad03263474686807f01fa2be41418d410f0e34f2158c001056201cc0ab8e2a8caf184c2e385cb09be129a158c045056118ee03983d3029a195a039c58d0c26138c386863b00023a8c4318073056238aa31dc63b02c11c3600083d30b92171c15a831305ea1c340ad88111a291c360a885c7056a000418982f5048e1c346a4825f1c851c360a882b50b8e0c4c17a858d0c26171c2e584e3184601cc67f82b18b9208da000c3d3000234641588e611ca205440a58d891b6a022c23a8e588563055c728400187a60004158863b0caf053c691463b80c60ad41e98b83028204f420585c70b96091c69c863b1846341c1d98d3501c2131c2168d230e2a051c32a8d05199e0b8e680825f1a290ac600081450296364400082b5028a053431d814b07a60ac41718ea28c77018c30984e309ba10cc0e0813c85c7184c30a82a1048e38ac9e782550352357473680d30316333c01e872b10ca195ca05863b13c6448a000c2470e1a219c00082e302ae36f4681815302ae3642171c1571ab90006433870d02460ad41238d4f0b1a00045a682e31ace37146818d9a85c703846a587170e2a4e3c32a82e3027306bc23a81388003172c0a88043025a060c6ae8dbd1d323a7c0d784c700021e426a7c5a70b5e34ac6a481510609219e38683d30b4e16bc15a8247170634246968d01060a06bc0698d031a0a055469c8475027219e433788671a97103c26383bb085935266b98dcf1a06368a5a6cd6f1b3e340c6e54a6b88063a5a386c25f04ae0f4c2c6858514d624343868d14921b097c715470d94da24342e485ab0b4e171c2958541169a35241ee8cff0e1935266848d1d1a6a34140d7807f01c21044635c0f515f11c3602e8e7b1da23b846e7807f0e1a103c07081af263d2d360a8815507bd29ae2c2825f07a6350435883dd1dde38ac0a88cfe921b09fc1438e8090bf01fc48646c9884219122d6c04902590f4e15882b507a603640688df7279e353a1e9c58d0b5a0f4c1d98b1b1d820ef475d43d38b5a16342e485cb05620ad41e98e3f1d824f3c12a8053169a0e7a1e9c5ad0246172c12383d310be29ac7038d630d92060c0c588071b2d29ae12a8b4d0b92172c4bec053073d217e2e58df71c6a354c3648183031636143ddc05102590f4e2d685c90b96097c71a804d07a60df41cf43d38b5a097c71a804d04ae388c03f8df700b2048c30985c90b9638ec2068a6b00da001401c8d85025a064c0c18ddb12fa0e5c0d68e31276e0f4c42f82831c9220dc72243d3881a19bc3dd83d31c8529ae20685c90b96194433787bb1c860f4c1cb45ad8b1a16b412f8e3f14d60fd471d4a6b84be540c72245ad856a0ac42c685ad14d635bc6a98255169a35d494083f51ad529ae091824714d60f0c1dc8ecc94d729ac2018e3e94d7172c36481830316201c2018d9e8b5b37dc70893cf0806353a171cd7b199e352209ec5c90c2a0adc2b58d551d7a020c74841238b92171c15a82a11242048c09e8105020e16b418982d71b62376c298928b0c9a21dc2e485cb05c629aa2d6c5c9124238aa09ec58d1a9616bc2d6813d022e171c0de8c6b0c26172c26f84a7056200b46a585af0b5a04f408b81bb0b4e0ad42e3812300ce056418983090a6a08726a5c5c9124231ac01180291aaa352c017801d0b9638fc722841f073e38ec1fa8e349a97171c2e584310866129a635cc6b0b9224847214d2b8b8e3b62635c123056a31aa683c5c70b9610c42198c22911703744454c6b80ce11f42e489210b8e4e8471541238b92248400e8023005200b415b82b1056a048c03b858d0b0a14d41ee821d18d635542058e2b0b92248407985c7062605440a582d719fe3b847688dcf1dde398470a8517050e03840d7890315f133fe67f8db108ea38da67fc08b1b0931ae2e489210b4e16bc2e385ad027a38ac189815118d60c2263fc4751ba531ae0dd8116983737147688d9b10b6022a091c12310cf163469a4123856e048c4334b838b8e0c4c6914123824600bc00e85c90b960e7c9ae8d2908063402433c5c9056e007401780230052172c1588d3d073e34a41fa84031a62340420f886726b909c67268e4b04e12d3601880211c512c6e2e485cb072d29ae06e87091c69288e6f8870100260eb250cc4431ac212aa4efc333066a2c0a089c11302f126ce19a8a1893072d045d2832f17dd24f65d78b4d065e2fea499c1691c0924c618782fe924b03ac48ec04700ed246625a93b69227047495b47a9845e02240418087010a023c7f68fb107ca05a444847398e721ea224ac495286d1ef63de8de08aa30f942af8551095524361408af8920f4ba48de47759f721dd2480d07105be445a47cc187039d23de9d983ae91e302ec26042d3a2d60b4a477cfcd274923b62ae925c91d315b41ca8f2491c709c4073935c91c318543088087010609bc03c48dda7ba168427e48d781b601b245ed4cb055d21de71f858d1c4d218e2e385cb1845205e2ea8409a5d646f2045c8bd011621dc46888628117) (ReplayFast.packedGroup 6 0x4c411f80cd02663e3c0868f89013e00bc1cf8fa50a2e1f847c98a6b01de3bd47c58f9f035a040c6ad439f847e04440878d471a8a0e7c2bf462585e23e5211fc23f1f2e04cc7c786251f3635043f08f93290e3e52312cf9b0c4a3e7c0998f8f0df23e446a081d902fa145c34f87050cae3e8c1bc8d31883e3e72683c1391f3e341c7c546f9805a091232bc40b075e1be41dd86571de908fe11f8d31047e04440878d471a8a0e7c6a74d5d8826356e3228f9c9aab4a047ce4d4f8afe08fa20ec023005204c40678139019a10747cf423f804600a4098823f1a93033c09c80cd1f3e189620d8fa2847f3e940868f89036a04cc7c7805d005a09147c881d9047e18941238a131f1908fe03e809f279219e4a3c4133921a00b410d409f847e09d4016821b047e027c7d282890265027e11f8275005a027a11fc275004600a401681311f1e09e413f8f931f2235246aa823e9a933e3c1438d419f4a34c62118fa28cf3105c7cd463b836e016c09c86791a62191c9f686fb26f204d40098f9b081e1be4216850f0c7534c609c8d2b80da348e1de8f9a8cf306dc0048005026a3e3433c8e4b0e0a143c68ec6f91f3534662088289277123de7cb81b11f15235e7cc8f9b06ea103c02f8089076604e4098841f0b0a3e947c588d700c203ac53595091d7a0a3c7c78f911f2e145c0d888f70859235e2c28fa51f363e6477a88d70a1e145c7c78d119c963e3246bc40f02722c82328c03b06ea105c1db850f075e1c14328858d11ae3e4a686c3b52769066e141819a8e031c041d64d09826209d413e8a6b1f25340e991882a99ff199c7c9413981c23e2a098cf9b1a0604e47cf840f02623e3c0d58f8b01c23e8c0e181bd1f2e3e246fd828505be33fa682c3d31de904e609c8ef5169b153c7c641398272340c0988f8f1a0a088c5a64d0582623e3c0d5912b01b62d32680c64700e12f3606f8f8a8267219c7cb413182623e1c1e98bcc826304cc0988bcc8267031c11085271f36031c10d801f016a2f3403b83391f2201fc0d58fa5082e0a0c1d98f8b07ba0f6c7d08f9f08ea038451141318266149c7d28f9b05ae3e2c6828f9f02623e5c6808d0781be2d32682c0e11a0204e67cb81c31f4504ce05a80c7043a088400f82d700ee3e2c1ee8a6307b63e847cc8f9b1f3e04e494681329a073e1c0e08fa2979b3e2c5e68f8c9a0306ac14484171f4606f47c48dfb19ff01f457c4bcd9dea036406381e31c663e6c28785271f4a105c5908def1f31161e2c38f928c9f1afc003864e8e1b1c3477a41bf837e050a5e3c27b05123e4c7d280ef083a542210bcd4b1f1504c614c8f8b160e04c47d14011836e016c16f800d27724fdca058011042d0036005800d1fa52e0e14c87291f1d245e13a828d051e3e3c7cb81d905be085c99a8916815f0d6c35f8689146e02bc16b82f506863e1c7c48af9027a03cc51742fb835e06c47c382fb1f2d2e0626281d496ff0d943aa4b4d8b1a3e4a583c01b011202c47ce807707b63e7c13b8f9a94d7018407580cc94670ef41df8f9f09ae3e82517c18302f1278e0d8827b0d7d10b603f8281277102b60568a2f029e3e52056c14d13c63e7c0568f971f36105c216829d1f4928be0b182f11f2e02b47cf89e3881e3e6a056cf8b0282018c7d080ad016202dc07780ed1f263bd40b1835b05ea0c2c1878f8f044628e45178487091228cc92f8a2a815b050403182d71f420f4c77a816305ea3e3c7cd80a3015a102c1df8413082e3e747d28089019a0a5c1488f911f260764111820f841e4d6c038476d9f2a0bd47c742778eda09dc7c9476d94da3822333c5851f4909de13b81af07a63e1a13bc1eb00be020420680e10d7e1c4c38680e11a963e820f5c27504ee09e413e8f911f1e07ac7d24657829a3e82216c42d1f45038e3948f8f03c6038c3b693b30cce105c02f86570a1e39347198f91053238e47cb81b71f0e087c486c2f51f29195e32b86f88ce70a0c339486785de3e523fac07f0fe9219616b882d9f22378c7c44811a9a63e8a3f0c2231f1a3bd4395c7290a9e3e7a394c517082e038c3498ef51f2a055c7d08f8b1a960eec38b93b30cae0eba38acfa10e1b055c7ca469381c60a1c11183bd0fb510b6209840f1f3a3e7c044813086e7038c2078373075e4ecc38b842d098a1ecc337cf890cb306b47c5437386e64a0232bc3791f3a0dd47cc82c71f4518ee7268f908b5b3e54292c14b029e3bd41df8fa08a433e2c0d68de71f110f4e0a58f948753145c1ba841707610e7e292852086f70dec7b683bd24450dee1da83b91ef50b8e394882c85631f845e6832f16dd0ab65b48c15065e2f1a12bc25716320cfc5c04257866a0ccc58241ef8fc20cd41998b06839b2c5c19f8b7e832738fc71a84031aa504f606c81cc8247382482340fd81fa41441fe8f9e81fb100c1fa8f9c807b00c40f782ad073d00061e980011a2200f400080fd02ae052c6c08e151b5a022c23a8e0a81fb0004700407399fe390a01ec00102a23802000c3d30246171c2e582b500020b5c1898b83007a010c0a2812d02a636f40c18d2b035e163474f80e107521a4c3378d4b1d3100f62c682b50b8e000416b83131b22091c0398d5d199e1964331818b07a62e0c2e48e9f007a36f40a68d2b1c560ea40d5837a807b333c32c8663031600f42e383130b9606bc3c883a9098a)))) (q (q (ReplayFast.packedGroup 6 0x3bd409c80591f2a0d947cb88f705be04ee216940b105504ce7cd8f9f013e3bd47d1840f027204441638b211f3104567cd8111022a185c30d813b0b0a16347d28f9f02663e3c13885350a5a04f404f8ef5027252a49d9871707ea3e641cb8463042e3e82099c24708163e3412a8f9103b204ca09dc1110b0a3e942c68f9f01ee05f47c7813b1f1905f604f8ef5050e3e541b28f8b1f2e06c4081813d9f3a107c7d1413ba92a392a08acd471a8a04ec07b858b022904ee2c58d471a8a187412e8f8c826719cc7d1854d1a6104564468f94822316147d281111f1e145c7cd41118a1e3442079c1ed043902be13e93b8813f3e6c0578f9303d60f4c7c38b4d1f3e3e2c09c8715001f103c0d783bb08ea027c0078a22813f0eec04f40af9f162c1c0578fa501e63e52057cb4d1f3e3e2c09880af1f3609dc7ce40f39f162c1c0798a6d169a3e7c7c58f9b04ee3e8c46b8f9c81e729b47cc83d31f0e055c7d080f308ea3e6a079cb4d1f3e3e841e08f8b098e104409c83d31f0e06bc61984e11f3609dc1ba87011f3a107c68440af88420a44535409f835e11d4380405b9f363e3c3948d4080533e540148f93051a0bec06c82d700ca0bd404f8f871f3e016c42f8dfb04963e8a02dc0ef0262102c02d950880530a0403f82fb01b20b5c0328059002204c47ca8f8d015e078c079811500da04447cc8053005104560328011006a00ec7cc80298c5600a2079c35b01e504461dc8f9a81e7004409886470c9a1b943318343015704f45178f8881473e5404fc2d705ea0bbc7c3863b1f2d008e14d852710a500567c58ef5002a008c2c3401580b604c400a829110f9016e04480299f3a104c7cd4023814602ac09880651f1e1bfc83f822302ce0b5c7cb80710eaa19341ac866303aa131401140159f163bd47c980150262349c011c40b0981005614d829d1f1e41fc7cb4011805e3e6c008840b1ab900467c58011002a3e9411f8fa30662016c0888f87013e03cc0d78df0802b3e8c008833100b604cc7c48f9b02223e1c04f80f3004600a409880151f26092c7cf8f8b035e152c77a8a6b083e3e740408df0802b3e6c08a8f8f0a2e3e8c008833100b604447c3809f0fc2067c00a401180b604547c78f9b02223e1c04f813b02fa3e9428b80111f2e0a3c14a8f931f221f845c1834d1f3e1a7c3828e2107523e741f68f988277032c02d81151f1e3e8c7cd81111f0e03cc0508139179a3e7c7c9823905220a2c09d8fa51f2219dc28b8d0282fb016c08a8f8f02223e1c04f80f3053a0a5c7cb8f91036e0b7c750405b9f463e6c0888f87026211d47d0805b02720cc47cf80cb2921016e0888f87033e04547c78f9b083a3e5c02d828f052a0a747c98f911f4a01fc0ec85170fc239c202dc39f02223e1c08a8f8f07623e5416b841d1f2e3e6c23a8fa100b6027c09893b927da149411e8319044605f211ec1151f1e04cc7c481111f0e016c04f802d0fea3e4411e8de31f1a4e4c123835926263e4a292c20b074e01c4386441d82223e1c08a8f8f05be0ec60888f87013e03cc1cf8af8822b3e8c08a82931f2201fc04f828d1f262f340888f8700b60a647cb81b70d7e1a2406581311f160d6c0db8b81097504560998f89022a00bc00e8023005200b46a38d45043608742919432873f3e8c01780811aa90cc601180290262033c09c80cd08363e7a11fc02f01021b247ce40159a3600541d841339f4600a40998f93047e008c09883310cad05f60ab8ef4826705f47d281331f1e04447c381b300fa3e6c04f80f3004600a40988291083a0cc406680ef1f3e103c7ca8af91f460b5c16f8b7f1f2d0cc60be8d40847f2f340be8fa502663e3c0888f871f3600bc065829d1f2e0b7c6ae852482fb04cc7c781111f0e06cc7cd809f0a2e105c0be83311f262f341cf85291dea0b7c11f8f96866305f40658f9b02663e3c28b81111f0e04c4145828f1f223e5c48b82df08ea14a47d18fa1027252447cf417d86623e6c20b81331f1e04447c381b300fa016c04f8a37264615f47c987e1073e05f43278ef48afb04447c381331f1e14a47ca82df1f2e1964098857c8a5314a47cd46599f36105c0888f87036601f404f80f305ae2be4198c023005204c46a44133805a0cc40998bcd0e9a3e4a099c3310cb200b409985248cb33e6c01180290262102c20b8fa51f460a6c32bc17501990cc6683852706623e6c7d28529882e14960888f8700fa06cc079809f15f10cc6016813105ae086c06584c31f450c662be8f92847f0a3c14a8f931f222f3411187f4847304447c38023005204c43cc80ef1f2e542416f8f8e833f06bc7c5413385ae087a088cf9b026604447d282911f260a6c7c78239053a3e5c5e6809f1f2a052c77a852500e2067c7c5423984463412088c239026604447c9828d1f1e01740868f89047e01f404f867928f20f4c77a80d91f1508e60868f89026604447c9828f1f2e0a2c7c88319051a3e3c0ec80cb013e00bc9e482390a9a356a088c3311f1e00b408781111a8e35147ca82f5043e14a432d433186621f847cd439f8e563e32198c67900ba2f3411f8133021a3e2403e809f146e1b0c99183311f2e1c3c7c54331852a3e440ec817d1f3508fe086866e82673e6c1cf8fa50cae00a40118131047e033406781331f1e04347c4809f0a2e105c32c85ad0661195e7cd80290046) (q (ReplayFast.packedGroup 6 0xbee2e48ee685ef139c2b1928510510bb62598938852f172c6db406f80de48ca038c32500e10a4e27192ff02b50a46047926104a50a2e2b3865e850701fca0f42819426201a13bc6b71df509c61818305053203ca12ac4e71dfd092e96482e6847f1a84113423d8db2215211cc65d0c1219f435b88cf09f5086e19985fa843307ec0ff856b2905085e1ea8396842311042e98d78841f06bc0e741fd85824f020f6c55d278507ae1249124833f391c0cf838b1489067e1c88e4683370cbc19f8be082fb0fd41fd830682d7069402481a2827b0164335413b872213fa09cc8330eba2152099c5531d2a0c72098c5630abe33d208ac0490e7904460888115093e32f208ac111022a127c9704115822a0444259847d0262127c215934919b104c624f8cec822b044424f8cfc822304442598ceb08fa127462e8cbb0856203a088ccd70abe11f431e410395fe2c4a078c56715b9028e05182d481c7157474940af999a421466440ad8b32499a055c3290345028e44184fc813f186c1b540918b6a170c1814071856a0da2037c37b07863dda02dc55f07ca10143e24029823a3eb422c40238ada143200ac60324dd00462e085b30601002e06f80ae80130c9c1b64007837605c2002c3130bf2056a001c003000a3e3c13c828719fd001600180230162027c77a8131000a3e5c13d8bc71f263e7c051806e8007000c7cd80291f0e027c20784171f3e3e9400a8fa2800700440018f8f000b219c9818f8c8007001401180cf00123e4c0058359117a001401180cf013e3bd4035805b0006001a005c005002200a47c3800b033e001a02dc029033e3e1a003c0091f2600140148f870046033c04f8ef500b21afc9dc937115b2191ca05800700e208441d38f9a801700a47c38023019e027c77a807f00fa02947c88f890cd24cc2004c005002200a47c38023019e027c77a8f8b035e4cc47ca82d706ca002403f807d105900260148f8700463e2c0d780ef1f3e033c04f8ef500b21afc3238d2300e1001600880291f0e008c067809f1dea01641118f931f1a3e5407783651f3e3e2c0d7800b0d7e4ee432393b300b600240028af904163472005c0291f0e3e2c0d7807f00fa2194005405b8046033c04f8d2b1de900460148f870046033c04f8ef500b23e5c0db80111f2603bc7cf80911f1e0b7c02d8f8c80df0c547c640118022027c77a80ab044601bc7c681e31f1d02ae01180cf013e3bd40148f871f2e06dc048912b1f1d02460088f8d03c6008c05b821a80df008c05b809f1dea088c10d8f8e80233e5c0378f8f002202047ce807f1f22008c05c8d471a8a39347ca85230bce0bb41c185c480230b5c0148f87036e008c067809f1dea016435f93b90d124e3c04880291f0e06dc011809f1dea00440988f9f01de3e2c7c9853106b602aa048c09f0046109c078809f01463bd2037c2d700523e1c7cb81b70046033c04f8ef500b244ac1118f8d1f2603bc7cf805b80161afc57c8647000a34aa005c02301de3e7c0148f87019e027c77a807f00163e4409a81fd25163e6432687088053004409881430eda016c7cd8023013e01bc01480f080df016c7c98279013e3bd41118f9b002204c40a180ad0046033c2d6806e80b70044098814300b618947cb405b9f3600440988143015a0b5c02d8f8f0122145c33340918046033c04f8ef51f1a3e2c0d8805916423e640fe813b1f21016e0088131121a050a011c0231f3500a628b80288047016c7cf80230053160c7d24023813e3bd401180291f1e016c7cf827904462f3409887db077e20447d0405b804600a47c78279013e3bd41118bcd02621a4c02d83bd081e3e940488f91010e0a5c06680631f0e067c3d780e2812300a47c7809f1dea008c1118279081e2f341de806f0a1e1a4c7d2805b01222efc7cb40e380b2038a048c0291f1e076403f840f013e3bd41de802304f2088c5e680590122038e35f8d008123027c77a83bd004600a47c7827904462f3410781b7022900a60118bcd013e3bd402c809104ea0a6c1498fa51f2201fc0818f9f08223e6c1de8f8d03c6038c014850f0af615347d18f9d1bde0dcc6868f9882073e6c08180298052242c7c64029813e3bd404882931f220a647cb80291f15040e048829b1f4a0a4c7c8807f05323e5c13a8023043204447ce83ed1f320dd408141119f4a3e4403f83790207143c20b8bcd013e3bd402c8f8d1f2a37bc7cc83b90ca20ebc7d093b3029e4ee40db8f86812301940118bcd013e3bd402c81311a8e35140488f9f26d63e740408f9b08260de42c18f8d1f2a3e947198e171ba20bd417682f704fa143c2918f971f0e17140db93b927660ebc1d983bf07723e8c7d08f99146617e477c40918046027c77a81311f36024428785271f4a09f47c68f951c2e374417a8f971f0e06dc7d181031f3a107c9b940919c663e32011cf930b1a3e7c0998f9d00463e4470481fd1f19008e7cd8111013e3bd47cf81331f3a52a438193230122008c7c7827f105604e4081811585ae14847c340239f36044404f8ef51f3e04cc7ce94a90dfa52e408a8131004654247d28085050615341f58f89020605ac448409182663e747cd809f1dea3e7c1de8115026204f47c7828d10a6008ca84853501223e9209ec111013e3bd4a5486fd2792076413f81030b0a3e9447b819b051e525a09cc40f013e) (ReplayFast.packedGroup 6 0x121c52948ed92fe07245c848d984d617a413747e38fc611aa46bc1c301990a462b3829090c30b2c43046f3a8361bcca3248cf861612841a148c986960332463c441023a3b2a462c8a9117b22f446488c5118d23362b18608919322f462985d5004a4672407c80f185d231e5c99305172d231619f9446917b2ccc45dcef115f522760128d2e868724bc1a18db88da322744d0419b8da22c3c368819b16ed1b46368832f13662cca458c22f116122e64768c54916b111441948b187ca11140b49099096122a66288563173200947da484d8ac62132453c85308d5219643288a707f20fd47f948a7a3c2100c7fa48659fee47cc1fe91e28f9f12dc235847108920e6c02681a88f5f0b341cd434590ca0c12198cabd090e2aea0b3c4b7068a0cc409484990f5e138c26e804d0f9e059a44ec9ab0906268a444c5d328d521f6073809a8e5735941528d3a80330064395471980321c62292c0190a4915ee00c857a8a430064290434380320d0a436c0191aad219e00c8bda90cb0064a04485f8032349a3c3c0190f0d1e6600c8798819b00640664033803200ca429c01924a921362af8c4e8ce71594339484b88fe398a423c6392616026a24ed3691cc502361c8849d0b26165404686908aa7154c973483389ce0afc935943c905b128c271482b891a34fa414c32506e111be1ca888908dd203e2418c3c8ff730b41c88c50804f3bfc830914c804b1804620401980320094188802685bb3cfc28b8f68804f009416e80268fb70ee48c140638b22166c6bc402580c60092392c32505f513ee243880e892b047439243b18772442219bc44109990b76251833684271ec49f141678346377c0b840658ac613ea00cc01900c7009c24a83b080c30ca4135401980c20064187802582ce009429688c521da2322012c1672136231c924878325d2506c43640198426059c16e88cd1096059c00c802511763acc03085f902ce1fec03280630a66231c105911b1c9e41aa3e5c6030c951ca639490948cf3139c05143b1894210d41d8449d8ac612721d8c53b2041084e109806085bb19e403040c18ac62262030c061066e12840134061a02a0464060909b00c6018416e88b902c211f441a42dd8fb6030484d882905ba40540b3806300c20584094847d0f9622ec0e483b09053018c030849902c1030e24c8db281834f443ed80c3018214fc1aa88290a6620ac19a909c9057059c03288c71b9a1fea414c53f237d20462f185748ffb42348e6847523a11fd68a091170a2e45223f0c4b309b51f6e45a87db0fc21e0a24ac4b309291f863a5889d004e10d4250889d00c20f7c29d85350712229c38188a88fb7227429f93a511611f1e2e885d514211f1689785f922750b468a982d10b3a168c6c647af896e11c20c4c7af0312061c81347af800606147e747958c2a0dc23b9cd8b023a3b2211bc045046e01dc05b8e3303c653823b6c07b01023eea3aec07d26891d560b4939e8e7b12cc238472ba4aa11ba394d20b08ea484a11bc53b046d1c662bd846c8e2b120c2468a5e8e1f103c208840d24611c3602281fe846f011411b4705874e120490444fd89fa14cc4cc44fd8bca0c3c38489910aea12944c78539132e1c141c784e70e4219f427e4709861e17943e34705932212944c78f43132517a602581fe836f10ec2c741b5836a06cc0d781b7216106d62f481ad036a41922f4c5e920b119ce08e8f04822706ec08941cb877a072a32dc6730cb62632381c4e709f91c0697a81708dff01fc03d8fea8dfb06f420f92fb005e19121e4d09f15d2158467940b389024a7405983c88df30ca44c5860513a6271c4f4855f0f264abc3e246e58ac6370a36ec5d7257d092e125835e8db33b1c75b46678cce3a0c3e946d193662e6a364c55f136d1b0e189815c8d5f020c134469f95ea0d4a34dc21d1c9a0a3413446998ac608e2349c02f004204b2335c66b0d1919e62f583128cef047450c46738cb61a6a335d38f0491196e32d866b133d19be94c87ba8cd70cfc4b446699f5a3ada333c32f063d196e199832f12f519660e48ffe8caf170413846518582494a327c1c90fa900a61c780288c772fa42b88bea8c571b745584625931204745d045e7830a3ffa156c3330fd9095e12b82ac8b5b0f6c2c7410f821e06fa2d2c33f0dcd161e5ab8cd511da332a2becb4b0bc22dd22bdc125025600ca291c1ad0a45154e2b1927e8a9b12047df400f81c2003a2a5c0e11a95093e2b0824e824f4d4409344f181a213c20bbc2b502ed10de2508436840f0c2c10345298bd614a20cec56b033914c60748d0a868b12d41a242518aca0942294c5cf0ff90676192819c8a4f157435741e583f607fc0f287f08a4b013c969452381a623e2124c1b30e3100de12480368a4306ec6ff437b8b6a2362037c06f06f60efc1dd83b71ed501be0378521078a0f047ba4521a4320f1c7b4406f80de486a27fc5a523d512b614c8220893b0e44246884682fb198494486a902fa12aa216c391085911661c4924e885b3e9c2f944218d32493a20ec56b1099101636882e687d717841d384e70416147a1e9c32d03b50ec69398e0c843315ac15a821903390ea62738828873f0c9ca1c438383921ef21b9c5d9066651947e492be869b23d43ca846a868712d41938dd50ee50cc624c8d50863b05a4256431982324e7218ac5e325e1))) (q (ReplayFast.packedGroup 6 0x25c0e2405b80b601e62c6847880b714b42598479093210ec02d891d00ee04ac238405b811a01e4267812b024a21b4671838908f20bb420d83670232126431c84272422287c4f7870700b62eac54f898110062e9a02dc489172e016c5c749ef9d7e27bc5528a9f00b62a8250fc707144a287c02d8a209a471374a0a836e9a3b4d9c5ae84911659346e1718ab702b1066e081819b074e07ba688c61b04e53436012863c9a1346f44b64a5394a6197a683ca6d283a2472423c09b1b5e211a56dcd2f0ace2b2c133855f15b5339656c848f1595337e2e785ff15ce51aa4fcc5630ace27e2648c38b0e7d27de4fb8c8690bf0f945db415f90e22b3c0af89f313e2217c91049f7a1da27da4acc95b12ba4dec4ac4c8d983a0f9460241c78abe071a4d8cc8d135e11144d84c8799be321a646c443088226f2060c391018127de65c8ce908fe32424f7c87106722b3a38ac71514ee299423f8a5a9223050c0ad483993ee27d481b89ee8ff7339462f47e595fa1fea3d4c9370fca225c41c87a912211de63db87790005277e88991991f0642a48e8907f24291dfe1bf877e8c47158c646451d89ce14720e6c62313be0732682c5650e2133fe6d781b6991b159c57543b1a24e0f0c1d84c5598b60f946214bc3890226e25bdcbc316f633fa607d1d518aa2f1a5e1d2011ebe0efc90248599f8a21625bdc3c5076e3d8257fc0cb215924f66488c8d0ae232522e1d40d17a50e1e2e183868c472f0c607832f16c5040e081893c880b176c31184050f4d040e081833f15fe2dea2dbc5ff0b6d340e1c68b3891c7238c1354afd871a0e2c643498393064fcc199833515f934067558d2e99ff3d941dc920899c715a428640898112020c4324cdd99c629d41058b5e99170e2c63c4c55871e474a1a8c1ad035e0c5c97a8350948b2914543480b98aa202c1dc83c3240d31569018f5f077a4802091c7751be60ee43db800318aa061c80b40fd81fa048c8224c55a0460ee48124c51805e0e72627c4690c2e1432623c38f270d30aea0283ee90173d841da8f628a0f141c40549339266310a460c8c11e792dce3208e4b06d1232e259928e901747b44058f58918345cc1de917685533dbc1548f788c3f187c6fe836c90e3448479c82232275207e13c806a8f9b232c438881f0f9a1ea446042af878a0efc8ef406b81b6088c15794cb00d52d566158cb91922120462d4b4d96420daa58ecadf044646141dc918c8fb71f6c1e183bd23011f6e3ed918a83ab03640ea49b38a3210bc1da847289ff13fc4d990831ead141e2838f5707763d52283c3bf0a0d0e1e2e08386948b0f9453749b39e5e0ed47a9491381964faa32ecb3d14b2082c645459f8cba19f41c784f90b3e398a2f3c38b016507b67918f2a811b205c0f68b1d011a25dc5b993a50f064ba436d878d0d762c24131cab10bce50aa0b8c49109a24a8492c408d83da205c0468b730bd62d240b38b3d0906098c6af81190f061c749bd8171165d02360f68817169202345978b5f09b310ac27d408d902e07b45af808d167a26cc5b38b551e51023640b81ed16be023429d8b6683db07b4300855f09b1164e628878089b351ac296921083db205c62385930abe18040f6927b28d6174c2cb8b4d12262cd20f6c55f0c0207b42f58c4f02e107b62af860128d618f452285d309b207b459a4593988e12642af84b30c023f6408c859308e131462758d7c989f04647ec45938712164a623c8170abe180432587850bde18f490885352495115e2cf8456988317ac2be4c2d9232024a5f0d1f70b1a46da5edcc89090632c25cec61b0c32350a5c5cb8b09122e725e6c53b18452f1e4d789b5074e26825c1c6b114da09ca0b8c4b509421b0c6f381a302e2137427181c11bbe00740a14b818baa48fa161cd170586163a0e8cd1704420b0c0e8457d8a76024a24ec223235d12362b3838b09390236246808c814f174c2be403781a200da052c59101490036053800c807b078c01e482d896a20b23b6c07d0ed9043e17c810e8f83183c30587c0925b183c3068041008606a218ec605063904f6300892c8273177c09c413b8ac604ea071c0db027902b630080e2814b181c056400d814a00324f1c0df13c500f600f803c96ff0e2c9bd826719312dde2b5829680c718f40319356901f203c244848f18d9164e325946b0d9e164c2e985d509f22d12590c161164206fa33bc3e50ced2d364b6848312dd23de2ff88f69643058c0828160962743f47e3840321ed26664cc848d24f923b62af8cdc85630c942b588ed02ed07be0f782b0961f48a483e4b078ad217249534a95960e2a542ae8a98960f15842b28b6695eb4b8c98a4ae991da09aa56cc5670abe2afa55ec79324b6378255dc17509bd0c8e0b4832291630afc4584ab3866a293224eca53093929ae36292c7253d294e2cd8452948b2cac2478b38946f012c02781a89467159c2af8ab2945f4be46d04a23896a4a9a47bc60115111c5638a88f6920b10ec21989049433403486f8187222126ce1c993409347157c639499f86160d2c0a082fe933332042438c6c932347044f5497f839213424bdc56712b123b63af826e90bb23b442e49698abe0f9491d40f3864e4cfa048c09101e524e6064857e925f05740b089178086423a486d317188d23e64f0808f15d508661928218824f025c09348f7949e) (q (ReplayFast.packedGroup 6 0x493c67540638422018c29d80c319ae18f41c484c50a5217b43c48681089e157c65d8cf918ba49141d3842707ee08543f082c72459030e2b4850d0b7e030a108c5291fe214ec0088210827f2714131813e842317b43c0872724b6157c1088f0117562f245cb93f9176908460958c1717ba4fe460141dd99522fec61e897f139107162ff8601197505c60b887830bda164499541718e3a294a09fc55f1755018e03185eb0a7605c42af8b548257157c5fb4063825614a42b6801100c607144d1813f04a605a436441c580c617b43c1871d044e07741c4850d09ca17b43c091c1136235f209fc13f038a094c315941683bb0774108855f0c49094e2af8ba0844f099c94d91c1137907768e08980838b157c4cd91c117d504ae29d85eb025633945aa860128d6174c2e88c37091e319a095c12b00c7018c31e86030c023ebc9ab412b95962b642f991c10f0604ac38e848c82e3335ca3585cf0ba2279c02d8c8e827f34bc76f860113224d5a091c0cb0dad02763da8f3280f316fc2dc8656802314ec0084023861601c2008c023056a0044091809d00f2008a04ec01119ca04940084055861604a402a872f02c5008e01181dd0022008c04e813f024705c40918ff082e34d1c0b88c4a82472b842488ad881e70c9c9aa409d8bd600446118023002211f418593550c36138c26e841b1a45004600880978bd6024a02ac4b701e50046296809d056a008c04e801100f20c2c2b48cd700aa14343b0858d0b0a267c294841909721094680886680ab0c2c15c887d0542247466b805508ca18f468d8567025501568f68f5902460ef45f04011813a0ad404b81c5013a21f4011856916f20acc286821d0b1a17042d984f3133e0044430830502f20cb41f882270292053402a42278fda089c39c814500de30bc622867718b9089e4d692211375071604b866f0712027443e82b9123a335c0e285291a3617b44f389b1131a164c4f5409d8a5a0272103c4b3157507761858828827f081c0af409d813a008c2b4809706e20774307822706de09c409f825284e3183c2e48ce3173a16fc2e0814904e1094e2e4846508b60564281878e844f02740118569012e07742d98ce308ca04fca1f836e83bb008c04e8097040e057c0d0c4b923f9057e17693b108f1048e56c8d0c813b17ac0498023013a15b4192826b06162de42258070813b17ac011809716f2090c2b48123094e14a442385ed159e1e0c38e873312b2027456785c919c616fc2dc85c10b6609c455b883906de37ac43881450e7102762f58b790486048c253809d159e4e541c48529034217b209fd2ff1a0d048e2f58c2d0ad2089c28684f502460c942a241238b92008c113850d0b8216cc2dc85bf012e09c409f82270a1a16e42d985c90b7e008c2e0809704e22adc11a84f5048613cc10381dd06e211dc1a4861b108e33fc09180550292057c26e412380ee053400d890509c5015602a80330f9a3aac76f81230fd5089e2f58c2d0cde15a40118cff123a0fa418592990b920dbc0ac82f905fa140c3bf41c58b9e357c0d0c7830e3a2b6a0b8c4891951025e18580239882008c2968097269e05c49688b3c82e305c404b8023038a05c404680970a5a008c5bc821f1fe214b46478c93041631dc20c83e5223905c62968023012e4d3c2f78781258e02340b8855f051505c604b8023159605c4296934f038a06844db89b51a12082c27586cb16e21a5429d82270a3e0efc4d041c5970229620d0c53b0046025c0b88acb0a5a008c5bc821f011a17ac5aa8ab9237a023c36581a1184a106412983e505420712145c65d07a6318a0b8c52d0046025c9a79268812f05c4241848f012e14ec5924171812e14b40b8853b106a04741c5896a82e305c43c185ed0b2e17443b9897482e34ba438e906d08a504ae2af8960824b3fc44074097804643342f5848f012e14ec36840978baa461a02dc11d1fb1008e29d805b011a0c94011819d056a1ac404b836d065a492c23e85d5057e17bc3c092c705d204bc179815a812f023402d819d0d62025c15a856d064a008c2f98783046a0db4092812b220a2d2426c8b2e825744145af4125865a17cc3c092c718c639742f98781258e0cb4631820b0a5a48443c586ab0f06049409592b5113904ae2af83f709f632ca092d10519b9025e04b852d0f8e17bc3c1812b024a10ac27d8a0a8257441452441258a5a1f1c2044097804628342ea85ef0f06441453a405b8046016c296809709222b6409540978a5a016c0118ae10255016e145805b0be61e0c8828a9880b70a2c02d939526cd016e145805b012e008c5708ad90a5a345c2ea85ed0f064ba43e4887d085605c42af8aed12c2082c0c581248517159c69f405b8a5a1f1c2f6878300b644144fe405b8046159c47b805a824b16347f34097804614b404b812b024907167ee911d0c663972095c12b0b22174468e412b8bde1e0c97482cf0b3a51aa092cd3f012f008c04b85670662008c2488ae0812f2b642b3855f153217cc04b87890d0202342b381250abe1e04963852d0baa493408c8aed0416318c196836d15a611645ce412580462b8204bc52d0f8e025c47b946a812f14b43e385ef0f06025c2af89fc812f181c145405b8c7a4d9c5068491140d008e29d84b3011a016c192856d05f616ec2dc823508de008c04c88e317064c1c19c82951a16) (ReplayFast.packedGroup 6 0x32d23dac423177d07f62b181fc8f572f2c3cf8c1919f60ccc15094650de24ba436d87ab0df2279425a83188f572f2c3cf8c1919f60a84a3286f119a21b6c0b48ab08f472e1430e479f8f461eac3cf8b6d19f6176c19687108f57076c3d544578d46115a3d5caef0f3e2db42b3926519ed1e8e2af8cf68f3f2f2c0528aef0ace18149418c9e843312d4193819d146e08623c4c0d90ed517f658385408b732acc50340fd97aa03f44c745498bbe175c5ba454795b251a2267c50b072d12a663a838b18850fce319887081fb047407e43e98072222a1bbc41b11ad01862b58060863701fc3d14317946e07e213bc0210062143418b831b01320d3c983844b07d210249808539012609da18dc021005e00c48d594ed13650c5e2a480210a1a17f40178031099e2314299821f07de16e41bb8b2b165e2ccc596855d0ae2175c2a394cf0fb24bec1f983170636370c43d84a9164d0dde010850d0062087c1f78377117231321bbc5b9041629245268571067e3ae41bb82e48b732bec50d820b1729143603b80b9260e2e12267c5391886024c4d584cf0a19152601085eb117a024c28685490f122e6a2a4c5eb117a024c2a4816912d6251c4d688410a5a269a2a4c8bd164e311452088410a5a30fa286c5b90a92143403b878f8a5a36ba3c4d3a51de21e0c4838afa8eff127c51e42e78bb60b9c9ef86e68ee7082c8de82a528c50836106821a86634ba419845558ac21552099c33f0265093e61c8773186a093c61b80250a7230ec2e8930883bf0a940ef4773971a093c61b84e728361b2c33e8064849f14b461a8c3909d2157461e8f170a6630ea0efc24f03be506a3b0c55f243d1cfe29d85390a5a0f843b08b951732492439f87828ec314ec29687610a7614e459f855f18b51d867788c59154e1d76a0d8b9a8e7f4ba439982cf2836168c2558b8e8daf17bc9d286d68e0f2f7c6218c5f13562e640b486f68daf174462c46d18abe26a2364cc5f17be1bcc5cc46af951a43bc56146ad92f63fc44d6469583ee07d4019450d8a7615a4340850d25fe29b42c746818a9e15cc2c7467798ae317c2b88c5a8cbb14c427a4657869e026231cc1291011147e273851e8c6f4dfc0f446338c6618dc79984751e2118de3da82231fd118ce89a847520dd18ae3568a048c4b0ce468b82688c47007462845d5816e1e7a2e0c94f128a252c4a08ecf1285105e20b91ee85d70cb4038429195062a1c27582ea827b16dc09e4283854a0a4213fc4f50b36380a0ecc1d904fe0a0a0c4c189216e0624734901a8b7f1de439c83b70ee90aa691282a9077a0f0c90e44f58ada13d40fa850c8b3716fc47488528a870e9c64840f78a8603dc26142eb94ca29bc04d8a86807b15a4175803d0439164e2758550827b33f45788cfb09d604f2102c5d9252a08147a4454d8a9a1eaa1a2c045029a0d122a2c9e1023a3222237c1e308dd140e566811d12c510662b2841889f711fc2458a3e89f33bfc830939a85ff17646eb871085e726946198b9105e6309a048c5e50b8e024417f4421892e4b521a5c32706960daa1d4c38d08420ea2279c56521a10c1e2ff830688ef11dc27c44e58916175c1d3873e88ef166c23b875089b310ac9c342fb87220bea267c169173112363fd8cfa883317fc20c426184c204c223bc6a3256111be8dc8e4b0b1d116e0638938810f021c3574459896a18da212c04707391066325884521a1081e1038ed0881300c47b84319a8560c647a04367a73e06143de4131881204c4444836688132344008939086cf04c47f888d1002232c2098c0110262173c2af836711a200442f7826393ba098c5e2436791a201540088c1284c71e0c3c692e90db61aec1314331823a0b520fec38d03f90bee1c68c2885f33f642c8859d28b10bce16088c68397088c0e542e98bfe2af215ec60112d10ac63018966852b0ca43e74277856a0ac20d9c1b30eb9072e20781ca84e317645f1420787723b0a100c201035104ee24791c0825713ac04dc4450aa1015602a809b002204ac09882bc82574e44670813104e10156468805480b72974544811d100a04ec13b875280ab026c02a80111502016c0b3805501360044540805b02624e44644936702562da44678c5280b7004409889e1040e4e4402d8c8884e33a24658409b81360152103c3250ad60ad40bb819d052e519c3ac8c2b07fd029619282b526a9026e7d581da80ab004402a809b0c460af204dd1a700ab029400882710c46026c1038d3f08fa0152103cc89061638bc715820710563382103c32726aa162c511409b802209c4311809b19c234fc2438cb0813700440528271052a23e404d830b1fad026e31c820701350a564f08c8917b64702145c88310ad0296138828b0022228c052862326ce2a6a145c2710022205c5b442718022337a113c3910a01085624892b484234bfc0a8847083bb0e34645417182ea1f7209fcb8b09064fd2095c48f071605c2008c52d0a76004204bc5d11de5004604b80108187180c3008c9d26c1018e2af8ca512190046031853b0a5200442f78783220a30c2008c011274a1e0c3c0925b0f1a1aec36d92e90a76018c7f8855f018612245cb8f0117b9030e09f812a80c714ec00885290bda1e2c355821100c6030c66b946b0abe100460f89eb1a2633aa061c5290bda1e2c35581dd0f121a049688cf918ba))))) (q (q (q (ReplayFast.packedGroup 6 0x17bca35878d0da21aec0f380fd06ba08c409f873883cf046417b40f781ee00442e48569144615cc3cb95030b1a142c0f384b309a60a043fc801109a601bc56c84b30502284c0bc86ad1fe2203c39c41e78022142c2c685c90ad21e5c4468864816715bca8185690b1e10cc0598259046615a429d80110d02142c2c784d52a0610cc12c8725068e14b429c85fd09ae505415380c7038238cc4cf815b0232079c47782890d5e093c5998c4518ba22c45cd42898a520b5436286b727de1e342f6848915ae32ec6508323175d079e2e081e70d5a2dec144896f13920cfc4c042a78ad24efc2c74259a82a0262119c56f0ad214e42c780b30a5a13543929343167e170a096c5c3025a15c466a89e915e605a476d412d99b227b457881691a6502ce2b785690a7202cc189858f086614ec26184d70fd502ce2b785690a72163c26a84d70866109c29681b70a76540c2e480930466130c06381c3038202643d18259054e0b1c36094070232045413485050a1607dc234812d0212173417b80b2827f2bdc4078333027d0bde9f282c1027e42e2144c489074e2c747bb40b38f3e19dc2e1821301660a22163ce33043a197413440b38d8202ca153c53b0b92073c0f08268816719dc1d3809d280e142c08c8469127a02cc240866909510966a33824504b2007c00887770f3e19dc14482a710e108ce2b785690b1e10cc119856f0ad206dc29c853b0b1e024c26a84330b920ddc19587a2854f18cc109c21319710a265438a8b040a299213acbcf040a2e62124cb9918b62b042758554845f217c5e7413785421b2409b8213040a259466c421389d6083c65e868b0abe15c440d420f8bae177465e4137826e32e20f3c9871de2279a0efc9b9138e04d42f341d98e0e1b5c3c1878125d2496c807875c837f12747a841ad8bb2110423f85ff0faa41e418386610b6e1c440d880e10d4e10441448c6b08f505ae0d2816b1bf106562a6930c82eb082c005417380a60e6c24d897c826f33f460e8373179d04d64e383a7135504ce08e89d4821f14fc03b801d008604360df815c820f3e0491383b9247103ee7ae8223237503e648d8f5c81a303e40688c7881f303e429f8c7c81f331f4613853318f632042ff82f681a314e463e40c584da0b043be86f70de60ccc2b8857703ce06b415381d8806f13ac2b88036810b37243a986b7059e167411c408394ee30346748ae303be2f0201bc561045e0b1409940138ba21522005d0e9032a45d4005841322e5002e005801302c600dc2a79116806f002c8bc8013206a45dc263803707d23cf201bd177032a45d419e83d7010a00da005c1370016083c04288c1006f1ac47f0400ba2f604dc0ba80c5002640d48bd80d11e7a00e406c806d0c8e05cc9bc93ed006e06548ba91730826017c04080851fc20134041907b01ea06bc09a86bf001606f40e190c322de0cec1164083a2f600dc0428fe1009a020c09b824f22e606548ba841306f2004c81a80d11e7a00e406c806d0c8e1bec1d785dd27da017c23e808102ea39447298e550382002c0d6810f0362430c8b7810d1bce1e1c17e917d06fe144401981d70c5203e407d8747088d002e041819522ea104c02f808102ea1afc13a800b019a45b4211917d0636386c8b440d1820e00de0ba80d1083604dc21e9171032a45d426b803681a345c40ca80d0839f1d643d8872e832b540c8bd4183887a05862598396820f05d41ea891c810b45dc201808522e1041606f8d8e81ff0f0c44980dd107503463e691768027004c8b9403787ea45da009c175006e1e6c7f080d122f21f3c262801320f611d48bd90e901fe214486140ff8cd6148a009c0d122f2004c8b88037028a3cf48bd80ff0ff5004e009917722e603448bc92ff1e7a0efc068801322ee4bfc79e80370a623f848b9805122f213c4323864d26f2198c3328161089e04b4082810720f6430c23a824882c303448bc80370f9e1314249907b020a45ec6fa8182802745cc0689179006e05d420783bb02c21c5c38993ed0f363f842788f3d028a41ec8748475035e004a0c1c3ad218505868b980d122f2152c87440d1826e083c8bb80d122e211940689171006e05d4685839906fa3f8209bc4a10f9d03461fc80379caa39443e780371fc205d40248212806f04dc8b8803722ee0216163917a806f0f44861819521d2058479e813722e21f3c25a8e55006e45e423283cd100900de04280d1030613140ba9173077e13c4324864d0caa198c0e781b122f645bc20d85210f3245a401b916c87a343a40b08f3d0f9e1314291868d27da13c4460820f22f20efc8b9420f8f9e135c8bd4161a1d205848bb87cf1006054c8bc8183098a45cc1dd840f0fba06bc107847500261a220b0c13722e205d40a983d1028a0582402cda9072d200e06990e88ff7430c3e784c5078a13c43268663075b148c874413788060ff48bb94ed22e9004e37d9379075a004c09b400b82ea002c13d917d0f0e45ba1fcc17507f11fb615f8a6b0f911fae0e0892e8fc314e41cb4161923a05823e7c4b922f50fe63cd87ce86fb0fe41be9174821f06c40d7916f021e41ea0bac17522f51f760a2907a858f0fe416391748f9f100c7f047cd87ea45d21f1c48120c5049e04c81271c2e06021a8c35107c51d6e221811d0eb51f1e25988088f3f2f2c67d941b0d6e1e7c60c87ad0436) (ReplayFast.packedGroup 6 0x6940b586b1021621649b682e481fb281c50d80db02ca379c376892f0d720c443d68de1145503de9cc8a2a81c703dc06d80fd140e179452180e31456251c01280ff0c9e11f496c40ff81b603fc29c80b281ff157452440fd928e03dc5218a4d01c60e0c51540f781c628ac06d81a70b72281c52680f70f921b1492d86e681ef036c0d38a0701c628ac2dc8a4d128e29041b3824e81c7036c07184a3049e2934521894701ee28f408e80e308fa036c01290791b7e0cb4188836b064a14e44fc40f781c6036c227877e81c7036c18a8a470a7202cc27380250ac6434206ec53901b729242af8a4b004a208a06ccc4918be2e644d58bdf0392083205fcb33016614e445d8b3081672e4c4268b3e815341740fd40a1a7a62d8204ec20b013701c4256800a812f0474068406d80da025c29d8bba812f01b429f88d11781023e82085f920a501b65c880971782023c0368bbd0ba217b43c087270f064ba416785a325be2ea2036c52d00d9025e29c806c811f01b404785391781023e5c88489175101b60368bc117222eec1c68563011e14043a886a30e122ea494e80d0811f2e445dd8b03071a158c3f791bc80db23445dd406b859a4b9201ec339260609aa017c08f0a5a02fc017803b007a01b404b8c9318ba123c03540979fe23bc4129813b172d01b64f58ef1131100f6017803d235901ae8e08c8f012e2e9201ec02f017e023c2af8124805700ac00d8e9b03f100ee29c857c805f02fc2968539011e00f43cf806b0afa00bc4f489ab1372274c059838b0ec21d8c3b3871f0d3a00ea017c08f0a7214b405f802f00d61e7c0368c5b074e32e2036c55f0f3e0af42548c75023a0b42035c539005e14b4047848c8077157c9c68267084e4a8a017c03d005e102c9f4806b0b0627fc2069234805f14e4296803b017e026c047803d005e16142c1806d18aa2914154850b26c646e404e406d805e16142b48f4f007a48ba017c0bf0a5a00f42b484c500da137c2c781e70152036c06c802f014248bc91a9333026a487206cd18b2312037409a9333230100be06c802f0a164ccc8ab402f898a00bc88480ff220503661438f2724624e4c11a402f81b2016426280e3026a48ac11a83f127d24e4c3cb802f0192401437f87f30ed6061c86c40e3898a485c11a83f127d24e4c3cb802f01923ff437f87f30ed6061c86a40db815215a4036858f01363dcc7ba823526661e5c07e8f68815314e401d808f18aa01b404d803d0552142c8ae406d807a16348e5803d221a01b4a76803b0a5a14e401e922f148a088c8ae918f23de1904485830b24160d6c646406d813600f47bc403b807a03dc093812d0b061634035803b01b6036487a406ba45e105491e403b8b92026c2398011024e04b4071858d01ee0164296803d098a00ec886918f2396190490581b106b6278c34481d48077172404d84730022049c09680e301ee131401e850b0b06163490e803b00da02a488691cb036206bc03591ef2416428c1ac82f10119038e03d808100fa400c86b87450e5a0664132406d81c601b414391cc80db016435f80e30c8e1a2487a806d03aa46cc56f835902aa053c046903b21120b5c635412d824e0044285803d025904d644983c3107504b690e922f07ea48d2093c0f700b2004428580bf0a5a026c01e8569098a53b47a783f127d2137c41893930f2e392c018802f0042032c064840b0dfe516c3f986930eea0d4c39f880b07621f6c14281b10f1103de008850b013615a47b480f729da3d3c7ba879701fb100c77e40f781363dcc008850b1ed203dc1fa8f7481ef004404d8f730a163da429c857d0e8a0ff477e40bf807a0bb2059c9e907ca274a04dc08f007a15a4358809b0a16153c2b984e11e9e055c432409b8a72026c2c1803d0afa15a4296808f25fe1ddc02187c7003a163421380110f3e1ac4059815709ba186c139817f025a09242df81de816700443cf8569007a02cc13986f902fe0b8a059c17f025a47fa04dc52d0a7200443cf808f0d6200f426f847909c220c40a981570136298c94c80b50fe60b8c09a9140813700f427081570ad208d404786b110c9023e93a803d8ad2023c29c853b0a5a026c0e1845b03b600f426b858f01ee049a01ec5390136540c0e18099011e076c296845b038202d4063853b016615a42e4803d0b1e135425e80bf00220234790850b03c238cc4ef86c108d2203a05fc79f0df202fc10987fd01fa12341d3893304e903f6887835b241900f629c809b011e14b422d81c1037a031c29d80b32a06163407b87ab09c60a4410984b3007a2f4407e83a7221e48dc8c890dd214a1c3c0708209041606ca04dc2e1011e4ec4966852d0ad2026c07b85390f5614ec09b412b8a160e1c34a40fd8f3e316c2c98c42817f3074602812b17f1026e17093b10b1d023e29c80bf0a5a1e7c05985690afa211c07e8231011e13ac09f855515aa026c56e413f975a026c5db40fd85c214b422d40bf8a5a02cc790867a811f33545e789e915e6023c0b48fc28177160c27140b3816602fc05d84c2816702cc07e852d01ee14e423c879f0a7604fc49e41e7851a00f209fc677041e084c1d384811921049e09b879e81fb163405940f78a76540c00880f70f2e15cc09340f7802215a42e480f704ba1ec430e8297097a14b428584d3056a00442b987970542540c66b806f0a52)) (q (ReplayFast.packedGroup 6 0x1bf473f410b810201ec03f810b1a4a4c646ac8e7727521bf4418410b905a10d425182490d66042a124c07b00fe059c12e823110ea21bc43c8481049214bc442838f04a1097603e8081104220646bb86e10d5234844134259902a176c7a6425390d6210c44d937d0fed0926437887900fa01ec48183a7200e065c86d423180fa01fc699412d825a08c42518036846b34843988d4c846324d411889271b0e1da435c8d77112908c6017812d846a04b4104c90f0c0601f404084af255e08243c9412d846200dc24f88d5094a22fc09688e6846300dc252849f04921cec35c8d7704921cd436a871f10ea21e4437844325620f8c1188884849301f40408d2124a2234a11ac8fd11d6111403e8081096208ce39d86b91aee01b2118c52f120508462af893a8413157c49a41e7869223220e7d48304e5071696d81fe82eb28e44a881c914ed05c68d991d506b643e20afcd911b2618720aec471008e229a053cb4b014e32f2087c1e30bd1043619c8d1704d502ae14591bc81470e3c0c3409f83ca09ca04ec509041100de1888036813709cc02281e4812f0fbc496850c80e308cc0ba40378a7214fc038881125aa00dc059810d0136027404b409b9502028c53040978a7207ec29c853f006e025c03892d5046202cc5a28b5b074e12148ad4037812e14fc038803710224b5404d809f0156299c1d48a788157027c96a8811006e01c429f809b083241744fa820513f9027e96a8811006e01c429f8097013e026c05581e721da0ea45a440ab857e082c0e782af05a5026e055810f165e3174105841901362afa087c55d22461d4c33e86b70f920e8459940a3840a29f204fd2d5013e14fc29c80a301662c843388506821b2d145b4820516cd028e03884e7071200dc05140bf864e514a04fca6d14c64c1c1b740718a7200dc40892d500e2091c0fd809f16de33c415f85651c5a4ada04fc5ff048e10645b2809f1b2901c640892d500e22d1c5b78b65152e2dac891874924b60bac2fd4071817e00dc3e486cb0cfa448c4088cf9017e00dc72087a50f921b2c33e9123021a025c2fd832d00e207ec25c9146821b204465940bf812e20440d08cab19b6121429f80b2813f158c2b3853915c9025e96a809710b2037496a809e812f1374270858d1cbd00de05f80371022025c0af815c812f02fc04b8811006e17fc29c86991905025e08780bf021a00dc408811d0a7e057c4d3812d012d05764f3811d191d025e04b89d6821b00dc08c881102ba0434633415d902200dc08e815f138502fe08c810c806f0464086815d017e204496a80370422297201bc03706d600dc08c92d5038a058a01bc0bf02ba4b5440881710016082c1928a1d13e600dc52c4233895a345c1b4415d823a057405f823102be254a118c81125aa0846105800b02e312b468b836e82bb0574087c11925aa058c06e809f813e397c0b8810e82bb04740ae853f049e0844245815f137d084605f881125aa073c0af8948839f082c005890b2289057e96a81ce82bb14fc05f84410bfe057429c88330165057608e80bf08824b5429c815d02be073e1939453169a07161b880eb021d057e2ff883313a905761c584e4817f046405f810d8a7215d42da853f08da1154235861b021902fe29c92d5017e2ce429f8b2310222cec59a81190aea16c42e38397071a0ea4068834312da05746f38163039e1eda05fc5390a7e4b541cb80bf049e08345a240bf8a7214fc40892d5017e2cb41068b64817f04740af896b017e0d0c27384f91651057e08e815f12e60d0c0968b5a82bf12041c791e482bb04640ae410da5aa04341b541298f0e0db2031c0630462057c23e8063046204d402a82ed08f2106c07181c303720714192812904c20db20dcc5bb037236ca0e2c02f03f504d60318135038a00bc1084135826a335c44441358912174c2f7855f0462018c11988af17ba28cc09a93288467018c1188563005e059c1318cf4846308cc24193570462158c44442318466120c9ab8231190a157c44442338bd608c4031823316aa32ec63493a50f06246419889c484673c7c5ed8c6d0aba221c22882f8846300bc03142138c02030e2af882280c7018c11880c30426208a031c0c3104614ec03142318922121c127853b090e030c108c2111045084e2b188ec8423157c2b18cac841f0f2c39041e783ce2ca4106c38d0ac614043a986b7059e16842ce874e841315ac0fd41f9a83601b20f3c1e70a7e2d820f3c53b11a22d6a0efc485060d075627384f28383139c73a41b3861a06020c3c11d05aa028c22b86cc82ff1d2c46e416b82062dec12741658aca2cfa09fc6030eb504ee36c87c8820b06c408241379216189209ac39304fd04b61c584d880f316cc03c41298b96232a093ceaf0c1e183411d831704be1bac0dd8bd6824b0f5c5c140ff8bfe28ba07ec157042101e62d5807881ef157c9c640e3896a0eac31c40dd8946069c27184dd10b20f6c3bb892f003a39ca06dc31109460d0a055ca4d049e038c06d80dd025203dc2978a470bba29049798a2b096e286c1998711273e159c0b280ab13e103de06d80dd093e038c09492f31456286c12780b3052a29344f885d90666341206ec0f71486093c0128a3d088213ec06e9137016503de5268a1b01c6036c0d3882d0946281c19f80fd01fe0c9c07b40ff905a36ec25181a7096a) (q (ReplayFast.packedGroup 6 0x19dc62d855f01fd09d6008853900462fe41998bac84e714e429680110f3e121410292b50e861b549fc8cd484df00444d589c7040a27a2133c48504e109966068c210e162fe4215827084c71bbc92d82630dba32f2131c6f50d561214268419d97be31244d58c5f049e07241c040898af6055404441778f3e02841058b1f039225e2011c80d033a098c0bb81e7004505de2b682b502ee1e3c2c742638ada0ad40bb858f00760c9405c826195d21f6412cc01f26ba073a0cec259259a05de0ce84f502ee00bc29d85d50489067601d850b0a62067212ec6b1033909660ed852d02ee244c14f4177856a0c942b6817704de14b401d875f0e8a12fa129c2250f3e01ec3c1910519650896112853919550896112825904a6069c1878c670bca171c27b853f049e12e41c791471d4e479c31b8f7e84b31c24129c56319362d1c69b87ca84a3159c6ca42258f3e01ec3c1874b224632ca034c25117d22fac5f7863b0bae157c2db406580d22fb403d87830e9600bc5f3825117d2139c032406980d214fc5ea4069805e2f9c516825104a6069c5f48b110416177c12384e7113e042c4838bef00d21a843698757044a4acc42a827d068215dc0e14253805e2f9c555825317da09445f48d650ea61adc8de81a71621094e5f38aab0aca09449368be884a32fac5f7855f0a5a2f9c27485331e2e2fb2101d2b70b46399a0d8c96f132625244ae8773138504160d8827b020a198c101424988920b6a121d41b0d6e1e3403d42419102030c448423f89220342096c48b025a167a11ac8230b2216749f2400d801a31aa0d6c00d035908ce0068d18802f003400b4231801a0e8a10dc00d15f108460068de4841300343144203801a0b620f8c00d0c6107ae0069310838700349c240bd817a08720ccc77b00d90436485810c832f127c01b418f8aca39d204dc6b1013506367de811d201504b61c785990c0e11da065c5ef0f064ba4a0d9105176902660658cd9013214fc62240cb91a2333404c853b188902660658cd9013217cc3c192e928362ee2065c53319a614e466680cb16b2069c66283a91941032e5388539199a334c48387570195042e1058907047d032e1f58ca08133026466c848919410266538809916b2032c6668ca10a66334c1f589070ead032e6508485005e331204cc1a7198a1214650408183d644ba03fc1cf0e1901f666d8a7304162d6a00ac5ff0505003603f800d00fa00549d2893a80ff003403e93a5125601f4006852d2492240a03ec7830e6601f404081c30f061b6c6bb407b80c617ca00ad1231b56361a006c00d00fa020403d807f122a1fa400a823511c90056065807f123e00343f4891500fa020403d88fb088a12c439d8687031e046400a407f819601fc03e88fd0102026471288ea8133032c119807f9c2601f4040807f01321d9c35488f3005e0944040807f1dee23fa04cc209021623cc040807f0131042e104808100fe1aa40178099265a248a065ce13001a01f404080cb0fae12bc35486610abe1f7a065ce1300fa0204065818d0d061a1c95784af04ba1822065c12d00fa020445284af0d5219842af88ac813315641204015896611e424c87c7171214c41f684dd1d3a1db2006c209025a042c0658099001a0054187807d010201fc86791a3212e475c1998210802b02642f2800d002a020403f8819032e0cb418791a30b5243ec180835b03e2383c8da419780fa02040cb830f219d065e040807f032e080c84b919b054a1fda0cbc081061e475a04cc00d002a01f4040807b0cae0d3c04c821b1136210c19a90d31ff6065c0cc808100fe36a44428ae7111e13a42ab421b801a02641a7865700fa020403d821b10d20cbc18f90d31ff61b7c0cb81990d2e36a44958d871275086e0068099069e195c03e808100f60ccc8698ffb032e066403e807f1afe1ae430286090ab61dba04cc07d10d608c445b400d80fa0264006821b10d608c642486ed285e169210dc0150132003410d823104a5086e03e807f04b22062006c0150196003412140cb846221aa006c099002a00342d480cb083e098437887a504922c3410d880084931fdc124925684c301f4040807f0db61ccc6bf81c3895e21fa04cc015001a16a4065841f116e20f444d81c30132092619692911261026603e807f01320c820e1c89b107a22dc03e8869065e0c7c04cc6db0de2495c409400d842201f403f800d1a6621aa006c0cb0f6601f403f800d01320d3c42183352191026603e807f0131003603e807f1e9a0ccc2eb85db0bb243241a781c306a60a6486390c105e2003482d40cb842201fc065823110d609241a78843066a46a2124c30f2349090e03e807f103a206441e8f4d0bb22092120c5331205084603e807f1a66226a065c249002a08441208243019620ba108c07d00fe432a04cc30f218d005600a807b0102026425c90088133026403d801500fe12e47f74099849212e400a807d00f63f0200ac0991a4a10741088539002a157c2b18922802b0054040807b04c223541c884070d1e0e82130c07d010201ec25787370d1e1a5c2038d870722237a00ac07d11fe005446d42119c2601f4040891511ca348495782110f2509762af890884a3157c3df409983320262085c4b50216026604c8da68493415c73e92fa8133349411d824908960914a6e809884933494040807f1cee) (ReplayFast.packedGroup 6 0x2ce244808a812b003c00486130b960254012815702a2368c05d8176812b025400781451b46172c2b780090c263c841ed84e3133102561ee800880c7002405983db001e00240ab800f028a02cc0318095019e3bac2e5845111420342067c1450b96368c4778998812b172c06788a101a2039c04a8d96828b054400440e787ae0022067c00907ae3b0a059c0630b96003c01281771dd6055c0044063801e0024309815709b9003e03180b300120f5c74b83dd1d463a641ed8e9f00023a1430986150b8e172c3088e010f2a131c068845102be05146de8715001e11d41518bf28167160c74c8e9f004a2c6c1da8e9680c7160c74c800900c60f740128e9f0b92172c1da82171d2d018e30984e2804f0f0401240098c26002401393b70971009e059802500c60f140134063816600942e485c70b962c6c694806315f902ce0598d390012172c2e38d2d004a2c6c69483b5019e34d2059c025001217242e385cb072e02cc01383c307722bf476684d721760772013c0250b92172c1cb80b30012171c01380cf89ae129a059c207078a0efc75d405990c6390a004c0091a7a009458d8ec507723b4a004c00907b2002421a8d3d0b8e172c77585350e2a00047478e45044639947268058811b120404540098012374c046814f1d4902360598eea804f3aec76083bd1a51002605980010c22163c2b78e4502da009c00485c70b9232bc65c868b10f50026097856f000217242d385af0b96033c6328cb123821ba44e0832d0612002404640cf8b96033c2e78ee30aa631a2067c5630b9610b46364027800218442c78e4502da02cc2b785c70b963b9469e8e8f1da639941de8223039600940738513019e009c52d40e78b92172c2e985ed0f061d2c7908a5d04aa2a02067c5c90b8e172c53f8a551502470499b894d08b229ca059c47d0166172c30984db0b8e308c29a85c903ea0f7c42d838904a6022c33c40b39dca34f40598dd3078e009429a861308fa136c0678ea500023a3c3088147061636941618039103e3992067c47d0b8e172c781879c816700042e383591d1e374c752831305e238641ad8eb4812b120c04540598002172430a861103c60162043c6150002021c2e38e6b02621ea202cc8d903f5000604a85c90b1a00040fd8d150b9207ec02c89250d62064a04ac58d00b217242e5800103f602541cb8192812b01642e485c70b0a150471f80e700b200942e485ab0b4e18542e583bd06c614ac04a804d051a0e74a3080311d320d941cf861e80b302cc02c830b00020762059c0b3019e14d411040b38b9200040fd8e2b0a6a01641008613276e05bc00083b306ca053c2e481fb0166387c71882df1b6105be2e4800103f60a842e385cb03ee05bc0fa88771c3e37dc46884c70141080600081d90b9200040fd83dd0296054403941f7861638aa0facb0f190d033e159805983ee0a342c683b30b9200042c281fb03ea0aeca3080cf01d637dc7158d151c7e354c72482f505de01642788db11c624fb40d7823283ef00040fb85c903f60aec21b92931c8907de30985c90b4e16bc2e385cb051e00040fd81f50d6a4edc721806313ed02ce2e481fb03b234546fb8155029e02ca0fac5c7062607662e481fb1c5505be2e481fb1c8502ce6d8816f1b09024e0a986b105c501c62878070804b024c05980250d31024e29c809282d30cfc162820b05cd024e0498169004a151c03d416982d200440594169812601ec3c184f7004a213432f416586660c62049c8a90126004456040939732310c0b28093135605a45548c5a82cb0594059419d8a7231920bbc48f047d05d611685f08257139c1d24117a4e233ca088c8330c0e0702040c0811fad041e35885730fe103fe07a823081b33d2c265405584be0152062c32704021af2044c55f16cd00660ab8344802314e401180110a5a00bc123803b0032242c189808d00161e7c02e80ff02ea004c5ba8b1f1616031450a4019805e008c29c803b0a5a022400c83e101b21e7c66b81070d961adc97486970c121bc4088812b022e1d84674412b8abe33f208bc76113d2196460e4111979e1d845e94107a8362f3c9618bd281b30f8497e878325d21ccc16785a30b2e12ac065408981124f54160824081131e7c44b893f126e2f9445940198046004429d852d005e15b40448019097243fc34087a081130044165812a8033008c008802f0a72142c25c801923ce47d404483fb167d022666b822f026a0fec31e4019807614e401180110a1614ec296802f0ada041c00c84a701b205dc0374019820e008c0088539005e12e401d850b0a0a07d40fb853b0a5a15b42e4859b04921c642e28695011211f40ab814f0b9a045c00c93390222116c2c782a105521c1c0ec866d055a2172083c023002214e4017803b0a1607d40fb853b0a5a16342a787450baa09143f881070b3611a40aa8018820f12e42538c23020e03666118cd705e6093c06c8e0d11121e0c3c0878b0da24ba492d86ab0eba132c6d081c90cd905de2a78573283a07820bac20b057e28e43718a2681ff05dc0ba40118a7614e4049853b0a720044011802f01fe27b46768c2118be32f4242897f0e82441467e40ff805e14e4008853b0a5a1e7c07f8ca71892081467440ff805e008c29c80110a7614b43cf826f01fe067413281c904c60d7a07fc539002214ec296827504e6)))) (q (q (ReplayFast.packedGroup 6 0xdc44898d1f0eca068c0a887a080ab18341938055001e0c9c079836d12261d943d0860d064e0db4062825b06e2182c0a881a30476008c46c405584be049c0d2400f896a0c9c06d80e31232008c09a87e5001e0c2c9aa834b00aa1baa09ac0231232038c1cb80c304321ac421741318902009208bc117001104a60948cb70321026604c81fe822f32bc2228116825710ac0124129849a3f5493b86848243110c0be4109841a0092078c38b0049039e1c58d0281b311142ee812a81ab0e34012406f80de0f7c01240cf8c2e3442066c16109c5032e5fb80cb21da2fd2045c38d0115032e29c8bf900f61e0c8828bf6800300043d7406b800201aa061c0010f6102ee00085248167000436340af800207ca051c0010211026600081e8812b000430e408785822f4a02bc1cd033100a606f81ea801f23449c8881701862d9a004c0570a72015c0438009001e02540128029084e20b42158bfc8053021c0048bff0012021c014809900d100a60148009010e2c5402b800f1a1e14cc21f811118010266043800917e2015c04c8029162a02540128c4717fa14cc2518c0116fa0d3c19f8704810f028c02b803708fa02540078327004a021c0cb945301a23184196842b04e20262043c095004a0e2c2278057001e0c9c1888371010e0e5c15a81fb227d028e02b80db001d01c627f80248053015c29c80291762158c66b82388053015c04a8029006e11f401280b328361b34351807116fe31ba038c001001e00a402b80a30a1e0254038830d064e12dc2108581097202bc8ff40b3812a07f401240a380ae021c04a80250a66331c0fe8bb280e30c3401b8327036624b431f836a805300240388c01012a009402b81a7061e2fc425c8028812b14fc02b408d8bfe0302038c53300ad00260048099005717fc34c400980124e6404c4009801200ac02b40098012069c02b4009813201c4043808d00ae00242ec84850a661c24663854318dd023602b808b8a7e0092043c53900ad01c602b8539197d015e04c80711e3e015a038c071001e15f46644071a34e015a031c5630bfe4a1a02cc5650fa1003e04c8059005e018c0438ccb034e00ac2998cc70bbe003c03883350e21021e04c85ff00e208e2007c07100c601640078c05034e2c54017853317fe0704600407584161fb2038c00f00e22df4007805900c630140d38b15013214cc5188169180101c6031807500b2158c03840758a7201d42998563198d01d604c80750ac629a203ac059034e021c03a939912e1021e9cc8b0080eb01640d380750ac600aa03ac5d706660b04333820b0fda06141254073871e0092031c09900c6234478f8cc880e300bc6654063805e016603180590a7201c44e68cbf00e62d441c1809880e714e465f81c90e1231bc004811d259d01c602c80990bfe01c438485330a7e009411c855d00e631cc04c838f030e272c27289ce80e7318405189bc80e302642ff80710d6e2332038c56300e246f44b8407180b2018c04c85ff0c12192c35d86cf00e22af45a7407181324b742998dc916a5018e02c8539001e26545fe8bff013217fc601855d0c961c7c0318069023a371c5f84063801e016429c8bff013217fc601855d0c121adc38491bd162901660078059180a003c1098c0280b3016466182131981016602c805780ae2eda02cc0590022189c04c405999ae01ec3c1865f001e01642ae89d1039204d406c4059801e01ec3c586ab139a072409a84ca80af090c59f855f19a9003e00780710132173c065400f80ea065c29f802500b20c3425c8533001e31846388029874e47ba007c03708fa065c29f8025001e026403a8029071e061c031400f806e11f403a81970a7e009401480730012021c02b811d001d021e29c8bb08053272c068806d0a7200a465f4075834e0162038c071014a0162038cbb701e22cfa02cc07100b2234440b8b5080b301c402c858680e301c402c8b57004603c49a58d9480e302640118817005e2d3c5498385092214ec0124059806e128c29c805900e201cc64c8b51092a2732039c1970a7231ba038c197062201cc59b80990bfe14cc63881d5158e0c940388a5080e7016404c853f004a00dc23e838f1e2a018e4de84e50a66273a02cc1970a7e00944e58b4f01a2063464b402b8a722d42007c5391399002629c8c98800300240078073010e0024015815100ea0094031847d00021ddc0a586b1006a389c6a980591b6236146fb80d5098a02340c58120810f00940318009010e3a7c74c83b725fe3a5a043c02500c60eec74c4073800218442d64063801200ac2a780091c56055c721402b801e0004308858e801f0024007815700e63bac007800902ae05440a5807300c6306c1ed861309ba00ac2e388a118fe329a039c009001e184430a80730b9207ec0228c0702a200040e7814b01ca3a3411b80630b4e16bc3c38309017501ce031800907ba021c08c800f0012052c0394087801e00240a88d8480c7018c03ac8ab0011018e00486b10012003c0a88157004a00ac30986150b8e172c0d48d851bee354c721818b1786022a015c0630846000430a80750056021c478407580c6025408c80b30176003c00480750296108c2d385af0f0e0c2411b829b019a06f43f381308177002403a800f0296055c00086150b8e1b0c47081288167025401280b3001e00240ab88ab1c85) (q (ReplayFast.packedGroup 6 0x73c093815f1e0900560d18069002a04d2094c11d025103ce0798f530216477a079c02501e63d520c7c18f207905ee0bd8176836b474c09691d48363158c94341a581563d520c4c7391be602ac0c4419f82620cda0afc15f023a05a20b7c3330e221654938816e832b50d426e418f9e0e04b481f417b823a055a0b6c2090ca505864e0898513c20dcc4cb4025876a009209ec3bb004904b61dc802482170ef401240f7877e0092079c3c30049035e1e28024818b0edc01240ab878e0092053c3a7004902562428024811b122c01240678a720252032c4fd02c100d60c6852d03b2035c09e4021834a07240c9401b81da109c97f8041006a14cc2c1858d07b61ddc2a780250d62007c00d80210086029c01b80650f8e4c9438c843d25ee18b447a817b15fe16fc32d87290361019621392ff008200d429985830b1a0f6c2a78777003e029c01b80250a72019c032808d015603cc3e2803701ee03141529155071e3042062c0c515c903de03482a5159103ce0128539090204b403440ab806e0e9c079915b090201a415280aa81e70e9c89a40ab82162a3a046c025011a0e9c0cf9150811b29ec52b838f09024552032c041006a14cc1ed80250a720194055853901e629840468a6681e714e44f98a0914aa02be273818e80cb14e402080350a66160c2c6842725fe0f6c2a78777003e029c057803701e6019407b812d9592320c15282fb226503ce29c8041006a14cc2c1858d084e0f6c2a78777003e029c01b821f01e604b401292ff168a082c1c59118825b2d945728cf126fa3042079c427008200d429985830b1a0f6c2a78777003e029c01b8025071e089403380f30ac644c43a986a5019608a454840f380ce042a057c0370eee007c10f83db004a02bc0798253019603dc2458ca316861cac56840f798ca2b143958b3481e70f6c01289f5149e298452f8565025903161c79154815f153c129915b22ce145c89040a7843e0094033847d0bf2053424f84a3014e1fd412940a78fea14e40538b65018a320c6788267032a0cb41b78c10814f029c6478b3b01a2240413340a79e860e3c1074035848e010429c85330b1a0f6c3bb854f0d62015400f801b003a00d402180cf0d361f046d380af02ba4bfc073834f0d62009407680a725ee18b40bc81431cb61ca400489bf270626ba073c0250206066c4c182ab04ad029e07984c50d62019c89e814b09ba37d40da8e5b014e3f8c3c890ea814f0094053914b01ce042c17d40f3833e452a057c777003a0f6c25185f9093e4bfc00580f3012637d405740f3869e009432d8c0f014d02be1a7862d02f2024c32d91da80831794299858d07b61ddc020854f0d62007c18782690d3615d40a6844b1261010629c81fb0a6616341ed81a7061e01040638a03228d010618785e50aea053423e8709004a010400e801f03f60874498837b274e02bc04080f706a603cc0bc80931362256c4b0883f12bd03de02180410376001c049895515ea2cfa056c11709ce4342055c9fb142229ec52b838f0155029e4b9894d0416276a052d0f90bf2442a050cb3f00d9025629f877080470b0415f816c802700440fa400f83b615ac15a80a10b1e0a7400780b5085220a2007c2b50ad602842c7856f0046004c01e81e9012a003c08b832515d208ac293816e814302540078325056a15ac21d8ae904b2112a04ac013012a109c01e802303d2002408b816f1bda1d4434e80f6812b004c011803d072e0154253806e80ab0c94011856b00fe097201ec0a5064a01545bb816f0026076c13b8009064a0ad41ac856b048e4d44489803d0d6219141ff83ef0a2a09e402e83e727ce0d440e1405580aa004c19282b5004615ac0ed80a70b1e20dc056809501424d42056c837064a026c05680b504c102b601282a908c602b2053c1db0026029a056c46708aa2442053c913260e10f2050c6b10f41004e0b785350046045c274801301420772009c2b5064a15ac00992cd08722ba411585350046045c05680a18ca20762009c53503be076c3da8a9d056a20a41858023022e15bc0f588c30eae004c28e80a70141077e2188bbf03b5077602a800903ba1542053c023022e13a405384c5056a15ac0048f4f09720f9418591f482fb077c01240a780120f942af80a703ee061c0be8445057e0ac20fbc3d30e2107d608b81cf0d3105be0938b3f02dd049e0938011039504a60e4812880f701ec439411780f6045a043c07b010d029e03d80a6827b01ec09e40a180f60282041c07b010507ce03d850283d701ec3cf41e980f61f920eec07b17a1076603d85c283ab01ec1e441cf80f64d2a0e5c07b2685071e03d8bac838301ec5c341bd80f630320d9c07b13b1069603d8962834701ec566419980f62b8a0c9c07b1569064603d8c20831b01ec5e9418780f632f20c2c07b19d905f603d8b7482ef01ec64a416f80f62f3a0b6c07b161505a603d8ba282c301ec4ce415f80f6262a0abc07b13d9053e03d8ad4828f01ec4e3414580f6296a09ac07b1371049e03d81c6820b01ec0178391022d006611b801881bf037c082407f8d6215cc03f40e393820474632407b81c6004411a807b024e14ec0128ae10f161aac10a4127805e038e468807b0f0a002412187cb0abe2f1202ac0550839036e2b18226818b14e466d4055801e0c9c305860d00aa0ad413580f306da) (ReplayFast.packedGroup 6 0x302208ac00706a9041e0038c10820b001c58c40d98bf2003a067c575001d032e0038aae817f001c55640bd800e3052056c497001d02a688f8d1722710296252800e814714dc007404f801e078c027890b017a1794051408f801e14fc007808f014a413407b8f0d14c602d405c80a908f212ec82a40a9814a133c81840a5801e411c04780c52099022e02c839680ff0294045807f001d0296007830f007d0286003847f0195027600380ca807f003c29f800f0a72003c04e800b00ba450c050849f1b3a07ec8f1824723d601c41ba814d02a61ac4022909120823fdc87e81ff01ea00fc66781d702d9027600791430a66027423740a1a3d6003c8fb80f71eae03148f1853914c602d405c80cd098247e202dc00f08fa17e405281ed025a43da02cc49f001d015647b800f0a7e003c0508a5d093e299c02a8a79097202a4500809523fa0c3c50b82bf00b2016a054c00f014229740548953083a16ec68740a9800e003c54485391502157447b80a114ba015453c8a3b0e461c2431540a194ce015453c844108fe00bc47b91371501015647b802f1502158c02a8919005e2a042b180550142059c52e40a1801e00bc54080d5151213a40d38a17057e299c2f0819e8137128c007405b8a722a0202ac95300b6003c3848a1714ce002402a853315090216007853919c203540078085195214e467087090a6629e45b18ce702fe491c053820b0eae147a042c00f0a723384068807301b61d443a986a30d6e46f41678b630b4617941878f3508a5015630180d88037003c02a80851682006c29c85331912323c088844500110216042808b800e4e640344085801e015403fc53900562ce202ac00f00aa069c0684055800e003c00d803b012a01a42998aa30e821d0c97486d5012a506c1678b9f014e410a01cc563010900de19987548037006c0ce800e803731b463485ff21c1001e0078311001e14e400780390a7e011c003803708fa01fc054801b0712188c8a087bb205a026c05389db1e2a320a00dc00f015214fc89f80830036450c01291408073003c29f8047000e01fc1ac808b014207ec4908d9d064a015415a8807207a3d4c5b991b10072207c00540a1801e14fc045807f072e44fa045c08b001d027e09980d0813701fc07140878036003a00ec01d02f21de43ba812d1be5020e8a0913f025a3cc2003c00f064e0dc42c68539006e17d403f803b072e14cc003834b0106026c43092fb010e01c204dcde900e1021e35893fc8107003c1938371057202fc01d803703ce01c40a987c2800f003c19383710b1a02fc147853900fe00ec1cb803706ae01c43588153000d01fe0cb800e80f747a48fd802523e1004600891e6809b3c4c7aa80f908ea094a024c049009a3d8406b9208809b03140968f64809348147af80f7240100d67a891d901ee4752009c7e1001d00467ad812d23dd0006007853f001e186c30b804d0a7200042ba85b5006a00441cd8467081204940b14001809a000400787090966117c024801300f5012600784b30a72186c30b807f0972012200ac015001101ee47a815a802b003c01b85330a72015c03d801516b64e6467040158c06005203dcce727322d7202bc6030196302458b88b51815013600784b3097214e40fd8049801e45748b280f7027a3cec00d9162808f14cc0074001801e1c2401a80110a7218342fb853f00010046234846d1c3a00d4008802f022a186c30b858d013d004600784691b66011c008853f001e15d42f285e3097200dc03781e1020e4eec1158057001e00dc1b08103033602548f64011801e011c23684690c1a17dc00880b2808f00ec234861b0c2e00d402385b3189e01bc93c809a808f003c236857500870544037403b8a7e003a01ac00f0a7e1f8c01d846d008600d201dc7e3009a014c067858d001e1f8c0268047096e00241ca8467007615d41c480370e1201240024051a46a490c07b8f7c8093003c3018037025e379c0c481b113c2265c0e989728077003c2fb8162806b0144027804900de1634067402f8a72003a009c45d0c5a01ba007c013001e00d40c980cb03ea159c0c8802f037a00ec03d4035806a002201dc53b03e900d60e5803503ea06340c3803b088a0c740ab403583ea05bc01a40158ac6005203dc12b02f900f67ac91e5025a47b2007c1f50a5a003a00ac0d51131003e0078014804715fc2c74015802a072c59f8034802b005401e81eb03aa073c056401580f600541858023039e049c3e8407b80f6049c09a407b802a049c1938b3f031a0bfc0e340218bfe11042ec8634802b057c03d8015024e073c0b4865f0f4a0634010806c802b049c00a86b7010606342ff8608810718143044015a83600bc08b818d0bfe0054093928680f706442ff8069002a049c065844100f600bc42581bc80f717fc0939287022d005600a81910bfe049c7da81c0802b00540af8168802b00541c88011022d005600a812700f6020c08b80731232049c0504083805e020a03dc1cf0cbe1e943e88b3f010e00860bb81c6802b049c0098015020a01ec01081291e0a17fc2ce814502ae11fc4634129824e05ec2ff865f0f4a04a2010c1f300424b3c0a741298252051c0ab8177a61a06b2082c105002905162ff818680f706142ff81b30332049c03d867304062f3408b40158026051400a817682bf049c59f4135967e))) (q (ReplayFast.packedGroup 6 0x1c009850f0bfe059c5b3801500122d9c08085ff003e2a5411c401f969210744bb8037161100560608b3c8027004c01d850f0ae200140038015121600bc5b3802300ce007a011cb670a1e242c0ff8053003f035416e4015801a00bc0204013800e00142b885770af200ec006801f0022004c35880870046029c00a90e720ee3f7c0698210804740bc87190731fb603d406981af043500562878517014e04f4054801521ca03fc83a401f9e66029c5a440058aee15e42eb802500460cd4002805d0416007a011c0230222003401182bf087e009c034800108d611a408c8389109e1c0a013c4410139009605780238ae24e64017812e803f007c31787bd1fa206bc014401f8c861eb495f4005857e0cd41734003800a000a00ec0fd000500660ab80028027052c001401182a2000a007c1450005003606c8002801711fc0084007828e000e013809b008e009c0528059002600640018027014a020a001c007004e053405286b1003204d4001816d060639342de82c901221d3434d80b701022474007803f004a04ac05f4003803a05a401380a5024610f401f86b1000e053448e8077003e2f64005814f02a60b5c0bd80c70356000c58980e10046161403d8417050e0034849401d8032009c05286b1000e05340b4891d00ee007c017813517b20c140a7815300b2185c30c81a9022615ac2c5809323ce4c7404087b8803300bc01a8007004e102409a8e8d0032029402c8d9d01e600c40a4818f00b60114025814108fa00cc00e8545013e038c032816106b609c2022c027000e102409a8e8d003206044908059089a026201ac02700b213dc4908409089a001c27b8409004e04d474680190302029402c8d9d00e2163404c804b006205240a08033003a019401a8169024610f201ac17100be01cc5e3403380961c02018c007004e102409a8e8d003206044908159000e01e409a80bb009e0dea012c171004a017a008d2c52535001e0238027014a001c0088033024a06240184033805e022c01340118066001c0178045004e01340fd840902e6004403880330baa18b42c1811500690046013802f02e60adc03892f7002101360178027011600cc003802f008a3ea42c68070808b088410f85d50ee201c2003c02700b200cc052802f072e0114068804d016e03ac9838221001601f4004839100be001a026c02700b200cc052802f072e011406881e100ee007c10f800b00fa0e4489f4045810e04ac01f40038006100c81e403d813a01d412940338136009a018c1b51ea1009e01d804d0066009c0178087086610ec018818309b900ce01384d501b9009e01f803b00a2009c01e81e11d624c045098045005a00ca01ed145027a4502013c08f0076009a01ac00b037e01fc0bb4027808e00d4043803f007a01bc4928026807b00bc020803d009901060f08045005a07fa01ec0870ad6163c27084230d620a7c1344035807a014401f8031005e16342b58583019e01340db85b50866060c1cb8771038a04947d48034807b00f40478041067200bc01d80470ad6043c35882c300c214c4018403d811e02ac09b4031806200f2055c133019d023e09a80ce80ff002c07d80f90a2e3b72013c13d004e477a026c4b903420134043803f027a47ba026c1a1005e011c0678051026a00fc2c185890062074431684551406050c02680f723dd01be01d858d007e014449291e5004a47b202fd1d323620d6c87b405180a206948f64051827a042c7ac403180623d5406b91de8063031407b8f52805b00c401680ed01d603940178051260e01bc0a8807f084a017a03fc02d00de0544000806708e101be01780cf0b6a01bc000877108d101be016804701da01449838031005e1094073806e80bf01bc0b780f100be04c4081405fa446412490d91c3220e400402f840f0316037a037c06f2412483c012920480df01bc90380c5240501be013813d240100b60168051826a051c067402d805e02d401692fb00a210ec066806e80a302d405c84c1008600b405a8143008e02dc11081150172007c07780e900ce012402880e703ca058c081817d032a130c50c8095030d01460b5804907e60622021c05100863de409e8f80808702ac0859238806b062401a4015807e023c01d815102aa00540c284790cde01ba00ac08f008600fc01d8155028e0052021c199008601fc01d8193012a31b2021c193007e023c0aa8043007e0514047803b02a2146423080b31e6e03dc8ac4193807e00ec047815102aa051428c81932446065c23091610167142c0594193811e00fc0aa83890325066601d803f011e0554227808d0326065e26791608327023c021c043007d03c60b7807302f1015e07880688083011c68b4007800e015a007c041001d019e033800e81cf001c0734161800e05820c8c0070335048e0038122831b001c32b40dd81ba003a0b5c00702d50016003800482e705cc0074189800e18aa048c091001d061e00381cc8207001c0814185905a003a0bfc53d001d0196003806482fb001c32d417b800e1a7a0bcc00704ad05de00381ee82df001c4c1416d9262003a0b4c0072851059e003941282c74c94007415f9b76003a0abd36d001d053e00392d6828f0c3c00741458bee003a09ac5e5001d04ce2f1800e825f001c6094129800e28d2034c00700d1049e0038996824b001c1a74117800e) (q (ReplayFast.packedGroup 5 0x143c082820b0012182c00c8179021a395a004c00100720014001800b005e01a400480c30142045a004c005001600440018039005e0414105850f00120294194856b1232043425c91968013000419480690ad6002408680970186045c02b808d02564e02005c02f0002002c008800300d200e4093811d1f7a1b1400082bf00d2143c05e803d001e0082005c00300720032001c02f000e006c00280390006002c009939912e5004e00985d7000e0ca425a862127321e9497486db02ca2c12005c003000e006c002803913c2057c06195030319000e00380110072005c2eb8013000600040048b3916b618842db87a50e66255c1fb83fb00162d1200bc03919c2000401c8c89002e11fc6584017800200e46448007002200244948b690c0604ec15f811f0236005c00e8120802f082c2ef84430c06114c266871b0e3a13b427792af258e1d040f880170fa619fc0ba84ca803b10041fd8d711961006e000801b007200bc00e800716d2177c004813f09d633d200ec001003600e42ff801d25d2197c7de8007005e022200ec013005e00e43d29067000e36845a24011807201540178011000e283a008c02f0252004c95d400f89d604ba002c007000a015401c802f15d602f43b98b68800b00e40098005005e04a400392bb141d0016017800f000a004c2eb8039000e09b4582400d805e0032007c02f00720014006c0070209001600985ff00720afc1058dc1005e0944065400384160cd483384050f4e168411e4001800e00ec02c800100061314092800d09720d84002801d02b618b41a64005800a000c262800d024a12e41b083ed031a003c014400d8006001400084c509720034008891d016200b40ae40118006131425c8005001a00040ad834d016a032421e8042801b000c08180951dda003c23080b322c900160008003098a049423880110972012408180951f02489c0969238800700ec001804702ee00bc0bc84e70322040c2ee80d50d221d243a986750d6e146c0098a288007001401d800d024a008c056800300560092001c0ad0966137423887ff09924bfc0014023813a2d0c9cc8ca8800b003423c806d168632a401780471946094c27380050272297a006c03b0046009c0068001024a007425c8f67242603dc9054027896602b426e802700561ffc2648292805702b409284b3275a06e400783cf005300bc0354027815a12cc092873d276e009648b8048804711e4036860527b6002422280230bf61e9497481f8804702145b1817f0146491c67086e519cd007e023801f0026008c6778013020e157c1744023803e158c9d5401f802600ac00ac04716c9004e0178571000a) (ReplayFast.packedGroup 2 0x3b005e011c00280030012002c0039399000100260018007001233c45b791bd0d9619f406d4009800e001400f800d25760022006c07300c500060008b3a80170004647400980060052002c03b0212000c02381068007001c017800500160ca400180110072)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39155 : (runProg 6 (evenMask 217) (s39155,get4 s39155 0) p39155).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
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
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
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
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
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
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h18 h26 h28 h30 h38 h46 h47 h64 h76 h80 h84 h90 h93 h99 h102 h107 h109 h116 h117 h120 h127 h128
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s39155 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4155 u84 84) u107 107),Z7012,(R u1 Z3 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5072 u84 84) u127 127),(R Z7769 u99 99),(R (R Z916 u84 84) u90 90)⟩,⟨(R u38 Z1936 38),(R Z5627 u109 109),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z6310 u28 28) u80 80),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4392 u93 93) u109 109),(R Z7224 u47 47),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5182 u84 84) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2244,(R Z5773 u127 127),Z2244,Z2244⟩,⟨Z3446,Z6490,Z3446,Z3446⟩⟩,⟨⟨(R u1 Z404 1),(R Z4630 u109 109),(R (R Z7458 u47 47) u80 80),(R u1 Z404 1)⟩,⟨Z1389,(R (R Z5423 u93 93) u109 109),Z1389,Z1389⟩,⟨(R (R (R Z2586 u18 18) u52 52) u58 58),Z5954,(R (R (R Z2586 u18 18) u52 52) u58 58),(R (R (R Z2586 u18 18) u52 52) u58 58)⟩,⟨Z3647,Z6732,Z3647,Z3647⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z4970 u93 93) u107 107),(R Z7605 u99 99),(R (R Z651 u93 93) u109 109)⟩,⟨(R u65 Z1695 65),(R Z5515 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z6110 u80 80),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,⟨Z3858,(R Z6878 u47 47),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4215,(R Z7073 u80 80),(R u65 Z23 65)⟩,⟨(R Z968 u84 84),(R (R (R Z5107 u84 84) u93 93) u109 109),Z7804,(R Z968 u84 84)⟩,⟨(R u71 Z2019 71),(R Z5652 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z6352 u18 18),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z4430,(R Z7274 u99 99),(R u7 Z304 7)⟩,⟨Z1182,(R (R Z5227 u93 93) u109 109),Z1182,Z1182⟩,⟨(R u76 Z2286 76),(R (R (R Z5795 u107 107) u109 109) u127 127),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3509,(R Z6552 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R Z462 u12 12),Z4674,(R Z7497 u18 18),(R Z462 u12 12)⟩,⟨(R Z1471 u30 30),(R Z5442 u127 127),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u116 Z2640 116),Z5988,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3712,Z6774,Z3712,Z3712⟩⟩,⟨⟨(R Z700 u80 80),Z4992,(R (R Z7645 u28 28) u99 99),(R Z700 u80 80)⟩,⟨(R Z1764 u102 102),(R (R Z5547 u93 93) u117 117),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u57 Z2946 57),Z6152,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3880,Z6897,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4314 u93 93),(R Z7132 u28 28),(R u65 Z62 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5130 u84 84) u109 109),(R Z7837 u47 47),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u57 Z2086 57),(R (R Z5683 u109 109) u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3335,(R Z6384 u18 18),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z327 71),(R Z4484 u109 109),Z7320,(R u71 Z327 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5256,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R Z5819 u109 109) u117 117),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3548,Z6610,Z3548,Z3548⟩⟩,⟨⟨(R u76 Z525 76),(R Z4904 u84 84),(R (R (R Z7524 u18 18) u28 28) u99 99),(R u76 Z525 76)⟩,⟨Z1572,(R Z5472 u127 127),Z1572,Z1572⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6026,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3759,(R Z6811 u99 99),Z3759,Z3759⟩⟩,⟨⟨(R u71 Z749 71),(R Z5023 u107 107),Z7707,(R u71 Z749 71)⟩,⟨Z1829,(R Z5570 u93 93),Z1829,Z1829⟩,⟨(R u121 Z2962 121),Z6200,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4050 u84 84),(R Z6929 u47 47),(R Z4050 u84 84),(R Z4050 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4356 u117 117),(R Z7181 u99 99),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1115,(R (R Z5159 u84 84) u107 107),Z1115,Z1115⟩,⟨Z2171,(R (R Z5753 u107 107) u109 109),Z2171,Z2171⟩,⟨Z3385,Z6434,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z343 7),Z4582,(R (R Z7399 u18 18) u80 80),(R u7 Z343 7)⟩,⟨Z1359,(R Z5294 u117 117),Z1359,Z1359⟩,⟨(R (R Z2505 u80 80) u128 128),(R Z5842 u127 127),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3595,Z6674,Z3595,Z3595⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z4933 u117 117),(R Z7557 u18 18),(R (R u76 Z597 76) u80 80)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5492,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2781 62),Z6068,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3803,(R Z6849 u99 99),Z3803,Z3803⟩⟩,⟨⟨(R u1 Z830 1),(R Z5046 u127 127),(R Z7742 u28 28),(R u1 Z830 1)⟩,⟨Z1871,(R Z5597 u127 127),Z1871,Z1871⟩,⟨(R u57 Z3034 57),Z6248,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R Z4108 u117 117),(R Z6961 u28 28),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4171 u84 84),(R Z7024 u47 47),(R u1 Z7 1)⟩,⟨Z924,(R Z5092 u84 84),(R Z7778 u99 99),Z924⟩,⟨(R (R u38 Z1950 38) u46 46),Z5632,(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R Z6320 u80 80),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4404 u93 93),(R Z7241 u99 99),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2250,(R Z5778 u127 127),Z2250,Z2250⟩,⟨Z3469,(R Z6508 u99 99),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4635 u109 109) u117 117),(R (R Z7469 u80 80) u99 99),(R u65 Z421 65)⟩,⟨Z1393,(R (R Z5427 u93 93) u117 117),Z1393,Z1393⟩,⟨(R u116 Z2599 116),Z5962,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3656,Z6740,Z3656,Z3656⟩⟩,⟨⟨Z657,(R (R Z4975 u93 93) u117 117),(R Z7612 u99 99),Z657⟩,⟨Z1712,(R (R Z5520 u93 93) u127 127),Z1712,Z1712⟩,⟨(R u120 (R u116 Z2916 116) 120),Z6118,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,⟨Z3862,Z6885,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4224 u109 109),(R Z7078 u80 80),(R u65 Z28 65)⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z5114 u84 84) u93 93) u127 127),Z7814,(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨(R u38 Z2031 38),Z5667,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z3317,(R Z6360 u18 18),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z314 7),Z4450,Z7289,(R u7 Z314 7)⟩,⟨Z1203,(R (R Z5234 u93 93) u127 127),Z1203,Z1203⟩,⟨Z2313,(R (R Z5801 u107 107) u127 127),Z2313,Z2313⟩,⟨Z3519,(R Z6568 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u76 Z479 76),(R Z4689 u127 127),(R Z7504 u18 18),(R u76 Z479 76)⟩,⟨(R u126 Z1546 126),Z5447,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u116 Z2648 116),Z5998,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3718,(R Z6788 u80 80),Z3718,Z3718⟩⟩,⟨⟨(R Z704 u80 80),(R Z4998 u117 117),(R Z7657 u47 47),(R Z704 u80 80)⟩,⟨Z1779,(R (R Z5552 u93 93) u107 107),Z1779,Z1779⟩,⟨(R u121 Z2950 121),Z6168,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3884,(R Z6903 u18 18),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4319,Z7148,(R u65 Z66 65)⟩,⟨Z1079,(R (R Z5134 u84 84) u117 117),Z1079,Z1079⟩,⟨(R u121 Z2117 121),Z5691,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3352,(R Z6398 u18 18),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z331 71),(R Z4498 u117 117),Z7334,(R u71 Z331 71)⟩,⟨(R u121 Z1276 121),Z5272,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z5824 u109 109) u117 117),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3566,Z6628,Z3566,Z3566⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4912 u84 84) u107 107),(R (R Z7530 u18 18) u28 28),(R u76 Z576 76)⟩,⟨Z1584,(R (R Z5477 u107 107) u117 117),Z1584,Z1584⟩,⟨Z2731,Z6034,Z2731,Z2731⟩,⟨Z3775,Z6821,Z3775,Z3775⟩⟩,⟨⟨Z774,(R (R Z5028 u107 107) u127 127),(R Z7714 u99 99),Z774⟩,⟨(R Z1839 u52 52),(R (R Z5577 u93 93) u117 117),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6212,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4068 u93 93),(R Z6937 u80 80),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨Z160,(R Z4367 u127 127),(R (R Z7199 u47 47) u80 80),Z160⟩,⟨Z1123,(R (R Z5166 u84 84) u109 109),Z1123,Z1123⟩,⟨Z2183,(R (R Z5757 u107 107) u117 117),Z2183,Z2183⟩,⟨Z3412,Z6448,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z364 71),(R Z4594 u107 107),(R (R Z7413 u28 28) u80 80),(R u71 Z364 71)⟩,⟨(R Z1364 u28 28),Z5301,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2512 57),(R Z5848 u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3610,Z6688,Z3610,Z3610⟩⟩,⟨⟨Z609,Z4953,(R Z7568 u28 28),Z609⟩,⟨(R Z1654 u128 128),(R Z5498 u127 127),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6076 u99 99),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3809,(R Z6856 u99 99),Z3809,Z3809⟩⟩,⟨⟨(R u65 Z847 65),(R Z5052 u117 117),(R Z7747 u28 28),(R u65 Z847 65)⟩,⟨Z1888,Z5612,Z1888,Z1888⟩,⟨(R (R Z3069 u107 107) u127 127),Z6264,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,⟨(R Z4119 u127 127),(R Z6972 u28 28),(R Z4119 u127 127),(R Z4119 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4186 u84 84) u127 127),Z7055,(R u1 Z15 1)⟩,⟨Z940,(R Z5097 u84 84),(R Z7788 u47 47),Z940⟩,⟨(R u7 Z1987 7),Z5638,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3204 126),(R Z6330 u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z268,(R (R Z4408 u93 93) u117 117),(R Z7252 u28 28),Z268⟩,⟨(R u71 Z1165 71),(R Z5213 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2259,(R Z5784 u117 117),Z2259,Z2259⟩,⟨Z3473,(R Z6524 u47 47),Z3473,Z3473⟩⟩,⟨⟨(R u65 Z428 65),(R Z4644 u109 109),(R (R Z7483 u47 47) u80 80),(R u65 Z428 65)⟩,⟨(R u76 Z1439 76),Z5433,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2625,(R Z5970 u80 80),Z2625,Z2625⟩,⟨Z3677,(R Z6750 u18 18),Z3677,Z3677⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4981,(R Z7617 u99 99),(R (R Z678 u30 30) u46 46)⟩,⟨(R u38 Z1729 38),(R Z5525 u93 93),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u57 Z2938 57),(R Z6130 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3868,Z6889,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4236,(R Z7090 u18 18),(R u65 Z33 65)⟩,⟨Z1038,(R (R Z5119 u84 84) u109 109),(R Z7822 u99 99),Z1038⟩,⟨(R u120 Z2062 120),(R (R Z5672 u107 107) u109 109),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3321,(R Z6366 u18 18),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z318 71),Z4462,(R Z7298 u80 80),(R u71 Z318 71)⟩,⟨(R u120 Z1212 120),Z5242,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2320 u46 46),(R (R Z5806 u107 107) u127 127),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3525,Z6584,Z3525,Z3525⟩⟩,⟨⟨Z509,Z4702,(R Z7513 u18 18),Z509⟩,⟨Z1555,Z5452,Z1555,Z1555⟩,⟨(R u116 Z2695 116),Z6006,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3733,(R (R Z6796 u18 18) u28 28),Z3733,Z3733⟩⟩,⟨⟨(R u7 Z713 7),(R Z5013 u109 109),(R Z7689 u28 28),(R u7 Z713 7)⟩,⟨Z1791,(R (R Z5560 u93 93) u109 109),Z1791,Z1791⟩,⟨(R u121 Z2954 121),(R Z6178 u18 18),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z3923,Z6920,Z3923,Z3923⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4334 u107 107),Z7158,(R u65 Z70 65)⟩,⟨(R (R Z1101 u18 18) u30 30),(R (R Z5149 u84 84) u109 109),(R (R Z1101 u18 18) u30 30),(R (R Z1101 u18 18) u30 30)⟩,⟨Z2151,Z5696,Z2151,Z2151⟩,⟨Z3359,(R Z6410 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z335 7),(R Z4554 u107 107),(R (R Z7359 u28 28) u47 47),(R u7 Z335 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5278 u107 107),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5830 u109 109),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3572,(R Z6638 u99 99),Z3572,Z3572⟩⟩,⟨⟨(R u76 Z586 76),(R Z4919 u84 84),(R (R Z7539 u18 18) u99 99),(R u76 Z586 76)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5482 u109 109),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2740,(R Z6044 u80 80),Z2740,Z2740⟩,⟨Z3782,(R Z6839 u28 28),Z3782,Z3782⟩⟩,⟨⟨(R Z781 u12 12),(R (R Z5032 u109 109) u117 117),Z7729,(R Z781 u12 12)⟩,⟨Z1857,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1857,Z1857⟩,⟨(R u57 Z3020 57),Z6220,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨Z4084,(R Z6942 u80 80),Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4376 u93 93),(R (R Z7205 u18 18) u28 28),(R Z166 u12 12)⟩,⟨Z1127,(R (R (R Z5171 u84 84) u109 109) u127 127),Z1127,Z1127⟩,⟨Z2188,(R Z5763 u109 109),Z2188,Z2188⟩,⟨Z3424,Z6460,Z3424,Z3424⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4606 u107 107) u117 117),(R (R Z7420 u47 47) u80 80),(R Z386 u80 80)⟩,⟨Z1373,(R Z5306 u127 127),Z1373,Z1373⟩,⟨(R u121 Z2535 121),(R Z5856 u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3615,Z6700,Z3615,Z3615⟩⟩,⟨⟨Z621,(R Z4958 u109 109),(R Z7589 u28 28),Z621⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5504 u117 117),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2836,Z6084,Z2836,Z2836⟩,⟨Z3824,Z6862,Z3824,Z3824⟩⟩,⟨⟨(R u65 Z854 65),(R Z5061 u84 84),(R (R Z7753 u28 28) u99 99),(R u65 Z854 65)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R Z5617 u107 107) u109 109),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6280,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨(R Z4123 u84 84),(R Z6985 u99 99),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4199 u93 93),(R Z7061 u99 99),(R u65 Z19 65)⟩,⟨Z956,(R (R Z5102 u84 84) u93 93),(R Z7798 u99 99),Z956⟩,⟨(R u71 Z2007 71),Z5645,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3208 126),(R (R Z6338 u47 47) u80 80),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4418 u93 93) u127 127),Z7267,(R Z296 u102 102)⟩,⟨(R u71 Z1172 71),(R Z5218 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u76 Z2281 76),(R (R Z5790 u107 107) u109 109),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3501,(R (R Z6542 u28 28) u99 99),Z3501,Z3501⟩⟩,⟨⟨Z440,Z4650,(R Z7493 u18 18),Z440⟩,⟨Z1461,Z5437,Z1461,Z1461⟩,⟨Z2633,Z5978,Z2633,Z2633⟩,⟨Z3696,Z6759,Z3696,Z3696⟩⟩,⟨⟨Z687,Z4986,Z7629,Z687⟩,⟨(R Z1760 u102 102),(R Z5530 u93 93),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u57 Z2942 57),Z6140,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3876,Z6893,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4248,(R Z7104 u47 47),(R u1 Z37 1)⟩,⟨Z1049,(R Z5125 u84 84),(R (R Z7827 u47 47) u99 99),Z1049⟩,⟨(R u120 Z2075 120),(R (R Z5676 u107 107) u117 117),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3326,(R (R Z6376 u18 18) u99 99),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z322 71),Z4474,(R Z7303 u80 80),(R u71 Z322 71)⟩,⟨(R u120 Z1228 120),Z5248,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R Z5812 u107 107) u117 117),(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3534,Z6600,Z3534,Z3534⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4718 u117 117) u127 127),(R Z7517 u18 18),(R Z518 u12 12)⟩,⟨Z1563,Z5467,Z1563,Z1563⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6014,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3739,(R Z6802 u18 18),Z3739,Z3739⟩⟩,⟨⟨(R u71 Z742 71),Z5019,(R (R Z7694 u28 28) u47 47),(R u71 Z742 71)⟩,⟨Z1822,(R (R (R Z5565 u93 93) u109 109) u127 127),Z1822,Z1822⟩,⟨(R u121 Z2958 121),Z6188,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z3947,(R Z6925 u99 99),Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4344,(R Z7173 u80 80),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1107,(R (R Z5153 u84 84) u117 117),Z1107,Z1107⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5701 u127 127),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3376,(R Z6422 u99 99),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z339 7),Z4566,(R Z7378 u99 99),(R u7 Z339 7)⟩,⟨Z1352,(R Z5287 u109 109),Z1352,Z1352⟩,⟨Z2491,(R (R Z5837 u109 109) u127 127),Z2491,Z2491⟩,⟨Z3589,Z6656,Z3589,Z3589⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4925,(R (R Z7547 u18 18) u99 99),(R (R u76 Z593 76) u80 80)⟩,⟨Z1606,(R (R Z5487 u109 109) u127 127),Z1606,Z1606⟩,⟨Z2745,Z6056,Z2745,Z2745⟩,⟨Z3787,(R Z6844 u28 28),Z3787,Z3787⟩⟩,⟨⟨(R u1 Z823 1),Z5040,(R Z7737 u28 28),(R u1 Z823 1)⟩,⟨(R u116 Z1861 116),Z5591,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u57 Z3030 57),(R Z6236 u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R Z4092 u109 109),(R Z6950 u18 18),(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4387 u93 93) u107 107),(R (R Z7212 u18 18) u47 47),Z194⟩,⟨(R u7 Z1135 7),(R (R Z5177 u84 84) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2210 u47 47),Z5768,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3430,Z6476,Z3430,Z3430⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4618 u107 107) u127 127),(R (R (R Z7446 u28 28) u80 80) u99 99),(R u1 Z395 1)⟩,⟨Z1379,(R Z5418 u93 93),Z1379,Z1379⟩,⟨(R (R Z2581 u52 52) u58 58),(R (R Z5865 u117 117) u127 127),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3620,(R Z6716 u80 80),Z3620,Z3620⟩⟩,⟨⟨(R Z646 u93 93),Z4964,(R Z7593 u28 28),(R Z646 u93 93)⟩,⟨(R u1 Z1672 1),(R Z5511 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2843,Z6100,Z2843,Z2843⟩,⟨Z3835,(R (R Z6866 u47 47) u99 99),Z3835,Z3835⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5067 u84 84),(R (R Z7760 u28 28) u47 47),(R (R Z911 u84 84) u90 90)⟩,⟨(R u38 Z1928 38),(R Z5623 u107 107),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u116 Z3117 116),(R (R Z6296 u18 18) u80 80),(R u116 Z3117 116),(R u116 Z3117 116)⟩,⟨(R (R Z4136 u84 84) u93 93),(R Z7002 u99 99),(R (R Z4136 u84 84) u93 93),(R (R Z4136 u84 84) u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4160 u84 84) u109 109),(R Z7016 u99 99),(R u1 Z4 1)⟩,⟨Z917,(R (R Z5088 u84 84) u93 93),Z7771,Z917⟩,⟨(R u38 Z1937 38),(R (R Z5628 u109 109) u117 117),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z6312 u28 28) u80 80),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4396 u93 93),(R Z7228 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5185 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2245,Z5774,Z2245,Z2245⟩,⟨Z3451,Z6492,Z3451,Z3451⟩⟩,⟨⟨(R u1 Z405 1),(R Z4631 u109 109),(R (R Z7461 u80 80) u99 99),(R u1 Z405 1)⟩,⟨Z1390,(R Z5424 u93 93),Z1390,Z1390⟩,⟨(R u116 Z2589 116),Z5956,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3649,(R Z6733 u80 80),Z3649,Z3649⟩⟩,⟨⟨Z652,(R (R Z4971 u93 93) u109 109),Z7607,Z652⟩,⟨(R u65 Z1703 65),(R Z5516 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z6112 u80 80),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,⟨Z3859,Z6880,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4216,(R Z7074 u80 80),(R u65 Z25 65)⟩,⟨Z976,(R (R Z5110 u84 84) u93 93),Z7808,Z976⟩,⟨(R u71 Z2023 71),(R Z5663 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3233 u64 64),(R Z6354 u18 18),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4434 u107 107),(R (R Z7275 u47 47) u99 99),(R u7 Z306 7)⟩,⟨Z1187,(R Z5230 u93 93),Z1187,Z1187⟩,⟨(R u76 Z2287 76),(R Z5796 u107 107),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3512,(R Z6554 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u76 Z467 76),(R Z4679 u117 117),(R Z7501 u18 18),(R u76 Z467 76)⟩,⟨(R Z1472 u30 30),Z5444,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u116 Z2643 116),(R Z5990 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3713,(R (R Z6783 u28 28) u80 80),Z3713,Z3713⟩⟩,⟨⟨(R Z701 u80 80),(R Z4993 u107 107),(R Z7646 u28 28),(R Z701 u80 80)⟩,⟨Z1767,(R Z5549 u93 93),Z1767,Z1767⟩,⟨(R u57 Z2947 57),Z6154,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3881,(R Z6898 u47 47),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4315 u93 93),(R Z7145 u99 99),(R u65 Z63 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5131 u84 84),(R Z7843 u47 47),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u57 Z2089 57),(R Z5685 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3339,(R Z6386 u18 18),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z328 71),Z4486,(R Z7322 u28 28),(R u71 Z328 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5257 u127 127),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R Z5821 u109 109),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3550,Z6614,Z3550,Z3550⟩⟩,⟨⟨(R Z545 u107 107),(R Z4906 u84 84),(R (R Z7526 u18 18) u28 28),(R Z545 u107 107)⟩,⟨Z1574,(R Z5474 u107 107),Z1574,Z1574⟩,⟨Z2722,Z6028,Z2722,Z2722⟩,⟨Z3760,Z6813,Z3760,Z3760⟩⟩,⟨⟨(R u71 Z751 71),(R Z5024 u107 107),Z7708,(R u71 Z751 71)⟩,⟨Z1831,(R (R Z5571 u93 93) u127 127),Z1831,Z1831⟩,⟨(R u121 Z2963 121),Z6204,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4052 u84 84),Z6931,(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4362,(R Z7189 u80 80),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1116,(R (R (R Z5161 u84 84) u107 107) u117 117),Z1116,Z1116⟩,⟨Z2173,(R Z5754 u107 107),Z2173,Z2173⟩,⟨Z3386,Z6436,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z344 7),(R Z4586 u127 127),(R (R (R Z7404 u18 18) u80 80) u99 99),(R u7 Z344 7)⟩,⟨Z1360,Z5296,Z1360,Z1360⟩,⟨(R (R Z2506 u80 80) u128 128),(R Z5843 u117 117),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3596,Z6676,Z3596,Z3596⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z4935,(R (R Z7558 u18 18) u47 47),(R (R u76 Z598 76) u80 80)⟩,⟨Z1633,(R Z5493 u127 127),Z1633,Z1633⟩,⟨(R u62 (R u38 Z2789 38) 62),Z6070,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,⟨Z3805,Z6851,Z3805,Z3805⟩⟩,⟨⟨(R u65 Z840 65),(R Z5047 u117 117),(R Z7743 u28 28),(R u65 Z840 65)⟩,⟨(R u38 Z1876 38),(R Z5608 u107 107),(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R u121 Z3046 121),Z6252,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨Z4114,Z6962,Z4114,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4174 u84 84) u117 117),(R Z7028 u47 47),(R u1 Z12 1)⟩,⟨Z926,(R (R Z5093 u84 84) u107 107),(R (R Z7779 u47 47) u99 99),Z926⟩,⟨Z1977,Z5633,Z1977,Z1977⟩,⟨(R u126 Z3197 126),(R (R Z6322 u80 80) u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z247,(R (R Z4405 u93 93) u117 117),(R Z7245 u47 47),Z247⟩,⟨(R u71 Z1158 71),(R (R Z5192 u84 84) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2253,(R Z5779 u117 117),Z2253,Z2253⟩,⟨Z3470,Z6512,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4636 u109 109) u117 117),(R (R Z7470 u80 80) u99 99),(R u65 Z422 65)⟩,⟨(R u76 Z1426 76),(R Z5429 u93 93),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u116 Z2602 116),Z5964,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3658,(R Z6741 u99 99),Z3658,Z3658⟩⟩,⟨⟨Z663,(R Z4977 u93 93),(R Z7613 u99 99),Z663⟩,⟨(R u38 Z1723 38),(R Z5522 u93 93),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6120,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,⟨Z3863,(R Z6886 u80 80),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4226,(R (R Z7079 u47 47) u80 80),(R u65 Z29 65)⟩,⟨Z1023,(R Z5115 u84 84),(R Z7818 u99 99),Z1023⟩,⟨(R u38 Z2041 38),(R Z5668 u117 117),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z3318,(R (R Z6362 u18 18) u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z315 7),(R Z4454 u117 117),(R Z7291 u47 47),(R u7 Z315 7)⟩,⟨(R Z1205 u56 56),Z5237,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z5802 u107 107),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3521,Z6572,Z3521,Z3521⟩⟩,⟨⟨(R u76 Z481 76),(R Z4691 u127 127),(R Z7506 u18 18),(R u76 Z481 76)⟩,⟨(R (R Z1547 u90 90) u93 93),Z5448,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R Z2665 u99 99),Z6000,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3719,(R Z6789 u80 80),Z3719,Z3719⟩⟩,⟨⟨Z705,Z5000,(R Z7668 u99 99),Z705⟩,⟨Z1782,(R (R (R Z5555 u93 93) u107 107) u117 117),Z1782,Z1782⟩,⟨(R u121 Z2951 121),Z6172,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3885,(R Z6910 u99 99),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4322,(R Z7149 u47 47),(R u65 Z67 65)⟩,⟨Z1080,(R Z5136 u84 84),Z1080,Z1080⟩,⟨(R u121 Z2119 121),(R Z5692 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3353,(R Z6400 u18 18),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z332 71),(R Z4500 u117 117),(R Z7340 u47 47),(R u71 Z332 71)⟩,⟨(R u121 Z1277 121),(R Z5273 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z5826 u109 109),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3568,(R Z6632 u99 99),Z3568,Z3568⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z4913 u84 84) u109 109),(R Z7531 u18 18),(R u76 Z580 76)⟩,⟨Z1585,(R Z5479 u107 107),Z1585,Z1585⟩,⟨Z2732,Z6036,Z2732,Z2732⟩,⟨Z3776,Z6824,Z3776,Z3776⟩⟩,⟨⟨Z778,(R Z5029 u109 109),(R (R Z7715 u47 47) u99 99),Z778⟩,⟨(R Z1844 u52 52),(R Z5579 u93 93),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6214,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨Z4074,(R Z6938 u80 80),Z4074,Z4074⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4371 u93 93),(R Z7202 u18 18),(R Z162 u12 12)⟩,⟨Z1124,(R (R Z5167 u84 84) u109 109),Z1124,Z1124⟩,⟨Z2185,(R Z5759 u107 107),Z2185,Z2185⟩,⟨Z3413,Z6452,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z366 71),(R Z4595 u107 107),(R Z7414 u80 80),(R u71 Z366 71)⟩,⟨(R Z1365 u28 28),(R Z5302 u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2518 57),(R (R Z5849 u117 117) u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3611,(R Z6690 u47 47),Z3611,Z3611⟩⟩,⟨⟨Z615,Z4954,Z7572,Z615⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5499 u117 117),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6078,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3820,Z6858,Z3820,Z3820⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5053 u117 117) u127 127),(R (R Z7749 u28 28) u99 99),(R u65 Z849 65)⟩,⟨Z1897,(R Z5613 u117 117),Z1897,Z1897⟩,⟨Z3071,(R Z6268 u99 99),Z3071,Z3071⟩,⟨(R Z4120 u127 127),(R Z6975 u99 99),(R Z4120 u127 127),(R Z4120 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4187 u84 84) u127 127),(R Z7058 u28 28),(R u1 Z16 1)⟩,⟨Z941,(R (R Z5098 u84 84) u117 117),(R Z7791 u47 47),Z941⟩,⟨(R u7 Z1990 7),(R Z5639 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3205 126),(R Z6332 u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z287,(R Z4414 u93 93),(R (R Z7254 u28 28) u47 47),Z287⟩,⟨(R u71 Z1167 71),(R Z5214 u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2264 u12 12),(R (R Z5785 u117 117) u127 127),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3475,Z6532,Z3475,Z3475⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4646 u109 109) u127 127),(R Z7485 u80 80),(R u65 Z430 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5434 u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2629,(R Z5972 u80 80),Z2629,Z2629⟩,⟨Z3689,(R Z6754 u28 28),Z3689,Z3689⟩⟩,⟨⟨Z683,(R Z4982 u107 107),Z7623,Z683⟩,⟨Z1752,(R Z5526 u93 93),Z1752,Z1752⟩,⟨(R u57 Z2939 57),(R Z6132 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3873,Z6890,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4239 u117 117),(R Z7091 u18 18),(R u65 Z34 65)⟩,⟨Z1044,(R Z5120 u84 84),(R Z7823 u99 99),Z1044⟩,⟨(R u120 Z2064 120),(R Z5673 u107 107),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3322,(R Z6368 u18 18),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z319 71),Z4464,(R Z7299 u80 80),(R u71 Z319 71)⟩,⟨(R u120 Z1217 120),(R Z5243 u117 117),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u126 Z2386 126),(R (R Z5807 u107 107) u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3527,Z6588,Z3527,Z3527⟩⟩,⟨⟨Z512,(R Z4714 u117 117),(R Z7514 u18 18),Z512⟩,⟨Z1557,(R Z5453 u127 127),Z1557,Z1557⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6008,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3735,(R (R Z6799 u18 18) u99 99),Z3735,Z3735⟩⟩,⟨⟨(R u7 Z716 7),Z5015,(R (R Z7690 u28 28) u99 99),(R u7 Z716 7)⟩,⟨Z1818,(R (R Z5561 u93 93) u109 109),Z1818,Z1818⟩,⟨(R u121 Z2955 121),(R Z6180 u18 18),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z3927,(R Z6922 u28 28),Z3927,Z3927⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4336 u107 107),Z7163,(R u65 Z71 65)⟩,⟨(R (R Z1102 u18 18) u30 30),(R Z5150 u84 84),(R (R Z1102 u18 18) u30 30),(R (R Z1102 u18 18) u30 30)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5697 u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3372,(R Z6411 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z336 7),(R Z4555 u107 107),Z7364,(R u7 Z336 7)⟩,⟨(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58),(R (R Z5281 u107 107) u117 117),(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58)⟩,⟨Z2481,(R (R Z5831 u109 109) u127 127),Z2481,Z2481⟩,⟨Z3574,(R (R Z6642 u47 47) u99 99),Z3574,Z3574⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4920 u84 84) u127 127),(R Z7541 u18 18),(R u76 Z587 76)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5483 u109 109),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2741,(R Z6046 u18 18),Z2741,Z2741⟩,⟨Z3783,(R Z6840 u28 28),Z3783,Z3783⟩⟩,⟨⟨Z782,(R Z5034 u109 109),(R Z7733 u28 28),Z782⟩,⟨(R u116 Z1858 116),(R (R Z5586 u93 93) u127 127),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u57 Z3021 57),(R Z6222 u47 47),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4086 u107 107),(R Z6946 u18 18),(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4382 u93 93),(R (R Z7208 u18 18) u99 99),(R u76 Z182 76)⟩,⟨Z1128,(R Z5172 u84 84),Z1128,Z1128⟩,⟨Z2193,(R (R Z5764 u109 109) u117 117),Z2193,Z2193⟩,⟨Z3425,Z6464,Z3425,Z3425⟩⟩,⟨⟨Z387,(R (R Z4607 u107 107) u117 117),(R Z7436 u80 80),Z387⟩,⟨Z1374,(R Z5308 u117 117),Z1374,Z1374⟩,⟨(R u121 Z2541 121),(R Z5858 u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3616,(R Z6708 u47 47),Z3616,Z3616⟩⟩,⟨⟨Z623,Z4960,(R (R Z7590 u28 28) u99 99),Z623⟩,⟨Z1659,(R (R Z5505 u117 117) u127 127),Z1659,Z1659⟩,⟨Z2837,Z6086,Z2837,Z2837⟩,⟨Z3825,(R Z6863 u99 99),Z3825,Z3825⟩⟩,⟨⟨(R u65 Z856 65),(R Z5063 u84 84),(R Z7754 u28 28),(R u65 Z856 65)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5618 u107 107),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6284 u47 47),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨(R Z4124 u84 84),(R Z6993 u28 28),(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4200 u93 93),Z7063,(R u65 Z20 65)⟩,⟨(R Z964 u84 84),(R (R Z5103 u84 84) u93 93),(R Z7799 u99 99),(R Z964 u84 84)⟩,⟨(R u71 Z2012 71),(R Z5646 u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3209 126),(R (R Z6340 u47 47) u80 80),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4419 u93 93) u127 127),Z7268,(R Z297 u102 102)⟩,⟨(R u71 Z1174 71),(R Z5221 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2282,(R (R Z5791 u107 107) u109 109),Z2282,Z2282⟩,⟨Z3503,(R (R Z6544 u28 28) u99 99),Z3503,Z3503⟩⟩,⟨⟨(R u26 Z450 26),Z4654,(R (R Z7494 u18 18) u99 99),(R u26 Z450 26)⟩,⟨Z1464,Z5438,Z1464,Z1464⟩,⟨(R Z2634 u52 52),Z5980,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3707,(R Z6761 u47 47),Z3707,Z3707⟩⟩,⟨⟨Z695,(R Z4987 u117 117),Z7637,Z695⟩,⟨(R Z1761 u102 102),(R (R Z5531 u93 93) u127 127),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u57 Z2943 57),(R Z6142 u99 99),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3877,(R Z6894 u99 99),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4250 u127 127),(R Z7121 u99 99),(R u1 Z39 1)⟩,⟨Z1050,(R (R Z5126 u84 84) u127 127),(R Z7829 u99 99),Z1050⟩,⟨(R u120 Z2076 120),(R Z5678 u107 107),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3328,(R Z6378 u18 18),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z324 71),(R Z4478 u107 107),(R Z7308 u18 18),(R u71 Z324 71)⟩,⟨(R Z1229 u84 84),(R Z5249 u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2449 u107 107) u109 109),(R (R (R Z5813 u107 107) u117 117) u127 127),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3545,(R Z6602 u99 99),Z3545,Z3545⟩⟩,⟨⟨Z519,(R (R Z4719 u117 117) u127 127),(R Z7518 u18 18),Z519⟩,⟨Z1564,Z5468,Z1564,Z1564⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6016,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3741,(R (R Z6803 u18 18) u47 47),Z3741,Z3741⟩⟩,⟨⟨(R u71 Z745 71),(R Z5020 u127 127),(R Z7696 u28 28),(R u71 Z745 71)⟩,⟨Z1823,(R Z5566 u93 93),Z1823,Z1823⟩,⟨(R u121 Z2959 121),Z6192,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z3955,Z6926,Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4350,Z7176,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1108,(R Z5155 u84 84),Z1108,Z1108⟩,⟨Z2164,(R Z5703 u117 117),Z2164,Z2164⟩,⟨Z3378,(R Z6424 u99 99),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z340 7),Z4567,(R Z7379 u99 99),(R u7 Z340 7)⟩,⟨Z1353,(R (R Z5288 u109 109) u117 117),Z1353,Z1353⟩,⟨(R Z2501 u128 128),Z5838,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3591,Z6660,Z3591,Z3591⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z4927,(R (R Z7548 u18 18) u99 99),(R (R u76 Z594 76) u80 80)⟩,⟨Z1614,Z5488,Z1614,Z1614⟩,⟨Z2772,Z6060,Z2772,Z2772⟩,⟨Z3789,(R (R Z6845 u28 28) u47 47),Z3789,Z3789⟩⟩,⟨⟨(R u1 Z825 1),Z5042,(R (R Z7738 u28 28) u47 47),(R u1 Z825 1)⟩,⟨(R u116 Z1863 116),Z5593,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u57 Z3031 57),(R Z6238 u18 18),(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨Z4094,(R (R Z6952 u18 18) u99 99),Z4094,Z4094⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4388 u93 93) u107 107),(R Z7217 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5178 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2212 u47 47),Z5769,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3441,Z6478,Z3441,Z3441⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4619 u107 107) u127 127),(R (R Z7447 u28 28) u80 80),(R u1 Z396 1)⟩,⟨Z1384,(R Z5419 u93 93),Z1384,Z1384⟩,⟨(R (R (R Z2582 u18 18) u52 52) u58 58),(R Z5868 u127 127),(R (R (R Z2582 u18 18) u52 52) u58 58),(R (R (R Z2582 u18 18) u52 52) u58 58)⟩,⟨Z3642,Z6723,Z3642,Z3642⟩⟩,⟨⟨(R Z647 u109 109),(R Z4965 u127 127),(R (R Z7594 u28 28) u47 47),(R Z647 u109 109)⟩,⟨(R u1 Z1675 1),(R (R Z5512 u93 93) u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2848 u56 56),Z6102,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3837,Z6874,Z3837,Z3837⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5068 u84 84),(R Z7762 u28 28),(R (R Z912 u84 84) u90 90)⟩,⟨(R u38 Z1930 38),(R (R Z5624 u107 107) u127 127),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R Z3120 u128 128),(R Z6300 u80 80),(R Z3120 u128 128),(R Z3120 u128 128)⟩,⟨(R Z4142 u84 84),Z7003,(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4162 u84 84),(R Z7017 u99 99),(R u1 Z5 1)⟩,⟨Z919,(R Z5089 u84 84),Z7772,Z919⟩,⟨(R (R u38 Z1945 38) u46 46),(R Z5630 u109 109),(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6316 u80 80),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4399 u93 93),(R Z7231 u99 99),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5186 u84 84) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2247,(R Z5775 u117 117),Z2247,Z2247⟩,⟨Z3454,(R Z6494 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u65 Z415 65),(R Z4632 u109 109),(R Z7463 u80 80),(R u65 Z415 65)⟩,⟨Z1391,(R Z5425 u93 93),Z1391,Z1391⟩,⟨(R u116 Z2590 116),Z5958,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3651,(R Z6734 u18 18),Z3651,Z3651⟩⟩,⟨⟨Z653,(R Z4973 u93 93),Z7608,Z653⟩,⟨(R u65 Z1704 65),(R (R Z5517 u93 93) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6114 u18 18),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,⟨Z3860,(R Z6882 u47 47),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4219 u107 107),(R (R Z7075 u80 80) u99 99),(R u65 Z26 65)⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z5111 u84 84) u93 93) u117 117),(R Z7809 u47 47),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨(R Z2024 u99 99),(R Z5664 u109 109),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z6356 u18 18),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4439 u109 109),(R Z7277 u99 99),(R u7 Z308 7)⟩,⟨Z1193,(R (R Z5231 u93 93) u117 117),Z1193,Z1193⟩,⟨(R u76 Z2288 76),(R (R Z5798 u107 107) u117 117),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3515,(R (R Z6558 u28 28) u47 47),Z3515,Z3515⟩⟩,⟨⟨(R u76 Z470 76),Z4686,(R (R Z7502 u18 18) u28 28),(R u76 Z470 76)⟩,⟨(R u126 Z1541 126),(R Z5445 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u116 Z2644 116),(R Z5992 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3715,(R Z6785 u80 80),Z3715,Z3715⟩⟩,⟨⟨(R Z702 u80 80),Z4995,(R (R Z7649 u28 28) u47 47),(R Z702 u80 80)⟩,⟨Z1770,(R (R Z5550 u93 93) u127 127),Z1770,Z1770⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6158 u47 47),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,⟨Z3882,Z6900,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4316 u93 93),Z7146,(R u65 Z64 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5132 u84 84),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u57 Z2095 57),(R (R Z5686 u109 109) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3341,(R (R Z6390 u18 18) u47 47),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z329 71),Z4490,(R Z7329 u47 47),(R u71 Z329 71)⟩,⟨(R u57 Z1248 57),(R Z5268 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2454,(R (R Z5822 u109 109) u127 127),Z2454,Z2454⟩,⟨Z3563,(R Z6618 u47 47),Z3563,Z3563⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4907 u84 84) u93 93),(R (R Z7527 u18 18) u28 28),(R u76 Z574 76)⟩,⟨Z1577,(R Z5475 u107 107),Z1577,Z1577⟩,⟨Z2723,Z6030,Z2723,Z2723⟩,⟨Z3762,(R Z6815 u47 47),Z3762,Z3762⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z5025 u107 107) u117 117),(R Z7709 u47 47),(R Z754 u80 80)⟩,⟨Z1833,(R (R Z5573 u93 93) u117 117),Z1833,Z1833⟩,⟨(R u121 Z2964 121),(R Z6206 u99 99),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z4056,(R (R Z6932 u18 18) u80 80),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4364,(R Z7193 u80 80),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1119,(R (R Z5163 u84 84) u107 107),Z1119,Z1119⟩,⟨Z2177,(R Z5755 u107 107),Z2177,Z2177⟩,⟨Z3388,(R Z6438 u47 47),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z361 71),(R Z4587 u127 127),(R (R Z7406 u18 18) u80 80),(R u71 Z361 71)⟩,⟨Z1361,Z5298,Z1361,Z1361⟩,⟨Z2507,Z5845,Z2507,Z2507⟩,⟨Z3606,(R Z6678 u47 47),Z3606,Z3606⟩⟩,⟨⟨Z599,(R Z4936 u127 127),(R (R Z7561 u18 18) u47 47),Z599⟩,⟨Z1637,Z5494,Z1637,Z1637⟩,⟨(R u62 Z2790 62),Z6072,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3806,Z6852,Z3806,Z3806⟩⟩,⟨⟨(R u65 Z843 65),Z5049,(R Z7744 u28 28),(R u65 Z843 65)⟩,⟨(R u38 Z1879 38),Z5610,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u121 Z3048 121),(R Z6256 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨Z4116,(R Z6964 u99 99),Z4116,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4176 u84 84) u117 117),(R Z7031 u47 47),(R u1 Z13 1)⟩,⟨Z935,(R Z5095 u84 84),(R Z7781 u99 99),Z935⟩,⟨(R u7 Z1981 7),Z5636,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3198 126),(R (R Z6324 u80 80) u99 99),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z261,(R (R Z4406 u93 93) u117 117),Z7247,Z261⟩,⟨(R u71 Z1161 71),Z5210,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2254,Z5781,Z2254,Z2254⟩,⟨Z3471,Z6516,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z424 65),(R Z4642 u109 109),(R (R (R Z7471 u47 47) u80 80) u99 99),(R u65 Z424 65)⟩,⟨Z1427,(R (R Z5430 u93 93) u127 127),Z1427,Z1427⟩,⟨Z2611,Z5966,Z2611,Z2611⟩,⟨Z3663,Z6743,Z3663,Z3663⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4978 u93 93) u127 127),(R Z7614 u99 99),(R (R Z676 u30 30) u46 46)⟩,⟨(R u38 Z1724 38),(R (R Z5523 u93 93) u107 107),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6124,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,⟨Z3864,(R Z6887 u18 18),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4228,(R (R Z7085 u18 18) u28 28),(R u65 Z31 65)⟩,⟨Z1027,(R Z5117 u84 84),(R Z7819 u99 99),Z1027⟩,⟨(R Z2055 u56 56),Z5670,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3319,(R (R Z6363 u18 18) u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z316 7),(R Z4455 u117 117),(R Z7294 u80 80),(R u7 Z316 7)⟩,⟨(R Z1206 u56 56),Z5240,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R Z2318 u46 46) u47 47),(R (R Z5803 u107 107) u117 117),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3522,(R Z6576 u99 99),Z3522,Z3522⟩⟩,⟨⟨(R Z491 u90 90),(R Z4695 u117 117),(R Z7508 u18 18),(R Z491 u90 90)⟩,⟨Z1553,Z5449,Z1553,Z1553⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6002 u99 99),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3722,(R (R Z6790 u47 47) u80 80),Z3722,Z3722⟩⟩,⟨⟨(R u7 Z707 7),(R Z5001 u127 127),(R Z7672 u99 99),(R u7 Z707 7)⟩,⟨Z1787,(R (R Z5557 u93 93) u107 107),Z1787,Z1787⟩,⟨(R u121 Z2952 121),(R Z6174 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3886,(R Z6918 u18 18),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4330,(R Z7153 u99 99),(R u65 Z68 65)⟩,⟨Z1092,(R (R Z5137 u84 84) u127 127),Z1092,Z1092⟩,⟨(R (R Z2131 u107 107) u109 109),Z5693,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3355,Z6404,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z333 71),Z4506,(R Z7353 u28 28),(R u71 Z333 71)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5275,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z5827 u109 109) u127 127),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3569,(R Z6634 u99 99),Z3569,Z3569⟩⟩,⟨⟨(R u76 Z581 76),(R Z4915 u84 84),(R (R Z7532 u18 18) u99 99),(R u76 Z581 76)⟩,⟨(R Z1600 u93 93),(R (R Z5480 u107 107) u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2735,Z6040,Z2735,Z2735⟩,⟨Z3778,Z6831,Z3778,Z3778⟩⟩,⟨⟨(R Z779 u12 12),(R Z5030 u109 109),(R Z7717 u99 99),(R Z779 u12 12)⟩,⟨Z1855,(R (R Z5580 u93 93) u127 127),Z1855,Z1855⟩,⟨Z3018,Z6216,Z3018,Z3018⟩,⟨Z4076,(R (R Z6939 u80 80) u99 99),Z4076,Z4076⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4374 u93 93),(R Z7203 u18 18),(R Z163 u12 12)⟩,⟨Z1125,(R (R (R Z5168 u84 84) u109 109) u117 117),Z1125,Z1125⟩,⟨Z2186,(R (R Z5760 u107 107) u127 127),Z2186,Z2186⟩,⟨Z3415,(R Z6454 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z367 71),(R Z4598 u107 107),(R Z7415 u80 80),(R u71 Z367 71)⟩,⟨Z1369,(R Z5303 u117 117),Z1369,Z1369⟩,⟨(R u57 Z2521 57),(R Z5852 u127 127),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3613,(R Z6692 u47 47),Z3613,Z3613⟩⟩,⟨⟨Z618,Z4956,(R Z7578 u28 28),Z618⟩,⟨(R (R Z1656 u80 80) u128 128),Z5501,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u126 Z2816 126),Z6080,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3821,Z6859,Z3821,Z3821⟩⟩,⟨⟨(R u65 Z851 65),(R Z5056 u127 127),(R (R Z7750 u28 28) u99 99),(R u65 Z851 65)⟩,⟨(R (R Z1919 u102 102) u109 109),Z5615,(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6272,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨(R Z4121 u84 84),Z6976,(R Z4121 u84 84),(R Z4121 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4195,Z7059,(R u1 Z17 1)⟩,⟨Z942,(R Z5100 u84 84),Z7793,Z942⟩,⟨(R u7 Z1993 7),(R Z5642 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3206 126),(R Z6334 u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z294,(R Z4415 u93 93),(R Z7262 u47 47),Z294⟩,⟨(R u71 Z1169 71),Z5216,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2279,(R Z5788 u127 127),Z2279,Z2279⟩,⟨Z3498,(R Z6536 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4647 u109 109) u127 127),(R Z7489 u18 18),(R u65 Z431 65)⟩,⟨Z1458,(R Z5435 u109 109),Z1458,Z1458⟩,⟨Z2630,(R Z5974 u18 18),Z2630,Z2630⟩,⟨Z3690,Z6756,Z3690,Z3690⟩⟩,⟨⟨Z684,(R Z4983 u109 109),(R Z7624 u47 47),Z684⟩,⟨Z1758,(R Z5527 u93 93),Z1758,Z1758⟩,⟨(R u57 Z2940 57),Z6136,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3874,(R Z6891 u28 28),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z35,(R Z4240 u117 117),(R Z7097 u28 28),Z35⟩,⟨Z1046,(R Z5121 u84 84),(R (R Z7824 u47 47) u99 99),Z1046⟩,⟨(R u120 Z2073 120),(R Z5674 u107 107),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3323,(R Z6370 u18 18),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z320 71),(R Z4466 u127 127),(R (R Z7300 u80 80) u99 99),(R u71 Z320 71)⟩,⟨(R u120 Z1223 120),Z5245,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u126 Z2390 126),(R Z5809 u107 107),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3528,(R Z6590 u47 47),Z3528,Z3528⟩⟩,⟨⟨(R Z514 u12 12),(R Z4715 u117 117),(R (R Z7515 u18 18) u99 99),(R Z514 u12 12)⟩,⟨Z1560,(R Z5464 u107 107),Z1560,Z1560⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6010,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3737,(R Z6800 u18 18),Z3737,Z3737⟩⟩,⟨⟨(R u7 Z719 7),Z5016,(R Z7691 u28 28),(R u7 Z719 7)⟩,⟨Z1819,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1819,Z1819⟩,⟨(R u121 Z2956 121),Z6182,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z3935,Z6923,Z3935,Z3935⟩⟩⟩,⟨⟨⟨Z87,(R Z4340 u109 109),(R Z7164 u47 47),Z87⟩,⟨Z1103,(R Z5151 u84 84),Z1103,Z1103⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5698 u117 117),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3373,(R Z6412 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z337 7),(R Z4559 u109 109),(R Z7370 u99 99),(R u7 Z337 7)⟩,⟨(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58),(R Z5283 u107 107),(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58)⟩,⟨Z2482,(R (R Z5833 u109 109) u117 117),Z2482,Z2482⟩,⟨Z3575,(R (R Z6644 u47 47) u99 99),Z3575,Z3575⟩⟩,⟨⟨(R u76 Z588 76),(R Z4923 u93 93),(R Z7542 u18 18),(R u76 Z588 76)⟩,⟨(R Z1604 u127 127),(R (R Z5484 u109 109) u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2743,(R Z6048 u18 18),Z2743,Z2743⟩,⟨Z3784,(R (R Z6841 u28 28) u99 99),Z3784,Z3784⟩⟩,⟨⟨(R Z783 u12 12),Z5036,(R (R Z7734 u28 28) u99 99),(R Z783 u12 12)⟩,⟨Z1859,Z5588,Z1859,Z1859⟩,⟨(R u57 Z3022 57),(R Z6224 u47 47),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4088 u107 107),(R Z6947 u18 18),(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4383 u93 93),(R Z7210 u18 18),(R u76 Z185 76)⟩,⟨Z1129,(R (R Z5174 u84 84) u117 117),Z1129,Z1129⟩,⟨Z2198,(R Z5766 u109 109),Z2198,Z2198⟩,⟨Z3427,(R Z6468 u99 99),Z3427,Z3427⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4608 u107 107) u117 117),(R (R Z7437 u80 80) u99 99),(R u1 Z389 1)⟩,⟨Z1375,(R (R Z5309 u117 117) u127 127),Z1375,Z1375⟩,⟨(R u121 Z2542 121),(R (R Z5859 u117 117) u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3618,Z6713,Z3618,Z3618⟩⟩,⟨⟨Z625,Z4961,(R Z7591 u28 28),Z625⟩,⟨(R u1 Z1663 1),(R Z5508 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2839,(R Z6090 u47 47),Z2839,Z2839⟩,⟨Z3830,(R Z6864 u99 99),Z3830,Z3830⟩⟩,⟨⟨Z897,(R (R Z5064 u84 84) u107 107),(R (R Z7756 u28 28) u47 47),Z897⟩,⟨(R u38 Z1925 38),(R Z5619 u107 107),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u116 Z3105 116),Z6292,(R u116 Z3105 116),(R u116 Z3105 116)⟩,⟨(R (R Z4134 u84 84) u93 93),(R Z6995 u28 28),(R (R Z4134 u84 84) u93 93),(R (R Z4134 u84 84) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4203,Z7064,(R u65 Z21 65)⟩,⟨(R Z966 u84 84),(R (R Z5105 u84 84) u93 93),(R (R Z7800 u47 47) u99 99),(R Z966 u84 84)⟩,⟨(R u71 Z2013 71),(R Z5648 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z6348 u80 80),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R Z298 u102 102),Z4422,(R Z7269 u47 47),(R Z298 u102 102)⟩,⟨(R u71 Z1175 71),(R Z5222 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u76 Z2283 76),(R (R (R Z5792 u107 107) u109 109) u117 117),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3505,(R Z6548 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u26 Z459 26),Z4666,(R Z7495 u18 18),(R u26 Z459 26)⟩,⟨(R Z1469 u30 30),(R Z5439 u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2635 u52 52),Z5982,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3708,(R Z6764 u80 80),Z3708,Z3708⟩⟩,⟨⟨Z696,Z4989,(R Z7643 u28 28),Z696⟩,⟨Z1762,(R (R Z5542 u93 93) u107 107),Z1762,Z1762⟩,⟨(R u57 Z2944 57),Z6148,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3878,Z6895,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4251 u127 127),(R Z7129 u28 28),(R u1 Z40 1)⟩,⟨(R Z1070 u93 93),(R Z5128 u84 84),(R (R Z7831 u47 47) u99 99),(R Z1070 u93 93)⟩,⟨(R Z2078 u102 102),(R (R Z5679 u107 107) u127 127),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3331,(R Z6380 u18 18),Z3331,Z3331⟩⟩,⟨⟨(R u71 Z325 71),(R Z4482 u109 109),(R Z7309 u18 18),(R u71 Z325 71)⟩,⟨Z1235,Z5251,Z1235,Z1235⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R Z5816 u107 107) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3546,(R Z6604 u99 99),Z3546,Z3546⟩⟩,⟨⟨(R u76 Z520 76),(R Z4730 u127 127),(R (R Z7522 u18 18) u28 28),(R u76 Z520 76)⟩,⟨Z1565,(R Z5469 u117 117),Z1565,Z1565⟩,⟨(R u116 Z2706 116),(R Z6018 u47 47),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3756,(R Z6808 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5021 u107 107) u109 109),(R Z7698 u99 99),(R u71 Z746 71)⟩,⟨Z1825,(R Z5567 u93 93),Z1825,Z1825⟩,⟨(R u121 Z2960 121),(R Z6194 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z3967,Z6927,Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4353 u117 117),(R Z7178 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1113,(R (R Z5156 u84 84) u127 127),Z1113,Z1113⟩,⟨Z2167,(R (R Z5704 u117 117) u127 127),Z2167,Z2167⟩,⟨Z3382,Z6428,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z341 7),Z4570,(R Z7382 u99 99),(R u7 Z341 7)⟩,⟨Z1355,(R Z5290 u109 109),Z1355,Z1355⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z5839 u117 117),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3593,(R Z6664 u47 47),Z3593,Z3593⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z4928 u107 107),(R (R (R Z7549 u18 18) u47 47) u99 99),(R (R u76 Z595 76) u80 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5489,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2777 62),(R Z6062 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3792,(R Z6847 u28 28),Z3792,Z3792⟩⟩,⟨⟨(R u1 Z827 1),(R Z5043 u117 117),(R Z7740 u28 28),(R u1 Z827 1)⟩,⟨(R u116 Z1864 116),(R Z5594 u117 117),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u57 Z3032 57),(R Z6240 u18 18),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨Z4102,(R Z6953 u18 18),Z4102,Z4102⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4390 u93 93) u109 109),(R Z7220 u99 99),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5179 u84 84) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2242,(R Z5770 u117 117),Z2242,Z2242⟩,⟨Z3443,Z6480,Z3443,Z3443⟩⟩,⟨⟨(R u1 Z398 1),(R Z4623 u109 109),(R (R Z7448 u28 28) u80 80),(R u1 Z398 1)⟩,⟨Z1386,(R Z5421 u93 93),Z1386,Z1386⟩,⟨(R (R (R Z2584 u18 18) u52 52) u58 58),(R (R Z5871 u117 117) u127 127),(R (R (R Z2584 u18 18) u52 52) u58 58),(R (R (R Z2584 u18 18) u52 52) u58 58)⟩,⟨Z3644,(R Z6724 u99 99),Z3644,Z3644⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z4966 u93 93),(R Z7596 u28 28),(R (R Z649 u93 93) u109 109)⟩,⟨(R u65 Z1692 65),(R (R Z5513 u93 93) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2850 u56 56),Z6104,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3840,(R Z6875 u47 47),Z3840,Z3840⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5069 u84 84) u117 117),(R (R Z7763 u28 28) u47 47),(R Z913 u84 84)⟩,⟨(R u38 Z1931 38),(R Z5625 u109 109),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z3124,(R Z6304 u80 80),Z3124,Z3124⟩,⟨(R Z4150 u84 84),(R Z7009 u99 99),(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4170 u84 84),(R Z7018 u99 99),(R u1 Z6 1)⟩,⟨Z922,(R Z5090 u84 84),(R Z7777 u99 99),Z922⟩,⟨(R (R u38 Z1949 38) u46 46),(R (R Z5631 u109 109) u127 127),(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R u62 Z3181 62),(R Z6318 u80 80),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4402 u93 93),Z7232,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5188 u84 84) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2248,Z5777,Z2248,Z2248⟩,⟨Z3458,Z6500,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4634 u109 109) u117 117),(R Z7464 u80 80),(R u65 Z418 65)⟩,⟨Z1392,(R Z5426 u93 93),Z1392,Z1392⟩,⟨(R u116 Z2598 116),Z5960,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3653,(R Z6738 u28 28),Z3653,Z3653⟩⟩,⟨⟨Z654,(R Z4974 u93 93),(R Z7609 u47 47),Z654⟩,⟨(R Z1706 u99 99),(R Z5519 u93 93),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u120 Z2914 120),(R Z6116 u18 18),(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨Z3861,Z6884,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4223 u109 109),(R Z7077 u80 80),(R u65 Z27 65)⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R (R Z5113 u84 84) u93 93),(R Z7812 u47 47),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨Z2030,Z5665,Z2030,Z2030⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z6358 u18 18),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),Z4446,(R Z7287 u47 47),(R u7 Z309 7)⟩,⟨Z1199,(R Z5233 u93 93),Z1199,Z1199⟩,⟨(R Z2289 u107 107),(R Z5800 u107 107),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3517,(R (R Z6560 u28 28) u47 47),Z3517,Z3517⟩⟩,⟨⟨(R u76 Z477 76),Z4687,(R Z7503 u18 18),(R u76 Z477 76)⟩,⟨(R u126 Z1542 126),(R Z5446 u109 109),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u116 Z2646 116),Z5996,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3716,(R (R Z6786 u80 80) u99 99),Z3716,Z3716⟩⟩,⟨⟨Z703,Z4997,Z7654,Z703⟩,⟨Z1773,(R (R (R Z5551 u93 93) u107 107) u109 109),Z1773,Z1773⟩,⟨(R u121 Z2949 121),(R Z6160 u47 47),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3883,Z6901,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4318,Z7147,(R u65 Z65 65)⟩,⟨Z1076,(R Z5133 u84 84),Z1076,Z1076⟩,⟨(R u57 Z2099 57),(R Z5689 u117 117),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3351,(R (R Z6392 u18 18) u47 47),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z330 71),Z4494,(R Z7333 u28 28),(R u71 Z330 71)⟩,⟨(R u57 Z1250 57),(R Z5269 u109 109),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2472,(R Z5823 u109 109),Z2472,Z2472⟩,⟨Z3564,(R Z6620 u47 47),Z3564,Z3564⟩⟩,⟨⟨(R u76 Z575 76),(R Z4909 u84 84),(R (R (R Z7528 u18 18) u28 28) u47 47),(R u76 Z575 76)⟩,⟨Z1579,(R Z5476 u107 107),Z1579,Z1579⟩,⟨Z2729,Z6032,Z2729,Z2729⟩,⟨Z3763,(R Z6819 u28 28),Z3763,Z3763⟩⟩,⟨⟨Z768,(R Z5027 u107 107),(R Z7713 u99 99),Z768⟩,⟨Z1836,(R (R Z5576 u93 93) u127 127),Z1836,Z1836⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6208 u99 99),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨Z4064,(R (R Z6936 u28 28) u80 80),Z4064,Z4064⟩⟩⟩,⟨⟨⟨Z141,(R Z4366 u127 127),(R (R Z7195 u80 80) u99 99),Z141⟩,⟨Z1121,(R (R (R Z5164 u84 84) u107 107) u127 127),Z1121,Z1121⟩,⟨Z2180,(R Z5756 u107 107),Z2180,Z2180⟩,⟨Z3390,(R Z6440 u47 47),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4591 u107 107) u109 109),(R (R Z7407 u18 18) u80 80),(R u71 Z363 71)⟩,⟨(R Z1363 u28 28),(R Z5299 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2509 57),(R Z5846 u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3609,(R Z6680 u47 47),Z3609,Z3609⟩⟩,⟨⟨Z606,(R Z4952 u93 93),(R Z7563 u18 18),Z606⟩,⟨Z1643,(R Z5495 u117 117),Z1643,Z1643⟩,⟨(R u62 (R u38 Z2792 38) 62),(R Z6074 u99 99),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,⟨Z3808,(R Z6853 u47 47),Z3808,Z3808⟩⟩,⟨⟨(R u65 Z845 65),(R Z5050 u127 127),(R (R Z7745 u28 28) u47 47),(R u65 Z845 65)⟩,⟨Z1885,Z5611,Z1885,Z1885⟩,⟨(R u121 Z3059 121),Z6260,(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R Z4118 u127 127),Z6966,(R Z4118 u127 127),(R Z4118 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4182 u84 84),Z7037,(R u1 Z14 1)⟩,⟨Z938,(R Z5096 u84 84),Z7787,Z938⟩,⟨(R u7 Z1984 7),(R Z5637 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3199 126),(R Z6328 u80 80),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u38 Z267 38),(R (R Z4407 u93 93) u117 117),(R (R Z7250 u28 28) u99 99),(R u38 Z267 38)⟩,⟨(R u71 Z1163 71),Z5212,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2256,(R Z5782 u127 127),Z2256,Z2256⟩,⟨Z3472,(R Z6522 u47 47),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z427 65),(R Z4643 u109 109),(R (R Z7473 u80 80) u99 99),(R u65 Z427 65)⟩,⟨(R u76 Z1430 76),Z5431,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2613,Z5968,Z2613,Z2613⟩,⟨Z3675,(R Z6745 u47 47),Z3675,Z3675⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4979,(R (R Z7615 u47 47) u99 99),(R (R Z677 u30 30) u46 46)⟩,⟨Z1726,(R (R Z5524 u93 93) u109 109),Z1726,Z1726⟩,⟨(R (R u120 Z2928 120) u128 128),Z6128,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,⟨Z3866,Z6888,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4231,(R (R Z7088 u18 18) u99 99),(R u65 Z32 65)⟩,⟨Z1032,(R (R Z5118 u84 84) u107 107),(R (R Z7820 u47 47) u99 99),Z1032⟩,⟨Z2061,(R Z5671 u127 127),Z2061,Z2061⟩,⟨Z3320,(R (R Z6364 u18 18) u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z317 7),(R Z4456 u117 117),(R (R Z7297 u28 28) u80 80),(R u7 Z317 7)⟩,⟨(R Z1207 u56 56),Z5241,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z5805 u107 107),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3524,Z6580,Z3524,Z3524⟩⟩,⟨⟨Z493,(R Z4696 u117 117),(R (R Z7512 u18 18) u28 28),Z493⟩,⟨Z1554,(R Z5450 u117 117),Z1554,Z1554⟩,⟨(R u116 Z2694 116),(R Z6004 u99 99),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3729,(R Z6794 u18 18),Z3729,Z3729⟩⟩,⟨⟨(R u7 Z710 7),(R Z5012 u107 107),(R Z7688 u28 28),(R u7 Z710 7)⟩,⟨Z1788,(R (R (R Z5558 u93 93) u107 107) u127 127),Z1788,Z1788⟩,⟨(R u121 Z2953 121),(R Z6176 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z3903 u84 84),Z6919,(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4332,(R (R Z7155 u47 47) u99 99),(R u65 Z69 65)⟩,⟨(R (R Z1098 u18 18) u30 30),(R (R Z5148 u84 84) u107 107),(R (R Z1098 u18 18) u30 30),(R (R Z1098 u18 18) u30 30)⟩,⟨Z2136,(R Z5694 u117 117),Z2136,Z2136⟩,⟨Z3357,Z6408,Z3357,Z3357⟩⟩,⟨⟨Z334,(R Z4510 u127 127),(R Z7356 u28 28),Z334⟩,⟨(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58),(R Z5276 u127 127),(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z5828 u109 109) u117 117),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3570,(R Z6636 u99 99),Z3570,Z3570⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4917 u84 84) u117 117),(R Z7535 u18 18),(R u76 Z582 76)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5481 u109 109),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2738,(R Z6042 u80 80),Z2738,Z2738⟩,⟨Z3780,Z6834,Z3780,Z3780⟩⟩,⟨⟨(R Z780 u12 12),(R Z5031 u109 109),(R Z7727 u47 47),(R Z780 u12 12)⟩,⟨(R u116 Z1856 116),(R (R Z5582 u93 93) u117 117),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u57 Z3019 57),Z6218,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨Z4082,(R Z6941 u80 80),Z4082,Z4082⟩⟩⟩,⟨⟨⟨Z164,(R Z4375 u93 93),(R Z7204 u18 18),Z164⟩,⟨Z1126,(R (R Z5170 u84 84) u109 109),Z1126,Z1126⟩,⟨Z2187,(R Z5762 u109 109),Z2187,Z2187⟩,⟨Z3422,(R Z6456 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z370 71),(R Z4602 u107 107),(R (R Z7416 u80 80) u99 99),(R u71 Z370 71)⟩,⟨Z1372,Z5305,Z1372,Z1372⟩,⟨(R u57 Z2522 57),(R Z5853 u117 117),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3614,Z6698,Z3614,Z3614⟩⟩,⟨⟨Z620,(R Z4957 u107 107),(R Z7588 u28 28),Z620⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5502 u127 127),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2825,Z6082,Z2825,Z2825⟩,⟨Z3823,(R Z6860 u47 47),Z3823,Z3823⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5059 u84 84) u93 93),(R (R (R Z7751 u28 28) u47 47) u99 99),(R u65 Z853 65)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R Z5616 u127 127),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6276,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨(R Z4122 u84 84),(R Z6979 u47 47),(R Z4122 u84 84),(R Z4122 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4196,Z7060,(R u1 Z18 1)⟩,⟨Z943,(R (R Z5101 u84 84) u127 127),(R Z7797 u99 99),Z943⟩,⟨(R u7 Z1996 7),(R Z5643 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3207 126),(R Z6336 u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4416 u93 93),(R Z7265 u99 99),(R Z295 u102 102)⟩,⟨(R u71 Z1171 71),Z5217,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2280,(R (R Z5789 u107 107) u109 109),Z2280,Z2280⟩,⟨Z3500,(R Z6538 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z436,(R (R Z4648 u109 109) u127 127),(R (R Z7491 u18 18) u28 28),Z436⟩,⟨Z1459,Z5436,Z1459,Z1459⟩,⟨Z2632,(R Z5976 u18 18),Z2632,Z2632⟩,⟨Z3691,(R Z6757 u99 99),Z3691,Z3691⟩⟩,⟨⟨Z686,Z4985,(R Z7627 u47 47),Z686⟩,⟨(R Z1759 u102 102),(R (R Z5528 u93 93) u117 117),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u57 Z2941 57),Z6138,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3875,Z6892,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4246,(R Z7100 u99 99),(R u1 Z36 1)⟩,⟨Z1047,(R (R Z5123 u84 84) u117 117),(R Z7826 u99 99),Z1047⟩,⟨Z2074,(R Z5675 u107 107),Z2074,Z2074⟩,⟨Z3324,(R (R Z6374 u18 18) u99 99),Z3324,Z3324⟩⟩,⟨⟨(R u71 Z321 71),(R Z4467 u127 127),(R Z7302 u80 80),(R u71 Z321 71)⟩,⟨(R u120 Z1224 120),(R Z5246 u127 127),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u126 Z2393 126),(R (R Z5810 u107 107) u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3531,(R Z6592 u47 47),Z3531,Z3531⟩⟩,⟨⟨(R Z515 u12 12),(R Z4716 u117 117),(R Z7516 u18 18),(R Z515 u12 12)⟩,⟨Z1562,(R Z5465 u109 109),Z1562,Z1562⟩,⟨(R u116 Z2700 116),Z6012,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3738,(R Z6801 u18 18),Z3738,Z3738⟩⟩,⟨⟨(R u7 Z722 7),(R Z5017 u117 117),(R Z7693 u28 28),(R u7 Z722 7)⟩,⟨Z1820,(R (R Z5564 u93 93) u109 109),Z1820,Z1820⟩,⟨(R u121 Z2957 121),Z6184,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z3939 u107 107),Z6924,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨Z88,Z4342,(R Z7167 u47 47),Z88⟩,⟨Z1105,(R Z5152 u84 84),Z1105,Z1105⟩,⟨(R (R Z2161 u46 46) u58 58),Z5700,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3375,Z6416,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z338 7),Z4562,(R Z7377 u99 99),(R u7 Z338 7)⟩,⟨Z1341,(R (R Z5284 u107 107) u127 127),Z1341,Z1341⟩,⟨Z2485,(R (R (R Z5834 u109 109) u117 117) u127 127),Z2485,Z2485⟩,⟨Z3579,(R Z6652 u99 99),Z3579,Z3579⟩⟩,⟨⟨(R u76 Z592 76),Z4924,(R (R Z7546 u18 18) u99 99),(R u76 Z592 76)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5486 u109 109),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2744,Z6052,Z2744,Z2744⟩,⟨Z3786,(R Z6843 u28 28),Z3786,Z3786⟩⟩,⟨⟨Z811,Z5037,(R Z7735 u28 28),Z811⟩,⟨(R u116 Z1860 116),(R Z5589 u107 107),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u57 Z3029 57),Z6232,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R Z4091 u109 109),(R (R Z6949 u18 18) u28 28),(R Z4091 u109 109),(R Z4091 u109 109)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4386 u93 93) u107 107),(R Z7211 u18 18),(R Z190 u84 84)⟩,⟨(R u7 Z1132 7),(R Z5176 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2204,(R (R Z5767 u109 109) u127 127),Z2204,Z2204⟩,⟨Z3428,Z6472,Z3428,Z3428⟩⟩,⟨⟨(R u1 Z392 1),(R Z4614 u107 107),(R (R Z7445 u28 28) u80 80),(R u1 Z392 1)⟩,⟨Z1376,(R Z5312 u127 127),Z1376,Z1376⟩,⟨Z2560,(R Z5864 u117 117),Z2560,Z2560⟩,⟨Z3619,Z6715,Z3619,Z3619⟩⟩,⟨⟨Z626,(R Z4962 u117 117),(R Z7592 u28 28),Z626⟩,⟨(R u1 Z1666 1),(R Z5509 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2842,(R Z6092 u47 47),Z2842,Z2842⟩,⟨Z3833,(R Z6865 u99 99),Z3833,Z3833⟩⟩,⟨⟨Z909,(R (R Z5065 u84 84) u109 109),(R Z7759 u28 28),Z909⟩,⟨(R u38 Z1927 38),(R (R Z5621 u107 107) u117 117),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u116 Z3106 116),(R (R Z6294 u18 18) u80 80),(R u116 Z3106 116),(R u116 Z3106 116)⟩,⟨(R (R Z4135 u84 84) u93 93),(R Z6996 u28 28),(R (R Z4135 u84 84) u93 93),(R (R Z4135 u84 84) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4208,(R (R Z7072 u28 28) u80 80),(R u65 Z22 65)⟩,⟨(R Z967 u84 84),(R (R (R Z5106 u84 84) u93 93) u107 107),(R Z7802 u99 99),(R Z967 u84 84)⟩,⟨(R u71 Z2018 71),(R (R Z5649 u117 117) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3229,(R Z6350 u18 18),Z3229,Z3229⟩⟩,⟨⟨(R u7 Z303 7),Z4429,(R Z7273 u99 99),(R u7 Z303 7)⟩,⟨Z1177,(R (R Z5226 u93 93) u107 107),Z1177,Z1177⟩,⟨(R u76 Z2284 76),(R (R Z5794 u107 107) u109 109),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3506,(R Z6550 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u26 Z460 26),(R Z4671 u127 127),(R Z7496 u18 18),(R u26 Z460 26)⟩,⟨(R Z1470 u30 30),Z5441,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2637 u52 52),Z5984,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3710,Z6771,Z3710,Z3710⟩⟩,⟨⟨(R Z699 u80 80),(R Z4990 u127 127),(R Z7644 u28 28),(R Z699 u80 80)⟩,⟨(R Z1763 u102 102),(R Z5546 u93 93),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u57 Z2945 57),Z6150,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3879,Z6896,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4252 u127 127),(R (R Z7130 u28 28) u99 99),(R u1 Z44 1)⟩,⟨(R Z1072 u117 117),(R (R Z5129 u84 84) u107 107),(R Z7834 u47 47),(R Z1072 u117 117)⟩,⟨Z2083,(R Z5682 u109 109),Z2083,Z2083⟩,⟨Z3333,(R Z6382 u18 18),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z326 71),(R Z4483 u109 109),(R Z7316 u18 18),(R u71 Z326 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5254 u117 117),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z5817 u109 109),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3547,Z6608,Z3547,Z3547⟩⟩,⟨⟨(R u76 Z522 76),(R Z4732 u127 127),(R (R Z7523 u18 18) u28 28),(R u76 Z522 76)⟩,⟨Z1566,Z5471,Z1566,Z1566⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6020 u47 47),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3758,Z6810,Z3758,Z3758⟩⟩,⟨⟨(R u71 Z748 71),(R Z5022 u107 107),(R Z7705 u99 99),(R u71 Z748 71)⟩,⟨Z1827,(R (R Z5568 u93 93) u117 117),Z1827,Z1827⟩,⟨(R u121 Z2961 121),(R Z6196 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z3971 u127 127),Z6928,(R Z3971 u127 127),(R Z3971 u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4354 u117 117),Z7179,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1114,(R (R Z5158 u84 84) u107 107),Z1114,Z1114⟩,⟨Z2169,(R Z5707 u127 127),Z2169,Z2169⟩,⟨Z3384,Z6432,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z342 7),(R Z4575 u117 117),(R Z7392 u47 47),(R u7 Z342 7)⟩,⟨Z1358,(R (R Z5291 u109 109) u127 127),Z1358,Z1358⟩,⟨(R (R Z2504 u80 80) u128 128),Z5841,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3594,Z6672,Z3594,Z3594⟩⟩,⟨⟨(R u76 Z596 76),Z4931,(R Z7553 u18 18),(R u76 Z596 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5490 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z6064 u28 28),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,⟨Z3801,Z6848,Z3801,Z3801⟩⟩,⟨⟨(R u1 Z828 1),Z5045,(R (R Z7741 u28 28) u99 99),(R u1 Z828 1)⟩,⟨(R Z1866 u99 99),Z5596,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u57 Z3033 57),Z6244,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R Z4107 u117 117),(R Z6955 u18 18),(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4391 u93 93) u109 109),Z7222,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5181 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2243,Z5772,Z2243,Z2243⟩,⟨Z3445,(R Z6484 u47 47),Z3445,Z3445⟩⟩,⟨⟨(R u1 Z402 1),(R Z4627 u109 109),(R (R (R Z7450 u28 28) u47 47) u80 80),(R u1 Z402 1)⟩,⟨Z1388,(R (R Z5422 u93 93) u107 107),Z1388,Z1388⟩,⟨(R (R Z2585 u18 18) u58 58),(R Z5895 u80 80),(R (R Z2585 u18 18) u58 58),(R (R Z2585 u18 18) u58 58)⟩,⟨Z3645,Z6726,Z3645,Z3645⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4967 u93 93),(R Z7602 u47 47),(R (R Z650 u93 93) u109 109)⟩,⟨(R u65 Z1694 65),(R Z5514 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6108,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z3854,Z6877,Z3854,Z3854⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5071 u84 84),(R (R Z7767 u28 28) u47 47),(R (R Z914 u84 84) u90 90)⟩,⟨(R u38 Z1934 38),(R Z5626 u109 109),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6308 u80 80),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,⟨(R (R Z4154 u84 84) u107 107),Z7011,(R (R Z4154 u84 84) u107 107),(R (R Z4154 u84 84) u107 107)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39155 ok39155)
