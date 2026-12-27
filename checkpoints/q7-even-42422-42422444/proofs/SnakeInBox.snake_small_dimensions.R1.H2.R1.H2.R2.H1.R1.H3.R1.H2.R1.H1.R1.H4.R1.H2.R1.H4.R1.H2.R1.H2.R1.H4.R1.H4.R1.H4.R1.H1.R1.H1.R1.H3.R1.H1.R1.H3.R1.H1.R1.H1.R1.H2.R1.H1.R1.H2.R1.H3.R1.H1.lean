import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s38966 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1026904286984699928) (lf 57349) (lf 57349)) (node (lf 14966579351) (lf 9150395803058917769260) (lf 14966579351) (lf 14966579351)) (node (lf 5570617411) (lf 8855446081551400173658) (lf 5570617411) (lf 5570617411)) (node (lf 1099008066820260004) (lf 6272523563778688778248) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 614411) (lf 1080969471201902603) (lf 614411) (lf 614411)) (node (lf 10847144907794593103878) (lf 8855274923874838855732) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119860593524939) (lf 1103475376589717516) (lf 119860593524939) (lf 119860593524939)) (node (lf 62129789796432) (lf 7453367388276404027404) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 10403094675) (lf 94568200896536) (lf 10403094675) (lf 10403094675)) (node (lf 1062946280693858444) (lf 119860458373196) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 48933972254741) (lf 1130514567479771162) (lf 48933972254741) (lf 48933972254741)) (node (lf 2105581) (lf 101166210678822) (lf 2105581) (lf 2105581))) (node (node (lf 10268876937) (lf 6641602571436743295004) (lf 10268876937) (lf 10268876937)) (node (lf 3557064724) (lf 9150503900445091135552) (lf 3557064724) (lf 3557064724)) (node (lf 120410684874907) (lf 1103503966308384816) (lf 120410684874907) (lf 120410684874907)) (lf 3277083))) (node (node (node (lf 1597573) (lf 1116987274648551468) (lf 1597573) (lf 1597573)) (node (lf 1008893188419813520) (lf 8412580083304722071596) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 11953940561512599404548) (lf 1035951066711900256) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1108016365720846502) (lf 5682263784414951669772) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 112711552835717) (lf 1035944471588290644) (lf 112711552835717) (lf 112711552835717)) (node (lf 12416491657) (lf 8043735278220454035508) (lf 12416491657) (lf 12416491657)) (node (lf 1062970472097464516) (lf 1103473178103300116) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 679987) (lf 828753600833699860) (lf 679987) (lf 679987))) (node (node (lf 46732801155093) (lf 8855247886883911794712) (lf 46732801155093) (lf 46732801155093)) (node (lf 11745452199) (lf 126458467762266) (lf 11745452199) (lf 11745452199)) (node (lf 135254830153938) (lf 134701180911652) (lf 135254830153938) (lf 135254830153938)) (node (lf 17249018049) (lf 8781559999676346351658) (lf 17249018049) (lf 17249018049))) (node (node (lf 85232590831888008332066826) (lf 112160655638556) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 136902151184537) (lf 1116998268758081600) (lf 136902151184537) (lf 136902151184537)) (node (lf 1826911) (lf 134706147819630) (lf 1826911) (lf 1826911)) (lf 3309867))) (node (node (node (lf 2483200005) (lf 1116991671687872523) (lf 2483200005) (lf 2483200005)) (node (lf 11476983971) (lf 8412697176895033917484) (lf 11476983971) (lf 11476983971)) (node (lf 117111747289221) (lf 1103463281693196296) (lf 117111747289221) (lf 117111747289221)) (node (lf 58830449360938) (lf 6272586616372495335436) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 81605370723245044590002182) (lf 1026943867054456843) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 90068884532267570048622602) (lf 8855446060660679245876) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449862223) (lf 1103503964429336596) (lf 7449862223) (lf 7449862223)) (node (lf 1728691) (lf 101165136740374) (lf 1728691) (lf 1728691))) (node (node (lf 99516339626117) (lf 8412580072309605793816) (lf 99516339626117) (lf 99516339626117)) (node (lf 11216124835161333661712) (lf 16107044970) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 15101272277) (lf 137999850012710) (lf 15101272277) (lf 15101272277)) (node (lf 3211529) (lf 1071961177267748926) (lf 3211529) (lf 3211529))) (node (node (lf 981886983952621714) (lf 8412634117704157593628) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1126004372998013082) (lf 9150593979034708475980) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332690018385) (lf 1130534361507938372) (lf 53332690018385) (lf 53332690018385)) (lf 3342663))) (node (node (node (lf 319495) (lf 15435874315) (lf 319495) (lf 319495)) (node (lf 15369281699) (lf 1116987273641803820) (lf 15369281699) (lf 15369281699)) (node (lf 1663051) (lf 1103492968507588616) (lf 1663051) (lf 1663051)) (node (lf 7449960495) (lf 7453250294686092181516) (lf 7449960495) (lf 7449960495))) (node (node (lf 3288473609) (lf 131950455947370) (lf 3288473609) (lf 3288473609)) (node (lf 26391299309580) (lf 123157785346106) (lf 26391299309580) (lf 26391299309580)) (node (lf 6107603027) (lf 137998776270870) (lf 6107603027) (lf 6107603027)) (node (lf 8121139304) (lf 7231979450987862016036) (lf 8121139304) (lf 8121139304))) (node (node (lf 10671562903) (lf 8265123213309972791320) (lf 10671562903) (lf 10671562903)) (node (lf 1466419) (lf 981886980462428218) (lf 1466419) (lf 1466419)) (node (lf 15101272217) (lf 1130525563669954602) (lf 15101272217) (lf 15101272217)) (node (lf 3326223) (lf 1071964470836527172) (lf 3326223) (lf 3326223))) (node (node (lf 990878240020267148) (lf 1026906484061798428) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362584112) (lf 1008922871877861460) (lf 4362584112) (lf 4362584112)) (node (lf 15504023779) (lf 134704670638160) (lf 15504023779) (lf 15504023779)) (lf 3342687)))) (node (node (node (node (lf 548869) (lf 810733703893778460) (lf 548869) (lf 548869)) (node (lf 15100797085) (lf 119858310889516) (lf 15100797085) (lf 15100797085)) (node (lf 14161633475) (lf 8855464095949909688410) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 828743704423596040) (lf 1892455) (lf 1892455))) (node (node (lf 42333143932933) (lf 1008918473160097803) (lf 42333143932933) (lf 42333143932933)) (node (lf 11745419427) (lf 8265006135112823734324) (lf 11745419427) (lf 11745419427)) (node (lf 44535388921925) (lf 138001058463756) (lf 44535388921925) (lf 44535388921925)) (node (lf 141303419363505) (lf 909804097522712588) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12013723795) (lf 8264916047727113371672) (lf 12013723795) (lf 12013723795)) (node (lf 4228259887) (lf 13691076684) (lf 4228259887) (lf 4228259887)) (node (lf 48384216432660) (lf 137999044902938) (lf 48384216432660) (lf 48384216432660)) (node (lf 1941725) (lf 909818389160575014) (lf 1941725) (lf 1941725))) (node (node (lf 119309428007061) (lf 774704904928591900) (lf 119309428007061) (lf 119309428007061)) (node (lf 1098979476296319140) (lf 8855392024062220468288) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9224362949183415074970) (lf 1103512762401538096) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3195173))) (node (node (node (lf 1335443) (lf 12080021515) (lf 1335443) (lf 1335443)) (node (lf 1008911880117485712) (lf 8043699245025388494892) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 14295802051) (lf 1117015860944126048) (lf 14295802051) (lf 14295802051)) (node (lf 1108016365720846502) (lf 6493920523659648335884) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 918828891648401540) (lf 1117009263874179079) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 96768164659336) (lf 954862084163272756) (lf 96768164659336) (lf 96768164659336)) (node (lf 8707854107422429315212) (lf 1130500273425743892) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007267) (lf 855785094202769428) (lf 2007267) (lf 2007267))) (node (node (lf 83417800140907063963435012) (lf 112160387203096) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040452263) (lf 125359358771296) (lf 16040452263) (lf 16040452263)) (node (lf 135254830153878) (lf 137999715991588) (lf 135254830153878) (lf 135254830153878)) (node (lf 1157561459784024256) (lf 855785096081817648) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 120407194837147) (lf 126454307012636) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638576115755) (lf 8486457149184428113996) (lf 34638576115755) (lf 34638576115755)) (node (lf 6376087631) (lf 1130514569895690302) (lf 6376087631) (lf 6376087631)) (lf 3309873))) (node (node (node (lf 10000343173) (lf 13690830855) (lf 10000343173) (lf 10000343173)) (node (lf 15235113123) (lf 8412724198492798189612) (lf 15235113123) (lf 15235113123)) (node (lf 1468216364241534982) (lf 1103472077786349576) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 15906676941) (lf 8191048000041778364428) (lf 15906676941) (lf 15906676941))) (node (node (lf 1695889) (lf 1080987063388209163) (lf 1695889) (lf 1695889)) (node (lf 102816082649251) (lf 8855464075059188760628) (lf 102816082649251) (lf 102816082649251)) (node (lf 130856783569098) (lf 1103512760522489876) (lf 130856783569098) (lf 130856783569098)) (node (lf 2007253) (lf 7453250302382673575962) (lf 2007253) (lf 2007253))) (node (node (lf 6641530511650192507012) (lf 7822338305145354944536) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16174686383) (lf 9150449853951027707962) (lf 16174686383) (lf 16174686383)) (node (lf 1843417) (lf 137999850209318) (lf 1843417) (lf 1843417)) (node (lf 3326217) (lf 1071967774337515594) (lf 3326217) (lf 3326217))) (node (node (lf 1946370060) (lf 8412670146501176623132) (lf 1946370060) (lf 1946370060)) (node (lf 4362592315) (lf 9150611993433217990732) (lf 4362592315) (lf 4362592315)) (node (lf 6510280784) (lf 134704670638150) (lf 6510280784) (lf 6510280784)) (lf 3178833))) (node (node (node (lf 1368199) (lf 16107044875) (lf 1368199) (lf 1368199)) (node (lf 12148121765) (lf 112162266251316) (lf 12148121765) (lf 12148121765)) (node (lf 58829979639883) (lf 1103500665089097736) (lf 58829979639883) (lf 58829979639883)) (node (lf 132507192058031) (lf 8781415867995595816972) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1187981) (lf 136347495776267) (lf 1187981) (lf 1187981)) (node (lf 97318390292621) (lf 131953878499386) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698586323) (lf 137998776467478) (lf 14698586323) (lf 14698586323)) (node (lf 141303956054201) (lf 882795692287361060) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 13745439023113) (lf 8486511163792654336024) (lf 13745439023113) (lf 13745439023113)) (node (lf 3959840803) (lf 1008908578226700346) (lf 3959840803) (lf 3959840803)) (node (lf 50033349713947) (lf 134702523875376) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277077) (lf 1071967769371410506) (lf 3277077) (lf 3277077))) (node (node (lf 6375596059) (lf 8855473069064303984668) (lf 6375596059) (lf 6375596059)) (node (lf 106115691389105) (lf 1026937270387376212) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007331) (lf 134706147213392) (lf 15504007331) (lf 15504007331)) (lf 3309929)))) (node (node (node (node (lf 548875) (lf 1026906486007955484) (lf 548875) (lf 548875)) (node (lf 15100780697) (lf 11543593004) (lf 15100780697) (lf 15100780697)) (node (lf 46734412128323) (lf 9150621008329054142554) (lf 46734412128323) (lf 46734412128323)) (node (lf 57731273252903) (lf 6493992579054663139336) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81000834017446539126980612) (lf 1117004866834595916) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879637157) (lf 7822338320538517733428) (lf 11879637157) (lf 11879637157)) (node (lf 43985633099788) (lf 134699570298892) (lf 43985633099788) (lf 43985633099788)) (node (lf 1153054011731837104) (lf 828744804740546580) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1220629) (lf 8855211858086892765208) (lf 1220629) (lf 1220629)) (node (lf 7449468971) (lf 123159530176596) (lf 7449468971) (lf 7449468971)) (node (lf 9003002018649834406036) (lf 1103478676735262756) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986733119) (lf 792726999885283370) (lf 7986733119) (lf 7986733119))) (node (node (lf 119309428007049) (lf 7822230220953321111580) (lf 119309428007049) (lf 119309428007049)) (node (lf 1098979476296204436) (lf 981890278997311552) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14832853197) (lf 16443179078) (lf 14832853197) (lf 14832853197)) (lf 3227943))) (node (node (node (lf 1089541) (lf 1008905281637974068) (lf 1089541) (lf 1089541)) (node (lf 2886000675) (lf 8043735273822407524396) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182403) (lf 1117018059967381604) (lf 125908377182403) (lf 125908377182403)) (node (lf 66528037642341) (lf 666609715362562060) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 139271) (lf 1008926169741606923) (lf 139271) (lf 139271)) (node (lf 1400875) (lf 8412697181293080428596) (lf 1400875) (lf 1400875)) (node (lf 5436465223) (lf 1130507970007253012) (lf 5436465223) (lf 5436465223)) (node (lf 2023651) (lf 972878684514615316) (lf 2023651) (lf 2023651))) (node (node (lf 99516339626131) (lf 125354526933016) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737416605713) (lf 136354475212896) (lf 35737416605713) (lf 35737416605713)) (node (lf 53332287332377) (lf 1130500274633703462) (lf 53332287332377) (lf 53332287332377)) (node (lf 3227907) (lf 8781560002974881234992) (lf 3227907) (lf 3227907))) (node (node (lf 102815008776339) (lf 8264979100320919928860) (lf 102815008776339) (lf 102815008776339)) (node (lf 34088820293658) (lf 8265123241897275113548) (lf 34088820293658) (lf 34088820293658)) (node (lf 123710025195727) (lf 134702925938750) (lf 123710025195727) (lf 123710025195727)) (lf 3195205))) (node (node (node (lf 11074117765) (lf 14228185172) (lf 11074117765) (lf 11074117765)) (node (lf 55528894275619) (lf 9150593961442522431532) (lf 55528894275619) (lf 55528894275619)) (node (lf 12027736546106338197510) (lf 1103478674856214536) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1957999) (lf 8191093036038052151308) (lf 1957999) (lf 1957999))) (node (node (lf 1433759) (lf 125353386131556) (lf 1433759) (lf 1433759)) (node (lf 102266125508770) (lf 9150620987438333214772) (lf 102266125508770) (lf 102266125508770)) (node (lf 62127843418129) (lf 1130496975025029142) (lf 62127843418129) (lf 62127843418129)) (node (lf 8121147495) (lf 7969759141945038684196) (lf 8121147495) (lf 8121147495))) (node (node (lf 7822230220957683957892) (lf 8486421091800106762264) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16174686381) (lf 9150503897146556252218) (lf 16174686381) (lf 16174686381)) (node (lf 1777817) (lf 1130500274902138922) (lf 1777817) (lf 1777817)) (node (lf 3260685) (lf 130854232637544) (lf 3260685) (lf 3260685))) (node (node (lf 10537361549) (lf 9150539909450900865052) (lf 10537361549) (lf 10537361549)) (node (lf 106115691405487) (lf 1117004865827848268) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101305049) (lf 134706147213382) (lf 15101305049) (lf 15101305049)) (lf 3342673))) (node (node (node (lf 1188959098322862084) (lf 102261695397899) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15369412773) (lf 125356405981236) (lf 15369412773) (lf 15369412773)) (node (lf 99740291233317385788735498) (lf 1130534357481406472) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131957436039342) (lf 855785093665898508) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1450129) (lf 7822122132363240767512) (lf 1450129) (lf 1450129)) (node (lf 130303739125901) (lf 119859653066816) (lf 130303739125901) (lf 130303739125901)) (node (lf 1728707) (lf 1130496975293464602) (lf 1728707) (lf 1728707)) (node (lf 1121531563521802424) (lf 828759099599880230) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 48380189507592) (lf 1026904285038542872) (lf 48380189507592) (lf 48380189507592)) (node (lf 12148170899) (lf 1035930175990972474) (lf 12148170899) (lf 12148170899)) (node (lf 50033282596890) (lf 1103489672657010736) (lf 50033282596890) (lf 50033282596890)) (node (lf 3211543) (lf 1071975465952804952) (lf 3211543) (lf 3211543))) (node (node (lf 1302683) (lf 9150666010240467468316) (lf 1302683) (lf 1302683)) (node (lf 12953526449) (lf 8855473099850629562452) (lf 12953526449) (lf 12953526449)) (node (lf 57731139018789) (lf 134705073422430) (lf 57731139018789) (lf 57731139018789)) (lf 3252619)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954857684640038923) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12953264273) (lf 8043618180232095678508) (lf 12953264273) (lf 12953264273)) (node (lf 46734412128261) (lf 8486529217773582450784) (lf 46734412128261) (lf 46734412128261)) (node (lf 4353927054535982596134) (lf 101164197134344) (lf 4353927054535982596134) (lf 4353927054535982596134))) (node (node (lf 112710479126669) (lf 1008922873824018516) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879637129) (lf 8486421107193269551156) (lf 11879637129) (lf 11879637129)) (node (lf 121509793849485) (lf 1130534357749841932) (lf 121509793849485) (lf 121509793849485)) (node (lf 974931) (lf 7231862348601457147924) (lf 974931) (lf 974931))) (node (node (lf 46732801122323) (lf 8043591147639215128600) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702699) (lf 131955623329876) (lf 11879702699) (lf 11879702699)) (node (lf 16577716441) (lf 1130507971080994852) (lf 16577716441) (lf 16577716441)) (node (lf 7919616062) (lf 101166479114282) (lf 7919616062) (lf 7919616062))) (node (node (lf 50031738724379) (lf 8855247889082935050268) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622837) (lf 9150611986836148224064) (lf 16711622837) (lf 16711622837)) (node (lf 15101304989) (lf 16845832272) (lf 15101304989) (lf 15101304989)) (lf 3162411))) (node (node (node (lf 4630585349) (lf 98963160465419) (lf 4630585349) (lf 4630585349)) (node (lf 11208532131) (lf 954857686116761644) (lf 11208532131) (lf 11208532131)) (node (lf 15369674949) (lf 9150666050922397696102) (lf 15369674949) (lf 15369674949)) (node (lf 58830516477995) (lf 8191020978444014092300) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 647179) (lf 1080983764853276683) (lf 647179) (lf 647179)) (node (lf 58827831877675) (lf 9150566944242804670516) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989323) (lf 1130514567077117972) (lf 6375989323) (lf 6375989323)) (node (lf 2056403) (lf 7969849205141493235732) (lf 2056403) (lf 2056403))) (node (node (lf 99516339658901) (lf 136349643374616) (lf 99516339658901) (lf 99516339658901)) (node (lf 11215908654132681342992) (lf 136354743648356) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1549291054346960920) (lf 134701315047462) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 3318163) (lf 8781623053369664536624) (lf 3318163) (lf 3318163))) (node (node (lf 837756402579759250) (lf 9150422815860589019164) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105015911211163) (lf 8412724216084984234060) (lf 105015911211163) (lf 105015911211163)) (node (lf 14967070927) (lf 138001863196740) (lf 14967070927) (lf 14967070927)) (lf 3211591))) (node (node (node (lf 13221798021) (lf 15301927012) (lf 13221798021) (lf 13221798021)) (node (lf 10773348923200854310916) (lf 1035922479409578028) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1605768) (lf 1130507969201946632) (lf 1605768) (lf 1605768)) (node (lf 62129856897071) (lf 828755799320117260) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1187857) (lf 1117018060974129252) (lf 1187857) (lf 1187857)) (node (lf 26941055131661) (lf 105565599039546) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553901350691461298487312) (lf 138001058545686) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023655) (lf 855785095276511268) (lf 2023655) (lf 2023655))) (node (node (lf 10256524826167014998022) (lf 8486457120597125791768) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16174817457) (lf 8855392020763685584954) (lf 16174817457) (lf 16174817457)) (node (lf 16711885013) (lf 138000118366250) (lf 16711885013) (lf 16711885013)) (node (lf 3211535) (lf 104460584534078) (lf 3211535) (lf 3211535))) (node (node (lf 121506572230797) (lf 8486511165991677591580) (lf 121506572230797) (lf 121506572230797)) (node (lf 864796144299262110) (lf 981901274113589332) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6913040483) (lf 1130525565817438282) (lf 6913040483) (lf 6913040483)) (lf 3342681))) (node (node (node (lf 1253513) (lf 1116994970222805003) (lf 1253513) (lf 1253513)) (node (lf 125905692565637) (lf 136351522422836) (lf 125905692565637) (lf 125905692565637)) (node (lf 120410416439491) (lf 1130488178260787212) (lf 120410416439491) (lf 120410416439491)) (node (lf 62129856913489) (lf 1071957875780075532) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1812127763) (lf 702645111867277336) (lf 1812127763) (lf 1812127763)) (node (lf 792728653582860428) (lf 12885770304) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1744981) (lf 1130507970409906202) (lf 1744981) (lf 1744981)) (node (lf 2105595) (lf 909828290939273254) (lf 2105595) (lf 2105595))) (node (node (lf 10268893321) (lf 9150620972045170425880) (lf 10268893321) (lf 10268893321)) (node (lf 29140480991253) (lf 9150666026733141884986) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510733373595) (lf 1130514568956166192) (lf 121510733373595) (lf 121510733373595)) (lf 3326231)) (node (node (lf 10671579287) (lf 8043591158634331406380) (lf 10671579287) (lf 10671579287)) (node (lf 4765294659) (lf 9150666041026793046100) (lf 4765294659) (lf 4765294659)) (node (lf 57181383196708) (lf 138004682096744) (lf 57181383196708) (lf 57181383196708)) (lf 810731504870522904))))) (node (node (node (node (node (lf 90117) (lf 1035911486239457304) (lf 90117) (lf 90117)) (node (lf 14966841503) (lf 105564659515436) (lf 14966841503) (lf 14966841503)) (node (lf 13624713411) (lf 9150593986731289870426) (lf 13624713411) (lf 13624713411)) (node (lf 1099004218327990436) (lf 6493884492663606050824) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1155085) (lf 954875280248963148) (lf 1155085) (lf 1155085)) (node (lf 1324114368157466630) (lf 9150422829054728552500) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 119860459299010) (lf 1130496974353940492) (lf 119860459299010) (lf 119860459299010)) (node (lf 62129789796400) (lf 909804095509413900) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 12013707411) (lf 7527046284777389129752) (lf 12013707411) (lf 12013707411)) (node (lf 1433647) (lf 123158993305676) (lf 1433647) (lf 1433647)) (node (lf 48384216547396) (lf 137999044706330) (lf 48384216547396) (lf 48384216547396)) (node (lf 2105565) (lf 1071957877524906022) (lf 2105565) (lf 2105565))) (node (node (lf 12416393365) (lf 94568469331996) (lf 12416393365) (lf 12416393365)) (node (lf 101716973740197) (lf 8043735284817523802176) (lf 101716973740197) (lf 101716973740197)) (node (lf 9224371956933029675210) (lf 1130525564072607792) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3293467))) (node (node (node (lf 1204359) (lf 1116987273641295883) (lf 1204359) (lf 1204359)) (node (lf 1008911880251736216) (lf 864785693569187884) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 11953940565910645915652) (lf 8855473106447699329120) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 130857387704486) (lf 6051198665889813790732) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 112711552966797) (lf 116557293109332) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416589961) (lf 8265096207105371308084) (lf 12416589961) (lf 12416589961)) (node (lf 990904631520952460) (lf 1130494775867523092) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 64877763379250) (lf 6494019607249497178132) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 29139004465157) (lf 9150395792063801491480) (lf 29139004465157) (lf 29139004465157)) (node (lf 12819226795) (lf 14630600794) (lf 12819226795) (lf 12819226795)) (node (lf 122060287918230) (lf 137999715794980) (lf 122060287918230) (lf 122060287918230)) (node (lf 17248952545) (lf 999892582073499690) (lf 17248952545) (lf 17248952545))) (node (node (lf 85232590957989897477251082) (lf 116558702215196) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16711622809) (lf 8043735291414593568844) (lf 16711622809) (lf 16711622809)) (node (lf 6510338139) (lf 138004682702958) (lf 6510338139) (lf 6510338139)) (lf 3178801))) (node (node (node (lf 4630683653) (lf 12482723847) (lf 4630683653) (lf 4630683653)) (node (lf 12013854883) (lf 8486484153190006341676) (lf 12013854883) (lf 12013854883)) (node (lf 125907840311429) (lf 1130484879457419272) (lf 125907840311429) (lf 125907840311429)) (node (lf 16175177957) (lf 7010456379322219577356) (lf 16175177957) (lf 16175177957))) (node (node (lf 1187975) (lf 1035951068658057312) (lf 1187975) (lf 1187975)) (node (lf 90068884532267569981440010) (lf 9150593965840568942644) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972619) (lf 1130525562193559572) (lf 14966972619) (lf 14966972619)) (node (lf 9224480056518695862450) (lf 972878684648833046) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 117108525670533) (lf 8486367048604578218008) (lf 117108525670533) (lf 117108525670533)) (node (lf 11879702701) (lf 16643981418) (lf 11879702701) (lf 11879702701)) (node (lf 1777877) (lf 1103500667102363686) (lf 1777877) (lf 1777877)) (node (lf 3227913) (lf 130854232637510) (lf 3227913) (lf 3227913))) (node (node (lf 1286173) (lf 8486421093999130017820) (lf 1286173) (lf 1286173)) (node (lf 1126002723126591642) (lf 8486529206778466173004) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 53332622901328) (lf 138002265882694) (lf 53332622901328) (lf 53332622901328)) (lf 3162443))) (node (node (node (lf 581639) (lf 868363) (lf 581639) (lf 581639)) (node (lf 99517413499043) (lf 9150666019036560490540) (lf 99517413499043) (lf 99517413499043)) (node (lf 50032947060803) (lf 1130514566271811592) (lf 50032947060803) (lf 50032947060803)) (node (lf 7449927759) (lf 7969759128750899150860) (lf 7449927759) (lf 7449927759))) (node (node (lf 5435957257) (lf 131948912394251) (lf 5435957257) (lf 5435957257)) (node (lf 24741830492172) (lf 125356808634426) (lf 24741830492172) (lf 24741830492172)) (node (lf 6107586627) (lf 1103500666028621846) (lf 6107586627) (lf 6107586627)) (node (lf 8121139288) (lf 855774093852000292) (lf 8121139288) (lf 8121139288))) (node (node (lf 10671546515) (lf 981868288764755992) (lf 10671546515) (lf 10671546515)) (node (lf 3959857203) (lf 8855419042361449857082) (lf 3959857203) (lf 3959857203)) (node (lf 16711884953) (lf 134701583761450) (lf 16711884953) (lf 16711884953)) (node (lf 3178773) (lf 111057654333510) (lf 3178773) (lf 3178773))) (node (node (lf 1302559) (lf 8855464061865049227292) (lf 1302559) (lf 1302559)) (node (lf 532542) (lf 8855446078252865290324) (lf 532542) (lf 532542)) (node (lf 15369789635) (lf 138003608223824) (lf 15369789635) (lf 15369789635)) (lf 3178857)))) (node (node (node (node (lf 155655) (lf 10469212171) (lf 155655) (lf 155655)) (node (lf 15101075615) (lf 123156845821996) (lf 15101075615) (lf 15101075615)) (node (lf 15235375299) (lf 9150612001129799385178) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616135) (lf 828744803935240200) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 42334217805837) (lf 1026932871938015243) (lf 42334217805837) (lf 42334217805837)) (node (lf 15503515811) (lf 864790091615698996) (lf 15503515811) (lf 15503515811)) (node (lf 44535388921869) (lf 1130507969470382092) (lf 44535388921869) (lf 44535388921869)) (node (lf 140753663541484) (lf 8781559983183671934988) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 14161207443) (lf 8412490000317058220056) (lf 14161207443) (lf 14161207443)) (node (lf 7449485359) (lf 131955086458956) (lf 7449485359) (lf 7449485359)) (node (lf 117112149942421) (lf 1130534358689366042) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153058959936815324) (lf 909818391173873702) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 12416393353) (lf 9150359765465805717532) (lf 12416393353) (lf 12416393353)) (node (lf 1098979476296319124) (lf 9150539929242110165056) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9224371956382669815962) (lf 1130534360165761072) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3227941))) (node (node (node (lf 1597587) (lf 864790088797028363) (lf 1597587) (lf 1597587)) (node (lf 1335331) (lf 8265060173910305767468) (lf 1335331) (lf 1335331)) (node (lf 15369543875) (lf 9150666047623862812768) (lf 15369543875) (lf 15369543875)) (node (lf 62129454243941) (lf 828743704692031500) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 918828892453732493) (lf 1117009264881107028) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 101166211170440) (lf 8855392017465150701620) (lf 101166211170440) (lf 101166211170440)) (node (lf 1062970472097415308) (lf 134702523645972) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2007251) (lf 101165002440724) (lf 2007251) (lf 2007251))) (node (node (lf 83418980732527781374738436) (lf 116558433779736) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040583343) (lf 126458870415456) (lf 16040583343) (lf 16040583343)) (node (lf 135254830104726) (lf 1130534359360454692) (lf 135254830104726) (lf 135254830104726)) (node (lf 3162371) (lf 972878686393663536) (lf 3162371) (lf 3162371))) (node (node (lf 102814874558611) (lf 10469851164) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638576115739) (lf 954875278302806092) (lf 34638576115739) (lf 34638576115739)) (node (lf 6376087583) (lf 138001460625470) (lf 6376087583) (lf 6376087583)) (lf 3326257))) (node (node (node (lf 11074084997) (lf 13691314252) (lf 11074084997) (lf 11074084997)) (node (lf 8338730055520019054755) (lf 8486511174787770613804) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027736546106338197510) (lf 1130493675550572552) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906676909) (lf 8781343810401557757964) (lf 15906676909) (lf 15906676909))) (node (node (lf 1302663) (lf 1117015861950873696) (lf 1302663) (lf 1302663)) (node (lf 837765199746654370) (lf 9150611980239078457396) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 53331750412365) (lf 1130534358286712852) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007221) (lf 828753601907441700) (lf 2007221) (lf 2007221))) (node (node (lf 7822122132367603810436) (lf 8043699234030272217112) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 132504104607919) (lf 8043699252721969889338) (lf 132504104607919) (lf 132504104607919)) (node (lf 16711950553) (lf 1103512761730449446) (lf 16711950553) (lf 16711950553)) (node (lf 3178765) (lf 12348883024) (lf 3178765) (lf 3178765))) (node (node (lf 15944663597068) (lf 8486457122796149047324) (lf 15944663597068) (lf 15944663597068)) (node (lf 4362592303) (lf 8855473095452583051340) (lf 4362592303) (lf 4362592303)) (node (lf 15101321437) (lf 138003608223814) (lf 15101321437) (lf 15101321437)) (lf 3211601))) (node (node (node (lf 1122313) (lf 16644104312) (lf 1122313) (lf 1122313)) (node (lf 11611185285) (lf 116560312827956) (lf 11611185285) (lf 11611185285)) (node (lf 58829979607107) (lf 1130525561388253192) (lf 58829979607107) (lf 58829979607107)) (node (lf 131957436235982) (lf 7453277316283856453644) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 11879456909) (lf 1117024657037197323) (lf 11879456909) (lf 11879456909)) (node (lf 130304007577771) (lf 136351925076026) (lf 130304007577771) (lf 130304007577771)) (node (lf 14295916739) (lf 1130534358420930582) (lf 14295916739) (lf 14295916739)) (node (lf 1153058410315284696) (lf 8781532974780047196196) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 48929945346069) (lf 1008889886529028120) (lf 48929945346069) (lf 48929945346069)) (node (lf 3959840787) (lf 1026922976736215098) (lf 3959840787) (lf 3959840787)) (node (lf 51683154083914) (lf 138001058758704) (lf 51683154083914) (lf 51683154083914)) (node (lf 3293461) (lf 118754235842640) (lf 3293461) (lf 3293461))) (node (node (lf 4228112407) (lf 9150620974244193681436) (lf 4228112407) (lf 4228112407)) (node (lf 12953575609) (lf 8855464092651374805076) (lf 12953575609) (lf 12953575609)) (node (lf 1035953273856082082) (lf 138004682096720) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3342697)))) (node (node (node (node (lf 286739) (lf 85770967531548) (lf 286739) (lf 286739)) (node (lf 12953297041) (lf 131952938975276) (lf 12953297041) (lf 12953297041)) (node (lf 55530505150531) (lf 1080983764853407834) (lf 55530505150531) (lf 55530505150531)) (node (lf 65428391780423) (lf 828753600028393480) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 81000834017453136196747268) (lf 1117004865827602443) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12416508069) (lf 8043699249423435006004) (lf 12416508069) (lf 12416508069)) (node (lf 42336164282380) (lf 137998105182220) (lf 42336164282380) (lf 42336164282380)) (node (lf 140753663541424) (lf 6272631656766815633428) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 29138736029715) (lf 9150359763266782461976) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228243495) (lf 125358553464916) (lf 4228243495) (lf 4228243495)) (node (lf 9002984002601856041108) (lf 1130500274499485732) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7449862207) (lf 855785095679164458) (lf 7449862207) (lf 7449862207))) (node (node (lf 7969822186296669536392) (lf 8412526031313100505116) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953526453) (lf 9150566950839874437184) (lf 12953526453) (lf 12953526453)) (node (lf 14832853149) (lf 16845832262) (lf 14832853149) (lf 14832853149)) (lf 3260711))) (node (node (node (lf 872488965) (lf 1026919680147488820) (lf 872488965) (lf 872488965)) (node (lf 3422904355) (lf 8265096202707324796972) (lf 3422904355) (lf 3422904355)) (node (lf 14295867589) (lf 9150666049822886068324) (lf 14295867589) (lf 14295867589)) (node (lf 1621357445551800420) (lf 7453151215494289850380) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 253969) (lf 1026940568519524363) (lf 253969) (lf 253969)) (node (lf 32438747504683) (lf 8486484157588052852788) (lf 32438747504683) (lf 32438747504683)) (node (lf 6376005711) (lf 1103489670777962516) (lf 6376005711) (lf 6376005711)) (node (lf 2023635) (lf 999900282278887444) (lf 2023635) (lf 2023635))) (node (node (lf 117108525670547) (lf 126454038577176) (lf 117108525670547) (lf 117108525670547)) (node (lf 62126769446957) (lf 126459138850916) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526426865689) (lf 134702523793446) (lf 66526426865689) (lf 66526426865689)) (node (lf 3252619) (lf 972874282441506864) (lf 3252619) (lf 3252619))) (node (node (lf 120407194820755) (lf 8412553052910864777244) (lf 120407194820755) (lf 120407194820755)) (node (lf 34088820228122) (lf 8412697194487219961932) (lf 34088820228122) (lf 34088820228122)) (node (lf 123710025195679) (lf 138001460822078) (lf 123710025195679) (lf 123710025195679)) (lf 3227973))) (node (node (node (lf 13221601413) (lf 14227767307) (lf 13221601413) (lf 13221601413)) (node (lf 55528894341157) (lf 8486529189186280128556) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564237449) (lf 1130500272620437512) (lf 14564237449) (lf 14564237449)) (node (lf 62129856929895) (lf 738667311682322444) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1695903) (lf 125351439925259) (lf 1695903) (lf 1695903)) (node (lf 102266259726498) (lf 1080962874132480052) (lf 102266259726498) (lf 102266259726498)) (node (lf 12396716473473078771788) (lf 1103478675795738646) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 974951) (lf 765702103586127908) (lf 974951) (lf 974951))) (node (node (lf 7822230220957885309060) (lf 9150503878454858579992) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 132504104607917) (lf 8265096210403906191418) (lf 132504104607917) (lf 132504104607917)) (node (lf 16711884953) (lf 138001058709546) (lf 16711884953) (lf 16711884953)) (node (lf 3293453) (lf 882809985267433534) (lf 3293453) (lf 3293453))) (node (node (lf 14832345243) (lf 8412697168098940895260) (lf 14832345243) (lf 14832345243)) (node (lf 106115691405471) (lf 9150666036628746534988) (lf 106115691405471) (lf 106115691405471)) (node (lf 17248821465) (lf 138004682096710) (lf 17248821465) (lf 17248821465)) (lf 3178841))) (node (node (node (lf 1188963496839159814) (lf 1080966172666970119) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 15369281669) (lf 126455917625396) (lf 15369281669) (lf 15369281669)) (node (lf 113813212455107) (lf 1103463281961631756) (lf 113813212455107) (lf 113813212455107)) (node (lf 1080995317645164718) (lf 909828289194442764) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1204243) (lf 8264843990133075312664) (lf 1204243) (lf 1204243)) (node (lf 97318390243469) (lf 123158187999296) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728659) (lf 1103478676064174106) (lf 1728659) (lf 1728659)) (node (lf 1153058410180837560) (lf 855785095410728998) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 10268893333) (lf 8855464059666025971736) (lf 10268893333) (lf 10268893333)) (node (lf 12550824099) (lf 8855473085556978401338) (lf 12550824099) (lf 12550824099)) (node (lf 122610379350219) (lf 134701986136112) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227927) (lf 1071978764487688286) (lf 3227927) (lf 3227927))) (node (node (lf 1302679) (lf 98967589650476) (lf 1302679) (lf 1302679)) (node (lf 17248559281) (lf 9150621005030519259220) (lf 17248559281) (lf 17248559281)) (node (lf 57181383442500) (lf 138003608305758) (lf 57181383442500) (lf 57181383442500)) (lf 3187075)))) (node (node (node (node (lf 1106053) (lf 981879282806915083) (lf 1106053) (lf 1106053)) (node (lf 15101075609) (lf 9150422824656682041388) (lf 15101075609) (lf 15101075609)) (node (lf 55530505150469) (lf 1026943867457142880) (lf 55530505150469) (lf 55530505150469)) (node (lf 131407143526567) (lf 101164197216264) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 112711552868493) (lf 1026937269984591879) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416508041) (lf 918833287144243252) (lf 12416508041) (lf 12416508041)) (node (lf 130305886871693) (lf 1103464382010146836) (lf 130305886871693) (lf 130305886871693)) (node (lf 974899) (lf 738671707447132180) (lf 974899) (lf 974899))) (node (node (lf 29139004497941) (lf 8264952076524132401176) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702695) (lf 136353669906516) (lf 11879702695) (lf 11879702695)) (node (lf 14967054487) (lf 134701180829732) (lf 14967054487) (lf 14967054487)) (node (lf 7382745150) (lf 1071957877793341482) (lf 7382745150) (lf 7382745150))) (node (node (lf 50031738740763) (lf 9150395794262824747036) (lf 50031738740763) (lf 50031738740763)) (node (lf 136901614280857) (lf 1035933474525855808) (lf 136901614280857) (lf 136901614280857)) (node (lf 14832804045) (lf 134704671424600) (lf 14832804045) (lf 14832804045)) (lf 3195179))) (node (node (node (lf 1409392645) (lf 1080962875676033076) (lf 1409392645) (lf 1409392645)) (node (lf 11476967587) (lf 8855392013067104190508) (lf 11476967587) (lf 11476967587)) (node (lf 14295801989) (lf 1117024657037197418) (lf 14295801989) (lf 14295801989)) (node (lf 60480320979018) (lf 666609717644263436) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 385055) (lf 1117012563415990362) (lf 385055) (lf 385055)) (node (lf 58827831894059) (lf 8412724202890844700724) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449731147) (lf 134700107169812) (lf 7449731147) (lf 7449731147)) (node (lf 2056371) (lf 828753600967917590) (lf 2056371) (lf 2056371))) (node (node (lf 117108525703317) (lf 8855274908481676066840) (lf 117108525703317) (lf 117108525703317)) (node (lf 11216124826914795126800) (lf 15435907174) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1549304248486494232) (lf 137999849930790) (lf 1549304248486494232) (lf 1549304248486494232)) (node (lf 3326211) (lf 909831590682116158) (lf 3326211) (lf 3326211))) (node (node (lf 981871590655615122) (lf 8412580074508629049372) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 102816351084699) (lf 8486511192379956658252) (lf 102816351084699) (lf 102816351084699)) (node (lf 14967070879) (lf 138001863278660) (lf 14967070879) (lf 14967070879)) (lf 3227975))) (node (node (node (lf 1105927) (lf 15301640203) (lf 1105927) (lf 1105927)) (node (lf 10773348927598900822020) (lf 8855473077860397006892) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14497120392) (lf 1103489669972656136) (lf 14497120392) (lf 14497120392)) (node (lf 7584210991) (lf 7010528436916257636364) (lf 7584210991) (lf 7584210991))) (node (node (lf 1140957193) (lf 1117018059967332363) (lf 1140957193) (lf 1140957193)) (node (lf 24741897609229) (lf 112162668904506) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396716473473078771728) (lf 1130507970141470742) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2039929) (lf 972878685588357156) (lf 2039929) (lf 2039929))) (node (node (lf 1252013892092182534) (lf 954846691000483864) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 16174686353) (lf 9150539925943575281722) (lf 16174686353) (lf 16174686353)) (node (lf 14564368537) (lf 1130514568553513002) (lf 14564368537) (lf 14564368537)) (node (lf 3244303) (lf 1071961172301365310) (lf 3244303) (lf 3244303))) (node (node (lf 10537312397) (lf 1008892085552283676) (lf 10537312397) (lf 10537312397)) (node (lf 105565935485086) (lf 8855419056655101018196) (lf 105565935485086) (lf 105565935485086)) (node (lf 7181475939) (lf 134703731245130) (lf 7181475939) (lf 7181475939)) (lf 3211615))) (node (node (node (lf 106507) (lf 981890277923356683) (lf 106507) (lf 106507)) (node (lf 125906229436549) (lf 8264979113515059462196) (lf 125906229436549) (lf 125906229436549)) (node (lf 981897982156300482) (lf 1103472078054785036) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 62129856913457) (lf 7231979437793722482700) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3422773267) (lf 8855139800492854706200) (lf 3422773267) (lf 3422773267)) (node (lf 1062946280693907620) (lf 131954281152576) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 48933972369477) (lf 1130511268944838682) (lf 48933972369477) (lf 48933972369477)) (node (lf 2056429) (lf 101166210482214) (lf 2056429) (lf 2056429))) (node (node (lf 12416393367) (lf 1080947480969691160) (lf 12416393367) (lf 12416393367)) (node (lf 3557179428) (lf 8043699256020504772672) (lf 3557179428) (lf 3557179428)) (node (lf 122610245066955) (lf 134701986218032) (lf 122610245066955) (lf 122610245066955)) (lf 3162395)) (node (node (lf 12819095707) (lf 8264952087519248678956) (lf 12819095707) (lf 12819095707)) (node (lf 5033730115) (lf 8412724223781565628506) (lf 5033730115) (lf 5033730115)) (node (lf 125909316706469) (lf 5460866824533992112136) (lf 125909316706469) (lf 125909316706469)) (lf 10201653272))))) (node (node (node (node (node (lf 155653) (lf 1080947482513244184) (lf 155653) (lf 155653)) (node (lf 10671595673) (lf 112161729380396) (lf 10671595673) (lf 10671595673)) (node (lf 14161584323) (lf 8486529214475047567450) (lf 14161584323) (lf 14161584323)) (node (lf 9003074083391570215076) (lf 828739306377019400) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 24740152582149) (lf 981896874993221643) (lf 24740152582149) (lf 24740152582149)) (node (lf 1324114368627269638) (lf 7822284277342989189172) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 119860593516738) (lf 1103478675124649996) (lf 119860593516738) (lf 119860593516738)) (node (lf 62129789599792) (lf 909804095912099852) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 14161191059) (lf 7822194189957278826520) (lf 14161191059) (lf 14161191059)) (node (lf 3288719403) (lf 125358016593996) (lf 3288719403) (lf 3288719403)) (node (lf 48384216547348) (lf 1130525562596212762) (lf 48384216547348) (lf 48384216547348)) (node (lf 2007277) (lf 7231979452087373643814) (lf 2007277) (lf 2007277))) (node (node (lf 14563877013) (lf 8264916049926136627228) (lf 14563877013) (lf 14563877013)) (node (lf 99517816152213) (lf 8412670166292385923136) (lf 99517816152213) (lf 99517816152213)) (node (lf 9224371956933029675162) (lf 134701986414640) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326235))) (node (node (node (lf 1335431) (lf 12080021511) (lf 1335431) (lf 1335431)) (node (lf 1008911880251736208) (lf 8855301941074556616748) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 11953940565911115702276) (lf 9150621011627589025888) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 135255434215590) (lf 6124985642184786214924) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 774704907479523460) (lf 116555346771979) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 828759099600830600) (lf 8412670159695316156468) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1062962225558880396) (lf 1130496974890811412) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023669) (lf 828755799856988180) (lf 2023669) (lf 2023669))) (node (node (lf 46732801187861) (lf 102264782405656) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040452267) (lf 131956025983066) (lf 16040452267) (lf 16040452267)) (node (lf 1108007568621060246) (lf 1130525563267301412) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 17248952513) (lf 93465468338218) (lf 17248952513) (lf 17248952513))) (node (node (lf 85232590957989897410068490) (lf 123155772080156) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1116998273120764056) (lf 8265096220299510841420) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 6510338127) (lf 1130511271360757822) (lf 6510338127) (lf 6510338127)) (lf 3211569))) (node (node (node (lf 4630814725) (lf 12482723851) (lf 4630814725) (lf 4630814725)) (node (lf 15235080355) (lf 981879283881033772) (lf 15235080355) (lf 15235080355)) (node (lf 125908377182341) (lf 1130485978969063432) (lf 125908377182341) (lf 125908377182341)) (node (lf 16175177933) (lf 693631313126834188) (lf 16175177933) (lf 16175177933))) (node (node (lf 1302673) (lf 123154362876000) (lf 1302673) (lf 1302673)) (node (lf 102816082665643) (lf 8486529193584326639668) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040714443) (lf 134700107366420) (lf 16040714443) (lf 16040714443)) (node (lf 2040053) (lf 828753601236353050) (lf 2040053) (lf 2040053))) (node (node (lf 117110136348821) (lf 864774698452910104) (lf 117110136348821) (lf 117110136348821)) (node (lf 132503030849709) (lf 136355548954736) (lf 132503030849709) (lf 132503030849709)) (node (lf 16711885013) (lf 1130525563401519142) (lf 16711885013) (lf 16711885013)) (node (lf 3260681) (lf 111063023091786) (lf 3260681) (lf 3260681))) (node (node (lf 15944730714125) (lf 918820093004709916) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227823600260169882) (lf 1026932872340865100) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510329944) (lf 16442327110) (lf 6510329944) (lf 6510329944)) (lf 3195211))) (node (node (node (lf 1122439) (lf 16107044871) (lf 1122439) (lf 1122439)) (node (lf 125905692565667) (lf 102266661453876) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829040083011) (lf 134699301863432) (lf 58829040083011) (lf 58829040083011)) (node (lf 110620845065368920025317422) (lf 8191120057635816423436) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5436219409) (lf 136347495776263) (lf 5436219409) (lf 5436219409)) (node (lf 26391299260428) (lf 126456320278586) (lf 26391299260428) (lf 26391299260428)) (node (lf 6107586579) (lf 1130525562327777302) (lf 6107586579) (lf 6107586579)) (node (lf 8121024600) (lf 855774096133701668) (lf 8121024600) (lf 8121024600))) (node (node (lf 711652314142883974) (lf 8855419023669752184856) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3557187619) (lf 9150566947541339553850) (lf 3557187619) (lf 3557187619)) (node (lf 1794139) (lf 138000118644778) (lf 1794139) (lf 1794139)) (node (lf 3195157) (lf 1071967769371164742) (lf 3195157) (lf 3195157))) (node (node (lf 2080595991) (lf 9150611967044938924060) (lf 2080595991) (lf 2080595991)) (node (lf 4362584112) (lf 9150593983432754987092) (lf 4362584112) (lf 4362584112)) (node (lf 15369789603) (lf 16442523728) (lf 15369789603) (lf 15369789603)) (lf 3211625)))) (node (node (node (node (lf 155659) (lf 954848891969896476) (lf 155659) (lf 155659)) (node (lf 10537345169) (lf 125355869110316) (lf 10537345169) (lf 10537345169)) (node (lf 1017928978064244931) (lf 1035947768177016922) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 61029942616103) (lf 6272586614173472079880) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 80999653353768227677749252) (lf 112157300195339) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15503581351) (lf 8855301945472603127860) (lf 15503581351) (lf 15503581351)) (node (lf 44535388872717) (lf 137998105100300) (lf 44535388872717) (lf 44535388872717)) (node (lf 1153054011731837104) (lf 76972793921548) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 12013756563) (lf 8486276976612030644248) (lf 12013756563) (lf 12013756563)) (node (lf 3154468903) (lf 136353133035596) (lf 3154468903) (lf 3154468903)) (node (lf 119311307415701) (lf 1103475378200330276) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986864223) (lf 8781559997477323096102) (lf 7986864223) (lf 7986864223))) (node (node (lf 14563877001) (lf 98966515908636) (lf 14563877001) (lf 14563877001)) (node (lf 9002839869819446395028) (lf 8412697187890150195264) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101305051) (lf 134702926594110) (lf 15101305051) (lf 15101305051)) (lf 3162407))) (node (node (node (lf 1597603) (lf 918833285130780679) (lf 1597603) (lf 1597603)) (node (lf 2617548835) (lf 918828889097732140) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289283) (lf 8855473108646722584676) (lf 117111747289283) (lf 117111747289283)) (node (lf 66527500755045) (lf 7010429357724455305228) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 918828892453707908) (lf 1117009263874179083) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 101166882275464) (lf 9150539922645040398388) (lf 101166882275464) (lf 101166882275464)) (node (lf 1695823) (lf 138001058529300) (lf 1695823) (lf 1695823)) (node (lf 2007219) (lf 909828289731313684) (lf 2007219) (lf 2007219))) (node (node (lf 86321931657363) (lf 119856968712216) (lf 86321931657363) (lf 86321931657363)) (node (lf 1450033) (lf 15033253984) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 1130496976098770982) (lf 1777753) (lf 1777753)) (node (lf 3187075) (lf 101166881767472) (lf 3187075) (lf 3187075))) (node (node (lf 120407060603027) (lf 131951865233436) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638576050203) (lf 8855392030659290234956) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913153249393756454942) (lf 1103500668712976446) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3350935))) (node (node (node (lf 13221568645) (lf 13690830859) (lf 13221568645) (lf 13221568645)) (node (lf 1351717) (lf 1008900881645305900) (lf 1351717) (lf 1351717)) (node (lf 1468229558381068294) (lf 1130494775062216712) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 15906480301) (lf 6272631652368769122316) (lf 15906480301) (lf 15906480301))) (node (node (lf 1433735) (lf 1117015860944044043) (lf 1433735) (lf 1433735)) (node (lf 95669055742114) (lf 1035926877456089140) (lf 95669055742114) (lf 95669055742114)) (node (lf 62128917192781) (lf 1130493676490096662) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023543) (lf 7010510435711887654948) (lf 2023543) (lf 2023543))) (node (node (lf 7822230220957885309074) (lf 8265060162915189489688) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953460909) (lf 8486421110491804434490) (lf 12953460909) (lf 12953460909)) (node (lf 15101272217) (lf 1130534359494672422) (lf 15101272217) (lf 15101272217)) (node (lf 3195149) (lf 130854232637520) (lf 3195149) (lf 3195149))) (node (node (lf 1946320908) (lf 954848890023739420) (lf 1946320908) (lf 1946320908)) (node (lf 4362592287) (lf 9150621000632472748108) (lf 4362592287) (lf 4362592287)) (node (lf 15101321433) (lf 16442523718) (lf 15101321433) (lf 15101321433)) (lf 3244369))) (node (node (node (lf 9739988966106397196292) (lf 864793387331960843) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15369347237) (lf 119858847760436) (lf 15369347237) (lf 15369347237)) (node (lf 99739700883462732043010058) (lf 134699302060040) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131957436235950) (lf 7969786150348663422988) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1187977) (lf 85772107743256) (lf 1187977) (lf 1187977)) (node (lf 95119232770189) (lf 112163071557696) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916691) (lf 1130493676758532122) (lf 14295916691) (lf 14295916691)) (node (lf 1153058410315284664) (lf 999889283538616356) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 48929945346057) (lf 8855446045267516456984) (lf 48929945346057) (lf 48929945346057)) (node (lf 12550840499) (lf 8855464078357723643962) (lf 12550840499) (lf 12550840499)) (node (lf 51683154083866) (lf 1103486374122078256) (lf 51683154083866) (lf 51683154083866)) (node (lf 3326229) (lf 1071975465952673872) (lf 3326229) (lf 3326229))) (node (node (lf 6375596055) (lf 1080949679992946716) (lf 6375596055) (lf 6375596055)) (node (lf 12953575601) (lf 9150611997831264501844) (lf 12953575601) (lf 12953575601)) (node (lf 1876069) (lf 134704670769240) (lf 1876069) (lf 1876069)) (lf 3285391)))) (node (node (node (node (lf 548883) (lf 85769020735499) (lf 548883) (lf 548883)) (node (lf 15100780689) (lf 136350985551916) (lf 15100780689) (lf 15100780689)) (node (lf 55531042021443) (lf 1117012562409242714) (lf 55531042021443) (lf 55531042021443)) (node (lf 61029808136231) (lf 6494019600652427411464) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112709673787525) (lf 981901276059746388) (lf 112709673787525) (lf 112709673787525)) (node (lf 11208532105) (lf 8265060178308352278580) (lf 11208532105) (lf 11208532105)) (node (lf 43985633050636) (lf 1130525561656688652) (lf 43985633050636) (lf 43985633050636)) (node (lf 140753663525040) (lf 6493992585651732906004) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 46730922074131) (lf 98966247473176) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449468967) (lf 126458065109076) (lf 7449468967) (lf 7449468967)) (node (lf 9003002017000365523092) (lf 134702523777060) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7919747166) (lf 101166478917674) (lf 7919747166) (lf 7919747166))) (node (node (lf 1269787) (lf 8486313007608072929308) (lf 1269787) (lf 1269787)) (node (lf 106115288703129) (lf 9150593972437638709312) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101305045) (lf 138002266783818) (lf 15101305045) (lf 15101305045)) (lf 3309863))) (node (node (node (lf 1409359877) (lf 1026919677798285323) (lf 1409359877) (lf 1409359877)) (node (lf 6644129827) (lf 8412670155297269645356) (lf 6644129827) (lf 6644129827)) (node (lf 15369609413) (lf 1080990361923174502) (lf 15369609413) (lf 15369609413)) (node (lf 1621361844068098150) (lf 666609716033650700) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 647185) (lf 119855827992666) (lf 647185) (lf 647185)) (node (lf 58827026571307) (lf 981883681927544884) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449747535) (lf 134700107087892) (lf 7449747535) (lf 7449747535)) (node (lf 2023603) (lf 101165002719252) (lf 2023603) (lf 2023603))) (node (node (lf 117110136283283) (lf 10201415704) (lf 117110136283283) (lf 117110136283283)) (node (lf 62125695672337) (lf 15301689444) (lf 62125695672337) (lf 62125695672337)) (node (lf 66526963769369) (lf 138001058676774) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260675) (lf 96764003221552) (lf 3260675) (lf 3260675))) (node (node (lf 120409073901723) (lf 837755299711893532) (lf 120409073901723) (lf 120409073901723)) (node (lf 32438948806682) (lf 8486484170782192386124) (lf 32438948806682) (lf 32438948806682)) (node (lf 15101321423) (lf 1103512763341062206) (lf 15101321423) (lf 15101321423)) (lf 3342661))) (node (node (node (lf 11074183301) (lf 15033491552) (lf 11074183301) (lf 11074183301)) (node (lf 55528894275589) (lf 1026915280154820652) (lf 55528894275589) (lf 55528894275589)) (node (lf 1769668) (lf 134702523547656) (lf 1769668) (lf 1769668)) (node (lf 7584211051) (lf 828753600296828940) (lf 7584211051) (lf 7584211051))) (node (node (lf 1695919) (lf 1080989263955099748) (lf 1695919) (lf 1695919)) (node (lf 1417261) (lf 1116991671688314932) (lf 1417261) (lf 1417261)) (node (lf 12396644407632502292496) (lf 1130500273559961622) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16712130791) (lf 7969786163542802956324) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237015) (lf 8043735262827291246616) (lf 1237015) (lf 1237015)) (node (lf 132503030833297) (lf 8412670162993851039802) (lf 132503030833297) (lf 132503030833297)) (node (lf 15101272277) (lf 1130507971483648042) (lf 15101272277) (lf 15101272277)) (node (lf 3326221) (lf 8781532989073698357310) (lf 3326221) (lf 3326221))) (node (node (lf 86322065875085) (lf 981870487788011548) (lf 86322065875085) (lf 86322065875085)) (node (lf 105565935583406) (lf 8265123246295321624660) (lf 105565935583406) (lf 105565935583406)) (node (lf 1153045214564942040) (lf 134703731048522) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3227993))) (node (node (node (lf 1122437) (lf 1080966172666970123) (lf 1122437) (lf 1122437)) (node (lf 99517413499013) (lf 12080463924) (lf 99517413499013) (lf 99517413499013)) (node (lf 120410416455883) (lf 1130484879725854732) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407076245678) (lf 101164465651724) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1543675923) (lf 8412417942723020161048) (lf 1543675923) (lf 1543675923)) (node (lf 130304007577741) (lf 125357211287616) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569923) (lf 1130500273828397082) (lf 14698569923) (lf 14698569923)) (node (lf 2056411) (lf 882806693175001126) (lf 2056411) (lf 2056411))) (node (node (lf 84122774184073) (lf 9150611964845915668504) (lf 84122774184073) (lf 84122774184073)) (node (lf 12550824083) (lf 1080966172667363386) (lf 12550824083) (lf 12550824083)) (node (lf 122610379350171) (lf 138000521019440) (lf 122610379350171) (lf 122610379350171)) (lf 3277079)) (node (node (lf 1564831) (lf 7527082324569524437036) (lf 1564831) (lf 1564831)) (node (lf 1153027620231119024) (lf 1080980466318524500) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 57181383442468) (lf 1130534363252768862) (lf 57181383442468) (lf 57181383442468)) (lf 3219847)))) (node (node (node (node (lf 1204357) (lf 94565113888779) (lf 1204357) (lf 1204357)) (node (lf 15101075601) (lf 7822284272944942678060) (lf 15101075601) (lf 15101075601)) (node (lf 55531042021381) (lf 8855464099248444571744) (lf 55531042021381) (lf 55531042021381)) (node (lf 135805726941351) (lf 972878683709308936) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 95118293049477) (lf 1026937272333533268) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416589989) (lf 8855355988668131672116) (lf 12416589989) (lf 12416589989)) (node (lf 121509793800333) (lf 1130485979774369812) (lf 121509793800333) (lf 121509793800333)) (node (lf 811091) (lf 738671708118220820) (lf 811091) (lf 811091))) (node (node (lf 46731190542357) (lf 8412526029114077249560) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819243183) (lf 123159932829786) (lf 12819243183) (lf 12819243183)) (node (lf 14967005335) (lf 137999715713060) (lf 14967005335) (lf 14967005335)) (node (lf 17249018097) (lf 7231979454286396899370) (lf 17249018097) (lf 17249018097))) (node (node (lf 50031738707987) (lf 102265050841116) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953526425) (lf 8855473088855513284672) (lf 12953526425) (lf 12953526425)) (node (lf 14832803997) (lf 138003608961118) (lf 14832803997) (lf 14832803997)) (lf 3244331))) (node (node (node (lf 2483134469) (lf 1080962874132037643) (lf 2483134469) (lf 2483134469)) (node (lf 12013838499) (lf 9150539918246993887276) (lf 12013838499) (lf 12013838499)) (node (lf 15369543813) (lf 1103458883646619656) (lf 15369543813) (lf 15369543813)) (node (lf 60480320978986) (lf 8781316788803793485836) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 647199) (lf 1117012562409111563) (lf 647199) (lf 647199)) (node (lf 90067113590792198824411146) (lf 8486511179185817124916) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989319) (lf 137998642053140) (lf 6375989319) (lf 6375989319)) (node (lf 1859795) (lf 747680008495218710) (lf 1859795) (lf 1859795))) (node (node (lf 117108257235077) (lf 9150422813661565763608) (lf 117108257235077) (lf 117108257235077)) (node (lf 91882494649641645491191824) (lf 131956831289446) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1549304248956297240) (lf 1130514568285077542) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 3350935) (lf 972881985465417790) (lf 3350935) (lf 3350935))) (node (node (lf 981886983952629915) (lf 864776897476165660) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1126004372998078634) (lf 1008918473831350348) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1008928926708908190) (lf 1130525565414785092) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3260743))) (node (node (node (lf 73735) (lf 15435874311) (lf 73735) (lf 73735)) (node (lf 11611185315) (lf 9150620983040286703660) (lf 11611185315) (lf 11611185315)) (node (lf 1769608) (lf 134699301781512) (lf 1769608) (lf 1769608)) (node (lf 7449960551) (lf 7231889365801174908940) (lf 7449960551) (lf 7449960551))) (node (node (lf 3288473613) (lf 126452897759334) (lf 3288473613) (lf 3288473613)) (node (lf 26941055082509) (lf 116560715481146) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396716473473078755344) (lf 137998776188950) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 66528440295513) (lf 101166076461092) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1252017190627065862) (lf 8855392002071987912728) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 132504104607889) (lf 8412697184591615311930) (lf 132504104607889) (lf 132504104607889)) (node (lf 136903762026649) (lf 134701583564842) (lf 136903762026649) (lf 136903762026649)) (node (lf 3260687) (lf 8781560010671462629438) (lf 3260687) (lf 3260687))) (node (node (lf 14832345237) (lf 9150593952646429409308) (lf 14832345237) (lf 14832345237)) (node (lf 105015844126878) (lf 8412724220483030745172) (lf 105015844126878) (lf 105015844126878)) (node (lf 6778806307) (lf 138002266128458) (lf 6778806307) (lf 6778806307)) (lf 3244383))) (node (node (node (lf 221195) (lf 1008911876090232843) (lf 221195) (lf 221195)) (node (lf 8412526040113556504708) (lf 8412553066105004310580) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 981897982156300482) (lf 1130493675819008012) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 62129856716849) (lf 855760899712466956) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5570256915) (lf 9150287705672744402968) (lf 5570256915) (lf 5570256915)) (node (lf 1062946280693907596) (lf 136352327729216) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 48933972369429) (lf 137999044624410) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056413) (lf 972878685722574886) (lf 2056413) (lf 2056413))) (node (node (lf 119307280507017) (lf 1116976278525526040) (lf 119307280507017) (lf 119307280507017)) (node (lf 3557179412) (lf 8412634137495366893632) (lf 3557179412) (lf 3557179412)) (node (lf 122610245066907) (lf 138000521101360) (lf 122610245066907) (lf 122610245066907)) (lf 3195163)) (node (node (lf 14966579355) (lf 8412526040109193527340) (lf 14966579355) (lf 14966579355)) (node (lf 5570601027) (lf 8486511200076538052698) (lf 5570601027) (lf 5570601027)) (node (lf 130307497435301) (lf 6051162634893771505672) (lf 130307497435301) (lf 130307497435301)) (lf 954846692946640920))))) (node (node (node (node (node (lf 286725) (lf 1116976279532273688) (lf 286725) (lf 286725)) (node (lf 12953313437) (lf 116559775957036) (lf 12953313437) (lf 12953313437)) (node (lf 15235326147) (lf 1026940568922259546) (lf 15235326147) (lf 15235326147)) (node (lf 1099008066820014244) (lf 7453115184498247565320) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 42334217707533) (lf 1008918475777507404) (lf 42334217707533) (lf 42334217707533)) (node (lf 10847144907794593103878) (lf 8043645206227906461748) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1679437) (lf 1130500272888872972) (lf 1679437) (lf 1679437)) (node (lf 132507192107185) (lf 8191264172823892541452) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10403111059) (lf 8043555118842196099096) (lf 10403111059) (lf 10403111059)) (node (lf 3288719399) (lf 126457528238156) (lf 3288719399) (lf 3288719399)) (node (lf 46734747664404) (lf 134700510019610) (lf 46734747664404) (lf 46734747664404)) (node (lf 2007261) (lf 855775195645329446) (lf 2007261) (lf 2007261))) (node (node (lf 101715094446217) (lf 8412490002516081475612) (lf 101715094446217) (lf 101715094446217)) (node (lf 101716973625493) (lf 8486457142587358347328) (lf 101716973625493) (lf 101716973625493)) (node (lf 9224371956933029609626) (lf 138000521297968) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3178789))) (node (node (node (lf 1597575) (lf 12080701492) (lf 1597575) (lf 1597575)) (node (lf 1008911880251703440) (lf 9150449846254446313516) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 13758931139) (lf 1080987063388291168) (lf 13758931139) (lf 13758931139)) (node (lf 135255904018598) (lf 6272559594774731063308) (lf 135255904018598) (lf 135255904018598))) (node (node (lf 918820095555379332) (lf 1080980466318344199) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 101166882275492) (lf 8486457135990288580660) (lf 101166882275492) (lf 101166882275492)) (node (lf 1062970472097464460) (lf 1103478675661520916) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2056437) (lf 828759098391920660) (lf 2056437) (lf 2056437))) (node (node (lf 46732801122309) (lf 105563317338136) (lf 46732801122309) (lf 46732801122309)) (node (lf 12819226791) (lf 136354072559706) (lf 12819226791) (lf 12819226791)) (node (lf 135254427451542) (lf 134701181108260) (lf 135254427451542) (lf 135254427451542)) (node (lf 17248821441) (lf 1071950177185366058) (lf 17248821441) (lf 17248821441))) (node (node (lf 102815008792731) (lf 125354795368476) (lf 102815008792731) (lf 102815008792731)) (node (lf 1531963) (lf 8412670172889455689804) (lf 1531963) (lf 1531963)) (node (lf 6510338079) (lf 138001460543550) (lf 6510338079) (lf 6510338079)) (lf 3244337))) (node (node (node (lf 9463472261) (lf 12885426187) (lf 9463472261) (lf 9463472261)) (node (lf 12013887651) (lf 9150566939844758159404) (lf 12013887651) (lf 12013887651)) (node (lf 8412670172895966150788) (lf 1130488177992351752) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175177901) (lf 7453178237092054122508) (lf 16175177901) (lf 16175177901))) (node (node (lf 1433745) (lf 123152416636939) (lf 1433745) (lf 1433745)) (node (lf 102815948431523) (lf 1026919678201331764) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040845519) (lf 137998642249748) (lf 16040845519) (lf 16040845519)) (node (lf 2007269) (lf 765696603746287642) (lf 2007269) (lf 2007269))) (node (node (lf 117110136283269) (lf 8855301930079440338968) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953460911) (lf 864793390150582330) (lf 12953460911) (lf 12953460911)) (node (lf 14564368537) (lf 134701315325990) (lf 14564368537) (lf 14564368537)) (node (lf 3293449) (lf 972888582535184458) (lf 3293449) (lf 3293449))) (node (node (lf 1946370068) (lf 9150503880653881835548) (lf 1946370068) (lf 1946370068)) (node (lf 1564735) (lf 8855464088253328293964) (lf 1564735) (lf 1564735)) (node (lf 6510329936) (lf 16844980294) (lf 6510329936) (lf 6510329936)) (lf 3342667))) (node (node (node (lf 1237127) (lf 16107233392) (lf 1237127) (lf 1237127)) (node (lf 125906229436579) (lf 105565196386356) (lf 125906229436579) (lf 125906229436579)) (node (lf 58829979623499) (lf 137997836746760) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507192058063) (lf 765688909446594572) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 9731940489) (lf 136348502524010) (lf 9731940489) (lf 9731940489)) (node (lf 97318390292645) (lf 12483117114) (lf 97318390292645) (lf 97318390292645)) (node (lf 1745107) (lf 134700241584150) (lf 1745107) (lf 1745107)) (node (lf 141303956299961) (lf 882795691616272420) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1253401) (lf 8412724187497681911832) (lf 1253401) (lf 1253401)) (node (lf 3557187603) (lf 8412724206189379584058) (lf 3557187603) (lf 3557187603)) (node (lf 52232909840411) (lf 1130534359763107882) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227925) (lf 130849266532422) (lf 3227925) (lf 3227925))) (node (node (lf 4228112411) (lf 1035913683316555804) (lf 4228112411) (lf 4228112411)) (node (lf 532528) (lf 8486529211176512684116) (lf 532528) (lf 532528)) (node (lf 15504007363) (lf 16845176912) (lf 15504007363) (lf 15504007363)) (lf 3228009)))) (node (node (node (node (lf 286731) (lf 1008892087498440732) (lf 286731) (lf 286731)) (node (lf 12953297049) (lf 126455380754476) (lf 12953297049) (lf 12953297049)) (node (lf 1613893) (lf 8855473103149164445786) (lf 1613893) (lf 1613893)) (node (lf 65427989127239) (lf 6272631650169745866760) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 81000833945388945089052676) (lf 1080976068271767563) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1035923583015338118) (lf 9150449850652492824628) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 43985633099844) (lf 1130514566540247052) (lf 43985633099844) (lf 43985633099844)) (node (lf 132507124990128) (lf 1071933684510949388) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 14161240211) (lf 774702705905336344) (lf 14161240211) (lf 14161240211)) (node (lf 4228243499) (lf 119860995244116) (lf 4228243499) (lf 4228243499)) (node (lf 9003002018649834406084) (lf 1130496975964553252) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986864191) (lf 7969786166841337839658) (lf 7986864191) (lf 7986864191))) (node (node (lf 14564139161) (lf 7527082315773431414812) (lf 14564139161) (lf 14564139161)) (node (lf 1098977826827436180) (lf 8486484164185122619456) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14832853205) (lf 138001461477438) (lf 14832853205) (lf 14832853205)) (lf 3211559))) (node (node (node (lf 873787397950718084) (lf 954862086109429812) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 2885984291) (lf 9150503889449974857772) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311491) (lf 9150621013826612281444) (lf 125907840311491) (lf 125907840311491)) (node (lf 66528037642343) (lf 7231790286609372577804) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 139275) (lf 1008926172358901850) (lf 139275) (lf 139275)) (node (lf 101166882259080) (lf 8265123228703135580212) (lf 101166882259080) (lf 101166882259080)) (node (lf 5436465227) (lf 1103486372243030036) (lf 5436465227) (lf 5436465227)) (node (lf 2056439) (lf 101165002522644) (lf 2056439) (lf 2056439))) (node (node (lf 117108257235091) (lf 123155503644696) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737416622125) (lf 131956428636256) (lf 35737416622125) (lf 35737416622125)) (node (lf 66526963769429) (lf 1103478676869480486) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195139) (lf 1071957878195994672) (lf 3195139) (lf 3195139))) (node (node (lf 120409073885339) (lf 136349911810076) (lf 120409073885339) (lf 120409073885339)) (node (lf 34088820293674) (lf 9150539935839179931724) (lf 34088820293674) (lf 34088820293674)) (node (lf 15101321435) (lf 1130525565012131902) (lf 15101321435) (lf 15101321435)) (lf 3178821))) (node (node (node (lf 10000375941) (lf 14227767303) (lf 10000375941) (lf 10000375941)) (node (lf 29140078338083) (lf 8855446056262632734764) (lf 29140078338083) (lf 29140078338083)) (node (lf 1468229558850871302) (lf 1130496974085505032) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 1080994217999302828) (lf 7969732107153134878732) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1695879) (lf 1035953267681312868) (lf 1695879) (lf 1695879)) (node (lf 102266259734699) (lf 8855473082258443518004) (lf 102266259734699) (lf 102266259734699)) (node (lf 53331750395921) (lf 1130494776001740822) (lf 53331750395921) (lf 53331750395921)) (node (lf 991351) (lf 7231889378995314442276) (lf 991351) (lf 991351))) (node (node (lf 7822230218758660702340) (lf 8412634115505134338072) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11879686289) (lf 918836585679126586) (lf 11879686289) (lf 11879686289)) (node (lf 2040025) (lf 1103478677137915946) (lf 2040025) (lf 2040025)) (node (lf 3244301) (lf 1071975470918910040) (lf 3244301) (lf 3244301))) (node (node (lf 10537361557) (lf 8855392004271011168284) (lf 10537361557) (lf 10537361557)) (node (lf 4228341791) (lf 1080976068272013388) (lf 4228341791) (lf 4228341791)) (node (lf 17248821471) (lf 16845176902) (lf 17248821471) (lf 17248821471)) (lf 3293521))) (node (node (node (lf 9739988966106397196292) (lf 981886979388424203) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12148056197) (lf 123157382692916) (lf 12148056197) (lf 12148056197)) (node (lf 99740291179273090748661770) (lf 137997836943368) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1080995317645164718) (lf 792710507210866700) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 11879456905) (lf 7526974227183351070744) (lf 11879456905) (lf 11879456905)) (node (lf 130303739125925) (lf 116561118134336) (lf 130303739125925) (lf 130303739125925)) (node (lf 1794259) (lf 1130494776270176282) (lf 1794259) (lf 1794259)) (node (lf 9445854497302812229816) (lf 828755801064947750) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 48929945329673) (lf 8486529178191163850776) (lf 48929945329673) (lf 48929945329673)) (node (lf 12148170915) (lf 9150611983537613340730) (lf 12148170915) (lf 12148170915)) (node (lf 51683154018330) (lf 1130507971886301232) (lf 51683154018330) (lf 51683154018330)) (node (lf 3162391) (lf 130849266532432) (lf 3162391) (lf 3162391))) (node (node (lf 6375858207) (lf 1116978477548781596) (lf 6375858207) (lf 6375858207)) (node (lf 17248559295) (lf 1035944469642133588) (lf 17248559295) (lf 17248559295)) (node (lf 57731139264549) (lf 1103512765085892696) (lf 57731139264549) (lf 57731139264549)) (lf 3309935)))) (node (node (node (node (lf 548899) (lf 1116978477548142603) (lf 548899) (lf 548899)) (node (lf 15101075613) (lf 7527109346167288709164) (lf 15101075613) (lf 15101075613)) (node (lf 55531042086981) (lf 9150666044325327929434) (lf 55531042086981) (lf 55531042086981)) (node (lf 4353927054535982596166) (lf 855785093397463048) (lf 4353927054535982596166) (lf 4353927054535982596166))) (node (node (lf 95118293082253) (lf 981901273039798283) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416589991) (lf 8412634130898297126964) (lf 12416589991) (lf 12416589991)) (node (lf 112713566560397) (lf 134699570495500) (lf 112713566560397) (lf 112713566560397)) (node (lf 974947) (lf 828752501322055700) (lf 974947) (lf 974947))) (node (node (lf 29139004465171) (lf 7527082313574408159256) (lf 29139004465171) (lf 29139004465171)) (node (lf 7449600047) (lf 14227947604) (lf 7449600047) (lf 7449600047)) (node (lf 9003002018649834291348) (lf 138001058660388) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7919747134) (lf 972878685991010346) (lf 7919747134) (lf 7919747134))) (node (node (lf 50029725442067) (lf 810733701947621404) (lf 50029725442067) (lf 50029725442067)) (node (lf 12416622745) (lf 1026926275271098432) (lf 12416622745) (lf 12416622745)) (node (lf 15101305037) (lf 16443179088) (lf 15101305037) (lf 15101305037)) (lf 3326247))) (node (node (node (lf 2483101701) (lf 98965107064884) (lf 2483101701) (lf 2483101701)) (node (lf 3615787041520735256611) (lf 8486457131592242069548) (lf 3615787041520735256611) (lf 3615787041520735256611)) (node (lf 13758931077) (lf 1117019159479009382) (lf 13758931077) (lf 13758931077)) (node (lf 61030076604459) (lf 7969660049559096819724) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 385035) (lf 119853881704459) (lf 385035) (lf 385035)) (node (lf 58826892337187) (lf 8855419039062914973748) (lf 58826892337187) (lf 58826892337187)) (node (lf 5302214727) (lf 137998641971220) (lf 5302214727) (lf 5302214727)) (node (lf 2056419) (lf 1071957876316946452) (lf 2056419) (lf 2056419))) (node (node (lf 86321931657349) (lf 131951596797976) (lf 86321931657349) (lf 86321931657349)) (node (lf 62126769446929) (lf 131956697071716) (lf 62126769446929) (lf 62126769446929)) (node (lf 1549304248956297300) (lf 1130507971215212582) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 3293443) (lf 972874283515314224) (lf 3293443) (lf 3293443))) (node (node (lf 120409073868947) (lf 8855274910680699322396) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911276715) (lf 9150566957436944203852) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101321375) (lf 1130534361105285182) (lf 15101321375) (lf 15101321375)) (lf 3162439))) (node (node (node (lf 13221666949) (lf 15301640199) (lf 13221666949) (lf 13221666949)) (node (lf 10773132750418740527108) (lf 9150611975841031946284) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14497120392) (lf 138001058430984) (lf 14497120392) (lf 14497120392)) (node (lf 7584211047) (lf 7453232280287582666764) (lf 7584211047) (lf 7584211047))) (node (node (lf 927837191354318982) (lf 1080989262411497483) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 26941055131685) (lf 9150666023434607001652) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396716465226540220432) (lf 134702523662358) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2040055) (lf 792723701350400036) (lf 2040055) (lf 2040055))) (node (node (lf 10256524826167014998022) (lf 8412670144302153367576) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12953460881) (lf 954865382698156090) (lf 12953460881) (lf 12953460881)) (node (lf 123709622493337) (lf 1130511270018580522) (lf 123709622493337) (lf 123709622493337)) (node (lf 3162383) (lf 909831583300108350) (lf 3162383) (lf 3162383))) (node (node (lf 121506572230805) (lf 8412724189696705167388) (lf 121506572230805) (lf 121506572230805)) (node (lf 105565935583390) (lf 8412697198885266473044) (lf 105565935583390) (lf 105565935583390)) (node (lf 1859683) (lf 138002265931850) (lf 1859683) (lf 1859683)) (lf 3277145))) (node (node (node (lf 1187977) (lf 1116994970222804999) (lf 1187977) (lf 1187977)) (node (lf 125906229502117) (lf 131953475846196) (lf 125906229502117) (lf 125906229502117)) (node (lf 120410282221763) (lf 1130485979237498892) (lf 120410282221763) (lf 120410282221763)) (node (lf 1974385) (lf 101164465848332) (lf 1974385) (lf 1974385))) (node (node (lf 1812111379) (lf 8486204919017992585240) (lf 1812111379) (lf 1812111379)) (node (lf 130303739076749) (lf 126456722931776) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698569875) (lf 138001058578458) (lf 14698569875) (lf 14698569875)) (node (lf 2056379) (lf 101166210400294) (lf 2056379) (lf 2056379))) (node (node (lf 101715094462613) (lf 8855473066865280729112) (lf 101715094462613) (lf 101715094462613)) (node (lf 1482805) (lf 1116994970223198266) (lf 1482805) (lf 1482805)) (node (lf 121510733439179) (lf 1103492971191943216) (lf 121510733439179) (lf 121510733439179)) (lf 3293463)) (node (node (lf 1826975) (lf 7822230229749414133804) (lf 1826975) (lf 1826975)) (node (lf 1597507) (lf 1117009263874359380) (lf 1597507) (lf 1597507)) (node (lf 55531914428452) (lf 134706147213416) (lf 55531914428452) (lf 55531914428452)) (lf 702645113813434392)))) (node (node (node (node (lf 1335429) (lf 1080958476085461003) (lf 1335429) (lf 1335429)) (node (lf 864778000343957648) (lf 8043645201829859950636) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 11953868503918561476612) (lf 9150612004428334268512) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 135255904018658) (lf 5534689831825006821388) (lf 135255904018658) (lf 135255904018658))) (node (node (lf 112710479093893) (lf 1026937269984591883) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879620745) (lf 9150503893848021368884) (lf 11879620745) (lf 11879620745)) (node (lf 130305886822541) (lf 1103472078591655956) (lf 130305886822541) (lf 130305886822541)) (node (lf 811059) (lf 8191093040436098662420) (lf 811059) (lf 811059))) (node (node (lf 29138736029701) (lf 8486313005409049673752) (lf 29138736029701) (lf 29138736029701)) (node (lf 16040468655) (lf 125358956118106) (lf 16040468655) (lf 16040468655)) (node (lf 16577716375) (lf 1130514568150859812) (lf 16577716375) (lf 16577716375)) (node (lf 17249018081) (lf 855777392386883626) (lf 17249018081) (lf 17249018081))) (node (node (lf 85231410240267290920763402) (lf 105563585773596) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711688377) (lf 1080969471202246720) (lf 16711688377) (lf 16711688377)) (node (lf 14832738461) (lf 16443179112) (lf 14832738461) (lf 14832738461)) (lf 3260715))) (node (node (node (lf 4630618117) (lf 1116991672695062580) (lf 4630618117) (lf 4630618117)) (node (lf 15235063971) (lf 8265123224305089069100) (lf 15235063971) (lf 15235063971)) (node (lf 125908377247941) (lf 1130480481410842632) (lf 125908377247941) (lf 125908377247941)) (node (lf 60480320782378) (lf 6125012663782550487052) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 647215) (lf 1026943869403299936) (lf 647215) (lf 647215)) (node (lf 90068884478223274941366282) (lf 1008905279691817012) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731143) (lf 1103500665894404116) (lf 7449731143) (lf 7449731143)) (node (lf 1859763) (lf 855785094336987158) (lf 1859763) (lf 1859763))) (node (node (lf 117110136316053) (lf 8043645190834743672856) (lf 117110136316053) (lf 117110136316053)) (node (lf 11216124835161333678096) (lf 136354877866086) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12691900407449987481624) (lf 134701315129382) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3178761) (lf 104465953521726) (lf 3178761) (lf 3178761))) (node (node (lf 981886983818403986) (lf 9150449837458353291292) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1126004372998078618) (lf 8855446073854818779212) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1843297) (lf 134703328591940) (lf 1843297) (lf 1843297)) (lf 3293511))) (node (node (node (lf 188423) (lf 15436144742) (lf 188423) (lf 188423)) (node (lf 12148056227) (lf 1080958476085968940) (lf 12148056227) (lf 12148056227)) (node (lf 14497120392) (lf 137997836664840) (lf 14497120392) (lf 14497120392)) (node (lf 7449960527) (lf 765688907164893196) (lf 7449960527) (lf 7449960527))) (node (node (lf 5435957261) (lf 1080990363466727526) (lf 5435957261) (lf 5435957261)) (node (lf 26391299309604) (lf 119859250413626) (lf 26391299309604) (lf 26391299309604)) (node (lf 1728595) (lf 1130514567211335702) (lf 1728595) (lf 1728595)) (node (lf 66528373178456) (lf 1071957877390688292) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 10268893331) (lf 9150539907251877609496) (lf 10268893331) (lf 10268893331)) (node (lf 8855301943827497320592) (lf 8486484160886587736122) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16711950553) (lf 138000118448170) (lf 16711950553) (lf 16711950553)) (node (lf 3293455) (lf 1071961172301643838) (lf 3293455) (lf 3293455))) (node (node (lf 14832345229) (lf 8486529180390187106332) (lf 14832345229) (lf 14832345229)) (node (lf 1581121) (lf 8486511196778003169364) (lf 1581121) (lf 1581121)) (node (lf 7181492323) (lf 1130534361910591562) (lf 7181492323) (lf 7181492323)) (lf 3318163))) (node (node (node (lf 352267) (lf 105560230330379) (lf 352267) (lf 352267)) (node (lf 1324083581831888902) (lf 837768493851426868) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 113263389532354) (lf 1130494775330652172) (lf 113263389532354) (lf 113263389532354)) (node (lf 62129454063665) (lf 7453340366678639755276) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10134659219) (lf 6641602569237720039448) (lf 10134659219) (lf 10134659219)) (node (lf 1062944631225090188) (lf 116561923440716) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 46734814781461) (lf 1103492969715548186) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105589) (lf 999900283486847014) (lf 2105589) (lf 2105589))) (node (node (lf 119309428007063) (lf 9150666008041444212760) (lf 119309428007063) (lf 119309428007063)) (node (lf 29140413874196) (lf 918839884214009920) (lf 29140413874196) (lf 29140413874196)) (node (lf 122610245001371) (lf 1103500667773452336) (lf 122610245001371) (lf 122610245001371)) (lf 3244315)) (node (node (lf 12819095703) (lf 810742498040643628) (lf 12819095703) (lf 12819095703)) (node (lf 5033746499) (lf 1008926170412744794) (lf 5033746499) (lf 5033746499)) (node (lf 1099008066820260036) (lf 6124949611188743929864) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 1008889888475185176))))))
set_option maxRecDepth 524288 in
private def p38966 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b2873c6f503ca07b46778d452123424482450e39a7a352630a8dc294b7296c8718d48a1cb1fd43a6501da03a0cea6a4d077204e34ec3058d48a1c7296c81390dd8c2a18346e750698462018437b86f51826437439687a320d20cfa870ccef0c1a342286fc0e51a81184e3098718a1bb1d5c3cc80c103360b0a86dc0510149436603f80610462428c15f878f21af1fd43cd507f80c2428a19ac30b0dea19f486683350572303403f90af1a82371c68190a3097e41fc3c8509b8dee426c61a4fcd9a7a318c85180e11f99435632a908aa1a71d5c3f9874aa1a3014c05450cf808e0292866c6f70caa2dc2865c6f70dea303c5b9819913d1432637e90b1808e01240f04a5b94b642e481290baa14300cc39c807105021cfc00b872d0f6e112a52dc1ff2056428483b90272162423a52cca590caa296a858d0b1218f039406e8c92a18b12ec25f8dc2a0ff1ccc0cd90c28e7b1f04060873d0ec11ce63c687950e5a1ce439f87bf20fd430e3ad80c0a18341e418586f70dea41ec6788d591abe313c25f867d181e2dcc0cd90b781821d5c3ad872d0e661cfc3dd907fa0fe01c2850d07703fe40ac813908f214242c485b50bf8182112c3ad90bd8fe21eea85dc3231aa542e60ff9034a16f1bdc81282a71aa60c8c17682cea16b428c22590b38f2a1f7c3df50b1a15e1abc35b86290df61be434890a6a15f01840318d3aa14f01fc18586f70dea429c25a867d186a303c5b982b906761e8c39687570f1a0304851819b19dd429e6a08dc7214612fc85350a1a0ee409c850908ea14f1e5439c87bf089d428607280b106161bdc85390a11abe350419190ad850242ae11582d2a15340946ce50a781620c2c85090a3214b409469a50a384620a02850c0b501621e5439c87bf089e40946c9509f8c2a426284ec1db043d426e15c8b72a1330ffc22850978c2a112a84ac02905a5424e19182d2a123085c2de508f8dee0f541f58d6aa11b19f433d8de6a117296c32e8a5ea0fb01fc16c80dd20f94226036800502ad0cf607284b50679421e04683390e9a1fd43d250858fe21dca5cecb9f0cba2e72841c7730fe21d6a840cfc302ad0cf6060867d0ebe0cf43d4c7390f5141fe004844aa0fb0c2c80f805f00c6337283dc07d00fe33c283cc0e501c2319a83bc32720eb1bdc839c1f507b941c60ed9014a0df1fcc3b7504380be410a836c06d0182406680c873e8f031fb43c0506b8dee090416950478dee411a834c3df07a9419e19383dca07340e43c6506583a24122831c7f30f1941863fa877ca0bf1bec37b82fd06020c8c82d505d8602416e11d82d29f3b121c37a84971ba637046f5806309620fe482b8df5098616f42df8f9ca0b31fcc3db50578962018c0f4905581821d6c39987bb0891414e3be90518fea1d62827c1f5209b1bdc825c31d07da0f62824c6f70dea06f2823c3e907a9411637b81f507d60f62821c0f9208303043ad87330ee6056281fc1fb200940f607f8164a077055c036876f20731fcc39f50378fea1d9281ac6f707b940ce3bb823104fe40c639c8794a05f176c31d502d8f2a030439c875ea0571bdc37a9020a0531bdc19182cea04f368c812c6f707d60f52811c23104fd408608381c0a03f0ce480ec0c120371e8c80cc7f30ead405e07283390f461cb43ab80c10962374a80ac04f0149404e25e8dd2a0231bdc06580cd07b9403e37b80c5201b031c1ee500b8d9e1c5a804c6d30e2d401e1388fd0a00b1bdc37a81c087af1b3c37043d587ae03441ea50038d9210cc2cd850ea0031b142ac86ea9fff01dc22c4ffd8d4215b27fdc09909553fe636787189fef0cb41f04ff58d8a1c743764ff38d8a1c743754ff1847e00ba7f6c6c509ce15147f64fef89c215b21cdc13907353fb60a2851087371b141b6839b07153fae36484e70a8e167409d85109fd301e422e4fe78d8a1baa1aec6f7077e0f041b982cc86970d741a580d69fcb00a401585ea9fc7092419282cc8c330c8c16543fd8ad617cc2fa869907fa011430c822d1fbd3f8619082cc9fbf13842728fdd883e00643d787f30e553f6e36385ff0e12143a11ec23d04760f0a7ecc3bf078608ec7ebc32305993f4e38185951fa53f5638185971fa7088c11081f507e93ec6258867f1f613f46365839307113f3e0b98bcb81fe05225e3cbc7179618ac3188bcc97972f4c3168bca978f2f245e3862f17853f3619d878d1f971fcc3d143c38dee0f0a7e4c0c5019216f27e3c0c901a60882000c009000a0004258844902b23f163de8fc38fda1dd27e0c36d07113efe0fb85bc9f7b033c017423f847a08fc3614fbb898612127dcc6d70dd53ede07681f302f2087a7dac68b0d2a0c7c7d9c4c701ad3ec6004800108923e6426b46f38e421bca7d7c4af09b13eb62d185c69f5703b40f9817904413ea60b98fa781fe052a7d2c597095508a606180cb0449088e11480c504453e8e2af86f29f431b143794f9f81e20d7a7cec4491f3713547ccc7b71f2f1fcc3e44529863e19ca291c5290d66148a7cacc630ace31aa7c9c6cb04e2181a2e5c1f7043e088439385cb0e153e4613d8267005d3e3e29a86e29f1b167c3854f8b88ce15aa7c4c24105953e1e233863e9f0b1ae43558f838c9a3e062cb870a9eff119c2b84f7d821e06ea7bdc4eb09da00ba7bcc6e30d360dea7bbc24106420a3a7bac33305bd) (ReplayFast.packedGroup 6 0x1bd437b81f1038206f483280290202070c6458cb100f6037401d808d0e9a1d2c3fa87f30f4a1e6483582d306060c9419d8db70cfa36aa835cc8b00f635bc6aa8305057e08c41178d371a320a4c6c74fcb9ade1bd437b83df03e207040de9065005204040e18c8b196201ec06e803b011a1d343fa87a506720c0c18282d31aa92d1e37a86b70d5e1be437d86f7173628445a383f5073e07c40e081bd20ca00a410b82fd06020b4c149826d01aa0c9431085bd0d1a1bd45918b43165a2cd459d90eb0b4618b47b94b9b87be1bdc5cd433da0561bdc67c833d07be2e6e5cd8ae6867b01b48158cf91422288c67a83090df21bec5a383f5067a33c483d90ab05f633bc1508231188e0afc07087991f960ce219eca23205633e48358cf500da0c841928cef1a16018419e90b490c70d8c1da433d86120f3c431833d1a052d1e37b8b46a16b342c67a86f90df61bdc6818691211f19f45ba506b944601b4835908f19dd41ae83590ab8df6284417d829319ed423e85583df144633d48158cf9061201b4847878d0fe61e8c19c80e51a0542ae37b8ae720562e6c67c508f80c21bdc811827f215633c25a3cb9b168d40ae511908f216a33d2511c06d1446423c0368a230dee0f541f48cf6944740ac51190ff17370f2457c4a23a1f20cb46d983e10d6e1a9c14e86fb0c02441c14b86af14462e5c1a88b9f0c5618945cd5107869a0e7c1ac8a5f14aa18c453050f9a1f243fe1a68a10a1f32be481583c91b1d01b6036902b8dee2b9a3b2cda9097636da0dfc6f7037d0dae11d82d0856707ec1ee41bf85a20b3c01480d1200901b603681bf076a0da41b182b307920dac87c8af886d71a9c37a86bb0dee29d41c581f102020702159c2d50dea1bdc67882d1059e00b412080d506060c64192848519de33d46858d0100c209fc04084bb0f2a1f7c3af8d0301ca0f3c06041bf856606fc1e4836b19ee1d94149829d188e33bc6848cf500ba0384811878d0fe61e8c19f867f1a050ea601c807086d733b467b86a70d6e1bec3008af9166a094c87c41bf87520f240df824d06d62be41bd90f886d7093435386f50d761abc37c86f715f207c437681c1037a2d0c080820f042e0e2c49a8b2d14ea14d47bc41bf8d7606fc7e88af8837f1a9c35b86fb14ea0dec1298601166901b61d883b306d60d8c159806d037e423c6238cf70ecb0a8c1508cf505ae33b20dfc2d519f231640df8c8b01ce074486741bf85b60b6468c829f1add01b637a86f721fe33e40948cdb03e207048328101191632c406d816900d904a60fc902a80db441402e82d500da1cfc3a087f30fea1e343b290231a6e04a464582db05b234641488d6e82531bd437b9103196204a40e181bd037e031400e80a4a2071bd437b9102a20b1bd437b8033006a322c6589103820207540df50ff8dee43f484790ff03ea0f62880c4bd0966371a87fccf721f30e4c53a508fa1fa1bdc0fd90f9211e0f6287ec32b21f70c7419a508f83f61bdc847834707b943e60fd86f7065a0cd487bc32b07b941c60749070a1eb1d943fa8740a1e70d8c1d850f199e218dc6804f959f2a311a877c6f90df6131c85250ed8d6e1abc874c6250ce9439e26385bca1b30ffc00c50b5865a1be437d8335065640d406990a58d2a19c284ec0e7219d40560629014a103019c0ff81648cc74204030875d0f2603043318286a1371fcc3cc4d299a5243b4641507d87be0cfa822c7f10f2140a66688ca5189e3f360b481569aaf038406e8c3e9a530b7416c8d0e94b71fc43a14a5980c243a2399c6371a791cb602f907c866b0cd483b9027211e296c69d84bf199e017c86f830b0dee0f540fa907507be035419190e71a5a01fc06087571a821cb433e87a3067d0cd652d9027211e0c2c37a8061066a41d406a832314b2121401583f7207e1ccc66e8cd1097e185485a4733a0f601841858d531b2633dc11884bf0c2a079414087910e661d6c6cc8cd981ca030252cc33519b2365219ac061066a336452d9027211e0c2c83b86fb0df21adc3578d2905421a343108a591bba19ec30690450646356c84d8fcc94b30a8412686f721ba355c52c8269211a2dcc567902586c60dea6abd0dd214a41e41858d570cf6433415c8d649aaf409403089772136197c6278d5919a205a465290a103ea41141f58c83018e4272694c33519b2423c83b90270df61be435b86af0d1a18846ab8d1f1a52429433d860d05f6343c84d8a589aaf1adc35386fb0c020aa481490a505f6355c33d86531aca0b5c52c4d57a1160b5c16e8d591906359430a80e7008e30b405485f1092e355a852c6f70dea4362814c6fb21c640a452c906905f540a616a82d72052356a19ac6f707aa0cd452d90a4a1b30c8c169802d090a42ee06983dca14b0fac85d86f70d721abc848c3dd040614aa19accd907d6365483b83eb20ea0354813908f0dea1214015903f1a6a1abc35b86290df61be4348830b1b26185461a833521b1409637b839d07a933668128cd8a0fb03043ad87330ee60572834c32320e9336652d8cd920ea03540fa86f707aa41a40f281ed0dea33dc8488d9ca0d3296c83a83230dee0f541ef81f5204e12ec8478d5320fa32248328cf7204e41d41918d530c6e429425d8081211e0c2c37d86f90d223664072867d20d143b616b8c7ca1d72d0432b8b3aa14b41dc85250e9806a)) (q (ReplayFast.packedGroup 6 0x452652d879ca27f01f402e80e3096244fc181832b1b5e079c8a4513f8962038c33886750cee182426b8f99229d42e607084b7216d06768088dd900fa01746f180e3095e0674181832906560c946a28daf1ac2079c85c419da022378c8b986f7033a44fc6b0919b03ce464a8cdd0111bb245cc37b919b2325467e257805d2131466e33a8609095e038c03e805d061e03043ac875b0fea1fc43be879b0f7645746e5914f80ba112a89fc67122e61be437d86f7059e0b4c01280d706aa1a520ced0111bb2378c0ce913e85830fa46ce419da022372c1ff80c9095e038c0ce807d00ba079c8a78d61061e03043ab87590eb61fcc3fa87f10f921e6c3dd844b0c1219b433b84d7090e119c244848b058236f464a916585aa43428a7c05d0dee436c1698d4504760c4c8a38d24a1b3038406d8c86a0af038425e8611216d4046808832b060603542b386f520ae369c6d48dab090a0fdc8c75057a0220ca418f830301aa159c0f4807d00ba1bd482b90d90902121424383f70806453c304866b0cee466c6be8dc71b76038425e9164a33707a403e805d01c612cc8c6c0c122ab1d5c3f991538f92135a8a7c1e900fa453c6be8dc701c212f485b514f83d201f402e80e30966463c8a78d3aa1b301746eb8d3d01c612cc85cc23101821d6c3f8879104fd40468b986fd0dea1bec85c9155217219c486c856722e61bdc6d483d922a640441a550b9a1b2159c35786b9098a42e429550d9a2e61bf437a86fb21b213148aac481090a009c8cd50d9a0ae0c3c8cf856703d2067403e805d22fa375c07c80e3096603043ab87590eb61fcc3fa87f10e7e1f243be879b0f76067c8d08dd701c603248aa918d0579415e2b381e900fa1bd482b90d9098a009c242519f80ce06748b986fd0dea1bec86c830f233e131424084852337035c201919b0955467e2b381e900fa01746eb80e3096603043ad87f10f76467c8d0c6750c12370c2599160a33f01f42b38dd701c607a402e84b301821d6c3f887bb0eb21fd43cd877d0eae1fcc3e4873f0192370c8aa82bd231a067c8cec0150891455602e9154a31b070c37e86fb05aa463405280ab00a612828c6cdd70966323c04585a309a943662b381e900fa415c8cb918d1ab1415e6eb84b3231506760cd819d20ae467419590d91b5d46768b986f721b2464e1ee8daea2bf0f746d45057a2be01f437a9193098a12141fb919d06060cac6d590571b4d467637d91930dea131424086fd090a100c255802722e6035c8cdc0eb168d464e8af856722e61bdc87b8da8a2bf159c37a86f7075a464c0128027019a033c169915ea1b301f437b83ad1ac2436c192919705a635146ec822b04760c4c69280371bc6017407184af01821d643fa872f21b2372a8ccc0eb0d2942e66d4832b2171464e2b383ad232635646e191978dee0c94169802d0dea131424251958c1240b28c9c3ad0336463625e856700fa45cc37e86f50df6462c2628481090a00b41fb840309564634074918f01ae0c946af518b80ba1bdc6ad8dd721b60c94071918aa3230c94169518f80fa415e0719056a31b1bdc181830901ae0b4c0758d50a3170b4c69e823b0626347c8a3c0c1006e451a8c4d0db1abd461e1d681a4a30b12d46e351839ac21c4c6b351818ec203028bfc3ad046718dc119517d99ca159c66f517b895e37aa8bcc7f10e6145d68449174a2ef01748a451759aaa0c446db517383e607dc8995171890e12028b7c053014945b60b4806ea2d7100c242516980ba45928b3c06d21e2342a238c63708e142261879088a2cb03043ab87f30e7e01741d45163897e12c46f5516180ba113a8afc4851ab508d652d87cc84670b0c3878569046a08cc351515d861e0eb400a8017034a11ac16150b780ba42da8adc73d089d45668628dd3096e377a8abc757018145560038070a2a71be437d8694a2a344bc1848d54a29f08c4816501ba0360cfa8a6d14d062a0c5c69b514d9a9a0c4c6db514b9a5600dc03851498182451e3ab87f30e7e01c28a2c615214540b68168280a28718346d951418f2a1f7c3bb815ca27f41d46d7513d84620eb416a82bca2771bd4578513994b61e9a039c05d00e544de3048674a26b359c8898d2aa2671abc35c852aa2630174836512f861e0c146b7501980ba4062881c033006a31fc8818ca2a25b017401c806ea1130c5c6b3503b87ee1122809c05d20261f7c3ca827f0026001c81d501380ba1d1c3bb908889831304809512b8dea1bdc1e48adea0a3006406090510e5d1e863ef87a0a0b71bdc689905b1aa144a618f8674a24b449468551138476444a893c1e700fa13743e887ad0ec21e14060819f096a44961d68d668f671fc43d9512384760bf2890c0ff2101447e3d687c0a23b1bdc17482cea1a7434c0605053875a0304829819ea237030426d8f970ead446618f868aa22f35441d68d6ea22b10ac7c851138dee0b9c16851118d6e1abc312510f80ba036c046806f221b296c3a7510b875a0af2884c31d07b1441e03f82bca1ff0f241f050f986320b4a86dc6f712b542d63e890ab8f5a1d52835c7a10fbe1d4a815c0eb05e6436a4adc24106420b4a47cc8f9023604844e648f992b6049447c5019a03201ba511c4e10a6614123afc75f01810cf667c812919b506f61b1837c80db01b4511902b037a0cf25a3c6f90df642920decb471ade) (q (ReplayFast.packedGroup 6 0x374a862cd590962357a808c6f50986121420183f7005a0f1c02e86f7218a436c8cb82d3229a0c6406087570eb61fcc3f8873f0f760ea48dd90111a75431637a9173098616f42df848507ee12042438d5923761edc3f987c909aa357a68ed1a5218a469418b81e700fa0174060875b0fe21eec68e90db1ab646f46ac4d1da34a0c5c0f391bf032e34740f3807d1a760c5c02e80c120231d6c3f887910eae1fcc3d1831700ba1bdc6ba9011062e0cec33e8dc6a38303a406b4d1d862e01f40f3805d01821d6c3f887910f7631f469e90e30502005c2284c7d80fa0174231c0c10eb61fc43dd918e832f01f402e80c10dee0c6488984d9059e0b4c16a822b032e370c3ac87f50e5e1d5c3f9874b00fa017468e8c8d006e118a0cbc07d00ba03043ac87f50e5e1d5c3f9874b18fa00dc8b08d3d18fe0ffc0cb516180ba458263ec7590fea1cbc3ab87f30e9601f402e8d1f18fa0ffc0198197832e02328dfc31700fa079c02e80c10eb61fc43dd8d5b1a5a356402e909ea34b06748d28ddf22f6359c86d83c7229a079c03e805d01821d6c3f887bb1ba646f61ff91bb80ba11228dcc75b0fe21e446b390db1a9a0f1c8a6805d226a46ae116827ea34b079c03e91730dea131c2de85bf2356436c19486711ab246dc33b91a50f6e1fcc3e484db1abd46ae87491b1235646de8d98dc3236b12bc6e351b3896e12c46eb51b186120c4c69851ab898e079c03e805d01821d6c3f887bb0f2246946ac90ad064a44da8d3c6f90df60c9485250ad80ba1bdc69d8d59064a42b28d2c05d2316463e1ff8448a1d3131c854c6b70d5e41a618f90e8898303c406b42c181f21cb20cec19d09820b04834911d215236ba8b0c6152059447688e807d03ce0eb48b0517f8df21bec37b867d0d2219745ba51619bea372c25f831100ba03043ab87f30eb61fc43dd87590fea1e6c3e48de322c2453c3058df2a2c30c4437a83f7002e120c16184870caa135a834c19d098237d46e584bf00fa358486d8d45062a18548bf90691b5e079c8b0517f8982358407091a50632360a8b0d0b71b950b0626082c1223b038c6f150fb8c52425e30a8b7089b30c6488e42c18982376426c8daf033a130419a91730dee0c7416083d889b306742608df5097601f402e81e7062e03043ac87f50f36136486d917f1ac113660ce84c11bea12ec03e81e700ba0c5c06087590fea1e6c6a284d91ac218dc1d68231058513662608d45033a37d425d807d03ce017418b80c109b2360c84b867b1be5425e18b80c10eb61fc43c886f7203a404616a82d1045609fa26cc7590fea1cbc3ab87f30e96130403e805d0dee0c6488e82cf05a6325416a822b0066118e8d1808d08c6065e0cb80188983067480884d9212e43ec26080e31f3b41dc6d544c189b20674808909721f636dc18884c103d201f402e80c10eae1d6c3f987f10f921eec83b8da71f3a36aa8a5c05d0dea458432984d7090e11241fb8482a1f707a403e90fb063646ac389918ea1f746c487d51458c16379a87dc30f0e26130402e80c10eae1fcc39f80691ba642dc304828f0472452a84bd011033a45148d3909701c2038c6d5831d1af9425e0ce9011228a469c37a80d5090a0fdc18184c103d201f402e80c10eb61fc43dd90fb033a36dc02e8da7212e34da8d3c6f501aa12141fb8303098207a403e805d234e03048d8c0e3235f1c4c6f551a78e261d6c3f887bb098201742248dd2a28b469c8a291ad81c2038c6d5904f1af9451626c819d234e46b48d784c100fa07a46db831100ba03043ad87f10f22451419a8d36a35f0cd46d351ad833a130403e81e909b2469c6db831100ba03043ad87f10f761d5c3f987c9202246b48b986f71f3a364e6d383d907d2364a865d1730dee34dc86583d8a35b45cc37b83dd1b55469e0ce901109b207a403e8713234d46a620180eb0955469e8c780e31bd5463e18784c100ba03043ab875b0fe61fc43e487bb1ba613046f58f9d80ba1bd42d1844909aa0fdc243848289b345cc37b8f9d09b2436c8338d5489b306747ce8db7098207a403e918f09b20c0c19183191b4e34dc6b786152343038485b44d9a31e06747ce8db7202245cc37b91a509b24534185831507b234c4865c3e91a69136637a86f705a600b42418487059e0b5435786b70c5213040f4807d00ba1be437d80c10eae1fcc3a587c92346468488e80a30d22168c8d390cb09b2350430a8dc6a34f195432b90cd0332279a6dbd0271b6d463e7ce8d5520ea06746b38d2d062a356480886f501aa12141fb918e9f3b3e7406a8303234e0c648d491ab81c2038c6be51a9833a1bd48088485080613040f4807d00ba03043ab87f30e7e1c4c1d4c05d075237028d3d0110dea3e7406a848507ee0c0c6ac918fa31e357a7cec19d234a3e7486d8d5921b6130403e81e900ba4224060875b0fe21eec6b391610c1635928d2c0e101b6038c6af8d7d223a324a7cec19d078e453480884c103d201f402e80c10eae1fcc3a587131f39468e0198090a34331fc646919b8c2a42da7cec07d22e61bd437b8d67059e0b4c16a802d0476120c69584871f3a00dc0488c98a3270fc46ca513f8c163772808c19d0ace44fc80890fd1b5144fe2b3819d1bbe45cc37b871322bd40462b38dbd8e26377a0cec6f5202206742628481090a372c24383f7080636f401c913f1bc5) (ReplayFast.packedGroup 6 0xfa48268334832f02d40cb90a9033a369c37c86fb1f3b0cac85243e9833a02d46d3419d816a06747ce83e8a2c703043ab875b0fe61fc439f87bb00de0024224447b8df21bec8e143e9833a0fa405a847b066a36aa823c3f707fe429c6eb447b833a065c23d4c7d81821d5c3ad87f30fe21cfc3dd9163089111ee05a90ed065636aa0cec3e90dea06748b981970b7a16fc05a807d00ba12c423d90db18fa36dc83b8d551ade0c4433e84db0f9a1f443f887ad0f761d8422780c1033645fa63ec329219911ee25883e90dea06748b981970b7a16fc05a807d00ba457c6db8b4d18fa066c06090c108f531f635786b70c5231f4823515f89620174866830306560c946aa8d370462451422483f707fe429c6d451458f6e1efc3f987df0f921e5426d82810cee182433543e9832e45cc1f480f11f5d433625886710cea19dc6c9c6091b250fa605a83e92197413c6d54613897e017430983f707fe429c871844ea14f1bd42424613897e46ea1f4c0b5032e42a46db83e90c2a413c69b43e980ba065c0ce86f522e616f42df80b5215236dc1f4847b097e1abc35b862900fa184c823c4bf219a364e2278f9909b511ee25f86f50eae1d6c3f987f10f921eec26a8449089e121c1fb847b21c50fa605a8197215236dc25f86af0d6e18a437a819d22e616f42df807d00ba0ffc22487b70f761fcc3f887c90eb6136c1f4861383360304181831521950fa633b865716e5065e05a819d098e065c6d3833522e6035437b80b51b26065e05a819d098e065c6d5833522e6035437b80b5032e36ac1ec83e91b31065e05a819d098e36dc26184ad0b4201f402e86f90df61bdc0cb8311208e1a4485390771b5235bc31b867d16ea066c060875b0fe21eec309919ea14f067426386f90df6411c34880b51b6e065c18884c3095a01f40ca805d0d6e1abc37b8629214e18dc86080c1033643ee5b9865716e9429e02e8d7921c6429a860c75b0fe21eec8de5047816a067426190c11b52411c6ca50c1a18202d40ce84c71b6e065c37c86fb0dee18dc87d8b710cae1a2c5ba50fb8d6e1abc30f50c1833a130c06a80b522e61bdc8af84ad00fa02d40ce84c71b6e065c188805d0336118a0cbc0b5032e436c83b8d54832f067426386f90df6065c34880b51b6e130c25680d5032a1adc35786f70c520ff416782d5169e066c5b98c7d8c2a45fc6984b738dee43345b94b4f969a01f402e8c7d1af219f480e4b4d86160c5469843fd80ba01ac6a88d2d0c2a43020cbc0b5032e436c87d4197816a06742638db7098603548b986b70d5e18a40cb8b4d07fa2d3c26c90fba09e35525a7c0b5209e322a1fec6fd0df6020c24584a707f92d3637b8d5b21c636a416790cd07b20d4c5b943fd8dee2d3c32e8b4c832f02d425680d500fa45cc37b819b033243ec1fe819709b235541ec83e91aa5065e05a819d098e36dc26184ad1906065c63f50fb816a06742638db7098612b46ad8d3d032f0c540cb43fd80660ffc245808f0e9e1fc43dd91ba816b0ff407180b51b8d377631b8ae6816b06741fe80db01c6324c0708d7d1a3a0eb406c917300d61bd405a85bd1f5e377424084970b9a115a7d7c0690636035a05ac19d098602d26eed0a90f33375c6f586370f31347664984d91abd112e6b384d9193102d61fe80e301b6038405a819d00ba40446eb8d7d19260ffc26c8d5f04661fd43dc9145089508ce3cd82328f331adc35786f721f635021fec19d22e61bd468e830f075a377426185bd1f5e46cc1fe90ef1b8e1d0e37c86fb096a470c6e943fd8dea06742618485080636e48b985bd0b7e0fdc240848708c2168403e8d3b230a19446e3823100720174038873f0e821d0c3f987f50fe21e343cc87b10f9a0a04161842109ba177c31583fca3673ebc37a819d22e6377426185bd1a3a1be437d84bf096237ac6dd832921de42926ddc6f50986121420183f70056009c03e917300ba35046dd8231007201c439f87f30e56006407b80f9197a33840b281771b3143be37a84850806009c24086fb0636035c0758fa49f5f377437a819d098612148b985bd0902121c1fb8d1d061e01f40f3805d01821d5c3f987c90eb61fc43dd91bb0b7e13546e34ddd9bba46cc6e18ddd236646d26eecd1d061e079c03e805d01821d643fa879b1bba3ebc1198dc29f5f377468e830f00fa079c02e80c10eae1fcc3e4819d227e374c8778faf1b8543be37a91730b7a16fc19490ef0636371c338867709b53ebe37a819d22e644fc2de85bf1a3a0c3c03e81e700ba03043ac87f50f361d5c3f987c9075a34ec11882c308ce374c8ca866b0cee3ebc6e3519580ba4652160c1e700fa0b0289fc4c71ba5377668e830f00fa079c02e80c10eb21fd43cd8ddd046601f40f3805d01821d6c3f887bb0eae1fcc39f91c5227e453a8e2c05d22c700240384233875a0c3c03e8232a0d301440564ddd833a1be437d90691bba458c6ef84c723870ca48524ddd9a3a0c3c03e81e700ba03043ad87f10f22458c69e90a30c223772834cd1d061e01f40f3805d01821d5c3f987c9033a45cc37a90690636458c6ef84c70ce216f433b8dd7234b16fc26d5069833a1adc35791631bbe131c83451639a3a0c3c03e81e700ba03043ad87f10f761d643fa879b0efa45748dd5011898e37aa68ec1e7033a01f468e9011218a465c8b19185a30a)))) (q (q (ReplayFast.packedGroup 6 0x1bec30980d50dee065482383fd059e0b4c11d830105aa00b403e805d01821d5c3ad87f30fe21cfc3e487bb20b60ea45a791bd1bbd0ea637a8483090e125c26b867d07510ff635786b70c521be437d869107fa359a82dcd3120b6362c1169160a08f03548b986f7098e411c877c3dd237d411e81a9046a19701c485fc73f0fe61edc2245035a2e6035481a5047898a0354309807d00ba1bdc85f904705a608ec31c8d371ade346418391468c73184c03e805d236218e285fc4c501920354309807d00ba44bc0608757032e1fcc30487c90cda19dc26b83e9090e36a46b7848b0912407464591651b49411e26287118c2601f402e8d511aaa0c2431cc3e90181184e8b986130c721c446e38711095a12dc25e86f51bc6375c87785bc8e2312b437a84b1095e44f42de90ef1b8518e6388863903ce432a31cc6390e22371a31cc613063645cc37b83dd0e22184c18d90db00fa017431c904722ea03046d5915d00fa184c86d831b0e2218e48d7904780ba19d46af86091b56411c18790be8c731c4430990db00fa017431c918722ea03046d587590fea1f1438891870c26436c05a807d2372447426190111b82375a8c3c4c71bc518e6388861321b602d402e86391b561c448d7463980fa1bd437b84c51bae36ac31c8d5e81f70eb407d51698c6e370a8aec75b0fe21eec3ac87f50f8a1df430990db016a01f48b9805d0dea44742de90ef089245a400a9186a23b02d403e8df51ac244746e08dd88e23184c18d871100d245cc26047118c260c6c8b986f707ba1c426e0c3ff08e11f060f38da68e231f046d3861321b61c443e080b50dea1be437d86f71ba635641d68b610caa1a2c5b147c18c261f040f38dc08f83184c86d871122ea02d403e805d01821f043ac87f50f8a47146d78db7098636a41ff915ca38b184c86d871122ea01f402e80c10eb21fd43be87570fe61cfc3e080b523720eb48e1c1a5000a01c28dcd0db1ac2130c8b4c75b0fe21eec86d91bd1ab51f0638886130f82370614b8d8e8f8301f402e80c10eb21fd43be87570fe61cfc2d084c9016a1bd43e083ad22d2068c0d287131b82070c079800501ee100c0378ccb0906059c02b843302951f0638991b88e23184c86d80b500fa017437a86f7098e13148df87c11b4e35646e58dc30c730eb418780fb96c2030431c87110eb21fd43be80fb034946fe0f381e91b5d1f0603e805d237e03043e091c3061e363a8e1c61321b61f046a951bf8f8213141f48d8e8f830a5c30941978eb61fc43dd87590fea1df48cf914f032e36a2309d1730dee412c3e08dab0f82184c25690a91bcf371c25f8dea8c27379c3e091bf03ce01f402e90a9229a03043ad87f10f76470c3098dc6a387017483a8dd2a37f02d437a86b70d5e1bdc06a84c7098640446e38d411bae18a430a8c0d16be18dc1e48655237e2e3c6078353059d379e3e08de72152470a6f3c7c11bce470e8d78de2a3370eb45b080fd834a18e438880fb81fa03ec3514de783ce1f0403e805d098a375c6a08dc707fe0c4c060875b0fe21eec2288db98c22379a3e0d19b1b7234dc3e080b522e61bd48e185bd215216fc6db8da70dea1adc35790ab0c2a18a43db8c0d0fe619543e484daa38702d403e84c70986369c6db8da90c2a0ffc8cf915d23771ee48dac7f50f8936e66dc919b895a12c425a90a91ba536e63e08db9215245348cd519d8632035a8cdc6f522e642a403e81e700ba03043ad87f10f7642ac3ac87f50f8a1d5c3f987c90e7e16f42df8dd309aa121c8cd84811b85466e05a807d238a122c2388c8d09b23562855c05d20e936e60f387c100fa017426384c3229a03043ad87f10f7636e469d91bd1a7936e603e81e700ba03043ac87f50f8a1e6c3ab87f30e7e131c26180b52156370c6dc91c508d942ae03e81e700ba03043ad87f10f761d643fa877d016a42ac1d6919d034942ae03e81e700ba03048cd91b88f831f048558da6a27b12cc6e550aba1561f04854913ca36701f418991ad80ba03043ab87f30e7e01c4003902ca3171bdc167918586aa035a8bfc0f1044142ae3e090ab1b4d4576238846d1aaa122c26c8c8aa1571f0402e80b5215644f28adc053014d44f66e587131ba542ae0f384ad01aa01f437b84c51b8634ec18980c10eae1d643f987f50e961df43cd87c51b7211b4004915d1ab213641678c8d05aa02426dcc313019201f42438489091636e464684d900a6356489e80a88f8301f402e84b10f8242a48a6915b1b5e07a4855515b8f8242a48a684b100fa01740f390ab81821d6c3f887bb20e931fe69684d918fd41d6224844f07ee0ffc85390e31bbd1f06258807d00ba1f046d78d3703d241d46db914d0c2a456a83ac4b1016a01f402e84c51b520ffc83a919f0c2236ca83ac7b90f761fd43f887c50eb611b4060848b061a413664584d91aa91f06258807d00ba079c3e0914d099203043ad87f10f761d643fa877d0eae1fcc3e4873f03ce032425880b500fa45cc02e86f508920fdc0048015090601bc0d0848702ce070c26a85bf04411f0626281e701aa12c403e805d0dee0fa4060830f0626462c69683ff09b20b3c2248c7f05aa1f0424590ab23450fa602e87590eb61fd43f8877d0f7611240cbc1e7016a01f400a83ff034a0eb48c540b5816a46b40cb419d865641d20cbc19720ee0fa20cbd173032e) (q (ReplayFast.packedGroup 6 0x12b42628da91b4e0ffc63e419d833a3e7418f8d230ce13e760ce90a89a4745cc1ad8fae833b02d435786b9098e348c0ce8de799ca340a691c0b5098e068c2568c93063e01745a7807f061e03043ab87f30e7e348a0cec0b5098e131435786b9033a3404672c1290a55067667290db016a131c0d184ad019e324c18f917300ba1bd437b819d0252070401480f302020a3c304919f01f61ef418787ed19a232943ba8fcc833b339486d80b5098e068c25680c919260c7c678830f033a03ec24384890916182467d8c790cda014c1a880a899cb02d426381a3098a12b4649831f22e61bd437b8de71a7a2d34680831300fe33926f3c0b5098e068c256831f22e61bd437b8de7038200a41698f9d061e409e1898d2c9f3b0ffc0408c9300ba41526f3c0b5098e068c2568c9319de0c4c07d8dc18c2234226ddc1c100461302649c0b522e6036c0718c9320ca340a6dccfcd1979348e05a917300ba1bd437b8cfd0252070466e8101196e347601a916c99cb04a40e08cdf01e61cb263ed0bf00dd2d7e82c873e8c2702d48b986f50dee33e43098d54969f02d48b986f50dee33f43098d58969b02d48b986f50dee34046ad8613a12a07020d1c1eb03de33940948d04833b020402e80fb018218243ab866d0fe619dc8a940fb80ba020439e919e816b03ec07080e31afa413c05a41979a6e36dc37a86b70d5e18a46d38615181902d607d80e301b6038405a8d7d1b5634741d68197052e36620cbcdc70dea1adc35786f71a8236e43128b5e81f7068c0ce80fb1b8e184c0cb84ad08f603ec25b84bd1bae36ec6f147c1a25644ea0cec19d0347065c07d8de6833b065c30990c5095a469a0cbc613032e0cd40ce819781f636ac0d1819701f6184c05a83ad0dee1bd45b086f90df61a445a68dea83471f0486d80fb1abd065e07d8c7d00fa01740cb86130f82436c8a880c10eb21fd43cd877d231236ac07d8613016a01f41d681a50346004c07b81c3057a0b5416c82d7197a324c691847b00aa032405247c18f8203ec6e347338e6635323e0c0fb0f82184c05a8b4e9b271c4c6a24b4f8d5e1adc31486f50df21bec6a086911bd618545a78c0e8f8303ec3e08dc698fb079c6d547c18f82184c89780fb00fa01746a08dab0462079c6dc902c8f83065c07d86f71a82357c6d58313064a0b3c0f382d51b81065e3098d7d01f7184c37c86fb01f612b425887430d2a12c425a8dd3095a444433540fb8c2603ec19a86130df21bec07d8691032e02d437a86f70f8231f486d8da71b2619f45b183ad1ab1364e07d8c7d21b645d403e805d032e369c0f380c10eb21fd43be87570fe61cfc0ca8d9298fb1f0430986f90df603ec3488197016a31f26e0c07d00ba02d4895901e9b27449481a4c7d8d6e1abc6e9862907d11f0630981971ae918e63898d8281f745cc37b90f7032e184c05a807d00ba1bd437b8c7d0c72436c23d9151098e13148df8dc31b96369c07d8d588c73065c3e081971b4e184c37c86fb0d2a01f402e819718fa0c2406087590fea1df43ab87f30e7e411c0cb8c7d1b2619c419286389b2702d403e805d01aa131c8df8d3b1b4e0c4c06087570eb61fcc3f887a30f22364c304866d0cee44ac19f4d939a76017485190ac98fb184c6ba43a98d2a19aa0cbc613016a1bd435b86af0df21bec0cb8691075241dc813862907d20ff46988615169f195460643a98c261be437d81970d220ea405a917300ba1bd463e90db169e37040f391bf1b6e16f433e83e90b7e364a6e0c19718fa436c8ba80b50c261be437d8691169e0ea403e805d0dea03043ab87590fe61fd43e487c51f3a36dc6aa867d1b82135c8b88da89f3b065c63e90db22ea01f402e80c10eb21fd43be87570fe61f2439f80b50c261be437d8691169e0ea48b98f9d208f0eb481a4f9d8dea359c33e84db0e2616fc2de8d6098fb184c37c86fb032e1a441d480b500fa017435b86af229a18a438880c103ce36dc1f48d6e8e231d6c3f887bb21550fa633e83fc832f0ea430986f90df63e7430983a908f645cc37a819703ce46fc2de85bf22bd065e309807d00ba065c8978c7c832f184c1f4819723620c1c69b4197875201f402e80c10c72465c1929137032d18e603e805d01821d6c3f887910eae1fcc39f8d2d00e2001c13f43e98c2635bc6a891970c710ea630980b50dea1be437d83a921b60fa483b8691169e1c440f391bf1b6e3554261867d1b5218dc6094711816a184c1d490db07d241dc37c86fb0d222d3c8ba807d00ba1bd406087570eb21d6c3f987f50fe21cfc3be87bb0e2240d41d68db70cfa304c32e844ea06b02d403e805d23852d3e37a86f7222e362c5b08b4d8caa2d8a388c6f90df61a4437a8d551aa2359c33e8c130e2619746b0919f0986356a1f4c0d522e61bdc26390ef01aa45cc37b83dd098a184c03e805d0e2244bc060875b0fe21eec02e83e9231e36a2388c4c50752436c38843a98c2602d435b86af0df21bec82386910c520ea40f38db707fa19f481a8d6e87fb1bd4609865d181d0ea63099047066a184c82383fd07520ac403e805d01821abc35b86290df21bec3488b4f169a351469b8d4d09860eb486090e316e52d3e158861307fa2d3469b87131a992d3603e805d01821d643fa877d0eae1fcc39f80b5032a46b40388615000a36dc89281a487fb45345a690268753) (ReplayFast.packedGroup 6 0x2d4036815b02ae436c6f381291f3a056c0ab90db1bce1bd437b91730382040407d8cbd025242240ce805d050a337c65c8d5b006a05a403f9019018212b43a18dd6850b056c0ab90db1bce1bd437b91730382040407d8cbd0252422402e8081050a198c0604285816a01b486d873300ba1d5c3f9873f050a18dc68e8ca4850b1d5c3f9873f00ba34746654157833a41dc094815703d633720abc0fb02b606748a690770dea1bdc8b981c1020232f40948faf02b6453407d819d20ee055c1428663897645ea142c1bf01021bd437b9173038204040798cbd0252017406087570eb61fcc3f8873f0ee640a433182852206333c8b68ca2850b020402e80c10eb61fc43c887570fe61e8c16a80b500da0cec32982848cc7017466a8fcd1951055e37a86f722e6070408080f30252055c388419d82b603ec05a806d033a436c6f38129197a3e748448de70dea1bdc8b981c1020203cc0949159016a01b402e8663010203043ad87f10ee61ccc3b78637208d1dbe02e8fcd19491cce3998cea8cc701746ad8cdf209e32e21e7cd791aa218dc6c5419d82b603ec05a914d033a04a41e781a31a92198c6ac43cf81f6056c8a6819d0dea1bdc8b981c1020203cc01486af025232f435c83cf19ca056c07d914d206a06721e7c6f701aa0b4c5a6419d8d5e1adc3149159016a1be437d8d0b1a0233bc30a819d0d220ea61e78b72833b185404080b5234233d20adc0fb02b611ec0ce815b20ee04a46a480fb02b6067483b812922e632f437a86f7038204045a3832501e646c402e83a91a5a333c6518d3d00fe05a40ac876f0eea1fcc3f6873f0eba2d3c06043a982b603ec37c86fb0752056c37a917301f6067483b8129197a1bdc0e08101168e0c9407991b100ba182464990a300fe08c43ca91950fbe1d1c3bb8b4f02ba337a5a7c4af169d32de66e8dbb196d324e6528dbb19a106760ad80fb08f6056c64981291a9203ec65e86f50dee45cc0e08101236243b4192819d1f5f34f466f8cb91b7705a48094d49816a45cc37a86af0d72068c672c5bd0b9a149a65ed17320ca43620cec4b7010246c437a86f722e6070408080f30252017406087570eb61fcc3f8873f0ee61e440ce8cbd199e3f346514cbd80ba408a0cec6f50dee45cc0e0810102523294668819d1a59324e0ad80fb016a340423d83ff096e03ec05a8cf50612038467790ed064a33c41188c930dea45cc2de85bf016a017422491451a05324e05a8cef01020c240d18d0520ae342263ed12f22a235425a7cc931a82338465e819d82d229620adc0fb098e40d405a84c70346324c256805d19ea340467e83090102118a07dc0b500da45cc02e86f50dee067407d8cf9067a36dc0e0910500560404658816902b601fc18886371b52121425684c3192636bc0f6906c82b703ec30983191aa903ee0ce91730dfa1bd437d8b4f01f6436c18d8dbb1bce120424291a91f5d03ee5a780b522e61bd437b80fb02b6121467e802b0381056e07d819d229a2d3c05a806d22e6017437a86f720ee04a40e08dbb01e6040418c871118fa18dc69e8cdf197208c40b4815b0eea1fb43c98d49050d31f60948d5b19a207ac0ab471180ba33ac6b38d4d03d640cc81441578dea1bdc8b981c1020203cc09480b500da017404084bb0c6e3294668816902ae1dd43f6875d0182036c8328c8281f706748a68b4f016a45cc02e86f50dee03ec242802d00560fdc8028d0b19de438425f84510f7e1f7c3ca90f9016a01748518cf081f72d3c37a917301f616f40ce914d0d5e1ae4388812918f315242934711a2b202d402e8d0b19de34046f3861507fe444c2288ced0f7e08b43ef8795050103ee0ce8b4f016a45cc37a80fb090a00ac8028c7c81f71abc35c80fb19ca31e207dc19d22b202d40d1914d169e45cc02e80e301f636ec18c918300fe1c4406040fb81c6456405a8d0b19de340430a80fa9b771bd437b8dba9bcf02d48b34c79816a340a5a7cb4f18f2356606a80b500da45cc37a86f72022130c6818dd7038218dc01482d31abd31e63578b4f016a1ae46f34b4f81aa033c0ce91730dea1adc35786f718f22d3c83b81c10052416a5a7c0b518f22d3c0d1819d229a35625a7c0d5016a01b489f84c322d22d3a6acc0e3095a03548b9805d0dea1bdc83b8129038200a4079810105a6356466e8cb7209f01fc0b49040969b12b405a806d00ba2d3403f80c10eb61fc43b990290c6e337c7e68cb8a05301748274b4d895a035402e806b169a02040609083205141de05a8cfc98f31abc0ce8c790cc6033c37a86f722e6070401486b701aa416e30f828e8cc71bdc06a86f522e6070401482d3020203cc09480b500da40d426186631f3b07ac6758cdf0e6718dc6684663a112038c25680b500da01743318f9d00fe03043ad87f10ee61ccc02e8615209f33ac823cfcd1995198e07184ad01aa017407d8ddf1a7a2d3466f8cb9046201fc3315035825244ca331c1690cc53e766b386151a5931e607184ad016a01b402e8d0b062e31e486d907b21e2130c0d180c10eae1d6c3f987f10f921eec8a54c79816a342c18b80e3095a01b4677861518f243c4691c4c31a4531e605a805d09b2428463c4d23816a31f668587131a09067605a91730dea1bdc18f8c93033a33e40e08023098202d419e8cf90dea1bdc8b981c1020232c40b4910500ba))) (q (ReplayFast.packedGroup 6 0x28623bac6fb05fa1bd437b8c87192a159c50c8d2905421dce37c83f50f81136637a86f70916285c5a582d90ace360a143c6f5190635846af8567050d0cf605484a108a61482160d1b103ce01f405a8c4d18ce313c629806101ca12bc1d6823101821d643fa877d0f360af416a82d905ae30fc625805120e203a462180a501ee070c0cf40fd8df21bec3458deb193237e42458bc681df1bd437b8ae715be119c56d4085810a07dc89981f3010b021405a833c810b021415880fd209a444c68c803d1a6e018407787651b6e36a403e86f706320b4c1158da707fe18541608cdb01f2006439787f50f724262160c0b505823162269c4d30897197487542c1810a1bdc18c82d3004a00a40cb40fd83ce01f4077914d010a13648ac80fd0896337c6eb8c8f01be0b02225c6fb0dfa136425383190dee0b3c16a82d30d5e1adc31490af04560ac422584d90562134c3ba8c7f0ee63502269c6f509a62c823bac6151b8e32343b9c48b0cba2c22269cb3b08ce2c1a225c07d19d637ac22591351ba603e43b940fd81de456485786f7010a0c641698029004a0b3c16a84d9222603f40cbc17902c903be37b808506320b4c05a86af0d72134c26380ef032e311a077c08509a6131c37b831905a602d435786b901de31640cbc1970a55134e37b831905a600948c5867081df01f4077808506321bdc16782d505a6136488990af21d246dc07e819709a634f466f8dd7191e0c4c07c80df0e59134e87490af00fa136437b831905a608ac16782d52226134c07c87750ace0d343e047759bc6372c6928c950ee70ffc01e848b01be0244399c01922f21d3a269c6fb0dfa129c37a917d19c231dc143c48b160103f605a80fd18c5065e01480250d5e1ae40b2817d0a4103f605a8c4d18ce312c61f8313007a122c06f90d30121021635b86af0dee0214077916703ce36a469b8d551b6e18dc3148da7032e18540cd8b7081df03bc67c90e9034503be87491be810b41ec05a80fd09a6459c3bb86630c261bdc1d680851a7a337c6ef8061046203e4573865d22820a1a042c613075a1e3407783ad0dea1bdc4218adf15ce11a4399863708d603e46a68231058205743ba87730fda1fc439a879f0efe006415e819f0062021416a81c3014a3262331c66318b11e3605a86f71bba31c23bbc4d322ce03f430980b5189e34b4668806101f205743ba87ed0f260a7c8d58d0e89a703f426946638546363a269c6af0d7243a429540fda0f6198c07e91670f8a1ddc07780670dfa1a9c35b86af0df21bec35c862902f22d3c1138fb70f1a16fc0e190c9053e180422a868b02ca00ac07980ff0a22111c24384d3075a29646d444d3a2b242bc3cc819f0efe1df43f887f50f761f2c83a84d31b9e19e46e94b4f81de019c5a6c34701ad2d1e1a480d68f8b03f4331877702f2032426485b5044e0fc41ac8d950d5e1adc31487c514b334dc6d58db71b66437431b867918691f1637b83ad1b4618dc87d47998f32371a3dbcdbd1bb11dde05a86b70d5e1bdc6268c5918c631c41d686370c52425c62f40fd80ce0c7c07880d701e20c7c05a86b70d5e1ae426380fd188e14843bb878c81fb131c07880b50d5e1ae43db80fd18d614843c683f11b391ede07880b50d5e1ae4631852123261e360bc87438a92089a07ec4ad01e20c7c331861320f61adc357856701fa1fd43dc87db0e8605e42d685bf044e1dde1ac87698c4a19b23a1d0af095a02d48c78c5e81fb159c26384ad01e21bf437c87c501fa05e43a18dab1b4e0ffc2368487091612246458da5008e02a4229834d0baa089a3a1c77d0ace1bd437b919a81fb1e6c3be8567016a313462c8231075a03f2388c0ef01ad03f607e82c28cc702d462782a31aa5184e309830f061a34da309d0271aa90cf662382a319ed06762b387c082b70af40098231034a34f42b38d4482af444433640fb8fda1da205ac0b521fa1bdc8b983dd016b02d48b9805d0dea1bdc07d815719f235bc19e8129038232f4014802b01e604040ad8da9090a120c06a84ad098a130c243861305a645d46db8daf00fe07b43bb80c082b702d40ab833d19f21bd437b917303820404658816901f632f4882806d0102056c69b90db1aaa31f431b8db7033a44c40f68daf050b131c23d419d896e369a0adc081016a055c19e8cf90dea1bdc8b981c1020232c40b49049038603ec65e910514b21d043fa874d1b564194645848b011d055e07d80b500ba1bd40ab815b21b631f4331819d016602f40d184c3214e12046a483f7090e04a467a8cfd1a16112468187b71f2e1dba0cec6f5016a45cc35786f70d7206741428cfc833b1bd48b986af0dee1ae43a1819d0e211dde02e87570eb61fcc3f887c90ee61dbc6dc8ce08edf19f426b4711816a01743884743816a0174094871199ea41ec68580e1097e03043ad87f10f76348c81d90a68cc7131423d415b82ae02d402e815b016602f40d184c3214e35241fb8403025233ec67e80392195056e07d91b10dea02d48b986f702b635d467e8d3b01c204a40e08101196d056e07d81570dea45cc35786f70d72056c142c129033b07040158485098614aa0add1b102b602d402e8d0b19ea33bc87084bf01c246b439c800f0501056e05a917300ba13148cb90a70056100c8028cfb19ea33f46778cf100720384038873f0fe61e346e090a282af) (q (ReplayFast.packedGroup 6 0x55e05a82d505b206fc62740ef816a03bc14b829918ad03f6015844681df021405a866303e241940ca806d01de03f437e86fb094e066a07ec6a70df2065403681f120ca03bc35782330dda1adc14f86fb0c020d1c1ac81572222365437e86fb094e134c07e40ef87e20a8c0774233816a315a077c7c1016a1bf437d8c6308ce129c077419b9b2a056e3e0846701df03bc57640c180be01846674085816a02140608c47053633da060c085016a056c04290db0df6066c119828705360a5417d8d95057a0a1406042bd875a1bd437b8d6b1b3a159c50c82d71a2d0a1e11983ad0336021486d80b5050e0af41d5829318ad0eae05a8c530dea1bec37b8c4b05f61e621d4c06903e6059215ec0b5050a3e52143c0b518a6318c37c86fb18e21a4431c4233810a436c05a8c4f0536354a0cdc0850532066a115c1f301ad068e0168446833702d414b8c5682b7316414d8d8e81830ff46d140858df21bec04280c119f2340467a91b10102056c68184af01ca066c3488cf71a1633bc03080b5188e1adc35782a119da1884684822d0c1a0ea4816419b99ea1bd468180e5095e07dc677806119f246c426385bd0b7e33f41ff90cd08920c948a2823119e1056e0608d010102021467c8d0502b61c4c685415b9a0a440467c81a319de01848d88cf5016a311c37c86fb1a0603943ae87570fe61f240ad8cf703160a8467686951a1208b433f902d057a1824068866c82b733e40d18cf500c234143ae87570fe61e8c07283df067e19fc68440c1810a1be437d807d018236a469b8d6f02b636dc3b28dab0d2203940cd822b1b1d066e6db8d370d6e1abc3148da707d218540cd8b72845702d462c82a11a3208b41838061228640b20adcd371ade02d462c815b03ee36ac1158d190542363a115c6f5098e16f42df80e5095e0c1c030822d1b4e0ffc8a2844882b734dc03e91bf1b5e12e46c78d6f016a31641508d19045a0c1c03086f90df636ac072902d0c12056c192828682b735bc0728d191aaa0b5c0ad901c833b0c9433a415b8cfe36ca060c07d010a02d40f391b102b606740fb822b18c634f46bc8ddf1bae018425a80e50cfa03043ab87f30f461f241198775057b03b48d28226846741f46bc422b82b6021437c86fb033a1a440fb91b103ce01f422585ef09760af4115877304662e6c69a8d9908ce0184072867d22aa1dda119cafb0cfa3662115c08502b606740fb844b0bde0af425d86f90df61a448d881e700fa02d437b83ab0456313486f8d4101da062c33e82270b7e136c3e887ad0ec21ddc1e48872845701f40f380852362056c0ce86f90df61a4422581f70bde12ec11982bd07561a9c35d86b70d5e1d6c076818b0542087c1138621211a1734375822b03b60e3c1d2422b80c2079c03e86fb0dee0c04168908b04560cc486e902c8eb7018425d907901821d6c3f887bb016a018425d876887571adc3578621211a2e7215ec3ab1ad503be1e480ee846702140ad819d03ee112c2f782bd0466354c1fec6f7075a3772119c6f90df61a440fb85ef0c7203b403284bb2362079c03e86fd0d761adc357818b0542087c11382fb0496070c86485bf0c4242345ce83fd21160cc469480a9090e128421390af005e03040798759224e1fd41198d5e8bdf46c40f3807d1b1635346f58061095e039406087570fe61f246d180e5016a31c4076818b044e37e42df84d98cfe136a225c6f90df61a448d881e700fa1adc35783f509b20eac310908d08962cf22b4c0c10cfa406a1d5c6f90df61a4405a86a70d6e1abc6298d311afa0a8468986210c02361c306867916e630b41fe83ab0e1e17bc2b486a28c7302d437b8c4f18ce0eb431b908e89b30f7c37a81f7016a31c46c58d4d1bd603b415084af01ca34ac3cd878d19320b5416b90cf1ace085c26c85bc833b056c3db879f02b602140ce86390e26351435b86af0df21bec34686211be619ec3068b9d07922dca0cec19d1be91e7e0ad87b70df202141fa815b0f3e364c3cf86390d6e1abc37c86fb0d1a18843898df30cf6183459e479f816a1a9c37a86b70d5e1be437d8c711bea0a842b3868d0c4218046fc8b21164a18ac58f479b9a56037416e878c8c7318e46c5479985ae28623c6cd4d00c2407a3bec5f118591da684f8c5e89b3018437b80d520220b3c16a9016879f018414042bd8dee0f3c88b8ae682b702140ad83250d6e1abc37c86fb0d2a1da2143c6950cd9056e04291b103ce01f41438d3d1ab6018411883ad057a13641d68d3d00c235e48d881e700fa37640ad87f50eb21d746eb4775831636523aec0e5096603020adc0b518c603b403e877d0f36056c16a90cf20e2070c3ba8cb8857b356c6bc8c8f05b2037415e879b0fea1d640608dd70962370a19ec6d30e290b063ae80c0850f0214160828709b20cf46a24287810a0b0414384d9898e13623bbc4af19b1136635b86af0df21bec34a86250cd50a1e03091b103ce0a1c26c83ad04620cf46f184af0eed0cf6143804701da1bf435786fb0d72159c3b982a105f60cf23bbc0ed00fa360c07280c10eb21fd43be879b057a0b5486790710386330c3bac0f7033d136602380ed2362079c03e86fb1aa235846af80e50972159c06087730eae0a843f982fb0f9202a46b284870cfe135a143c6fd0dea1bec37b82fd094e0a1c1d6877509b235f46f182d90ace) (ReplayFast.packedGroup 6 0x163c27485109b4f105c2494da589d214526d1c3c90765344e03d807f1a2509de13b838e9b3b028c2554d99835e07826cac72506b21a326c9c4391b1f139c2894d8b8a5e1b8a6c3c6cf1a31360e29986e29afb1c9c2ea4d7981e217540fb8fb49aeb1c8c3854d6f89ce14426b5c52d0ba9359e32a863e9acb164c6ab4d5f8a5e34f26acc5e30bfd355e0d785849aab10e47ed4d538bca00ba6a8c07d010235362d1856e9a9315446a2c07908bd350603e808119c934f636786e287b30c8c1ec4d3b8e4a1c2a69bc5051a631a643714d2d828614523d8c5e50f6134ae0d78d2989de1612692c3452309348e352870a9a3f15042ea4d1d842a082406b4d198a5a1b8a68bc145071d344e19982e09a1f04940e54d0984e20e22682c6c70e15340e1928cfb84760b3267ac08100f633d267cc393057933de040807f19d533d6266849099db01f403d81c899d7176c3204ce9828a1442672c4e10ae10ace19183b90565338603087bf217a40c4861800f079d337e2c8858899bb120424284031f49336e87287b899b30ffc66ac451199f2d7c0384ccda0de1d2a665c039198703840384cbd96be01ba65cce8b0c2a3a0a65bc047014d32c60838196995316e42778582994b07e408381b8994715f47be4c9d8192031c33846658cf2182c3324c9983f205dc0b24c9589de16342d78582992704040f881cf037132362a485d4991707d41134c878bd61b0a63fc3f101e241c40ed804f05ea0bcc0538c350b361b246354c7d8b3a1c2a63bc31d06bd31c603f830f20a531be81c83ce98d70fcc3854c6789ce143a631c1ff07b52dce5b9828298bf00cc2468c5980de315e886808e98a708040b24c4f869a4272115c067045531362ec85f69897036c019806e988f0c448614c45875a079c0cf4c4387a6035a61fc203173530d60a5815302060e22616c54309ce400a5cec3f90891285e2638a1697370cac7d94b73a166113a5a7c5fb0d852d2e246808e963f18447444afb82b23f0c3534adf86c60eba17bc2f70e152b6e014827c94b304c412f802e9433140409547ad85aa1eb250bc32b0ce521ce10187c2908741ac04647f5874e067a3f9c23f04f91fc601b80708fdf1b2c36283a48fdb18443d2907e8fd70fe422847e981fe05923f3c1e501f205623f0c02902120e2c13e47df94b601ca3ecd14900e11f5e046874f0fab296c03847d1880e101436147c780a20bdc24f80a88f8b07a43a947c386560f6a3e0c71d1f411eee21a84a08f6f095c3ac879c8f6b037401e82dd0f451ec62f1802e8f5b070c052415b809e076c0ad47a5a16611423d1c07b210d1e7e030902c89c7138c7ef479b81ca1dba3ccc08121711ce603187388f2b01fc885479181c613523c6c5a1226511c604084708f1701ec887478981ca3ec23bdc6c51f711dde2cf8fd48eeb16747e947738dee3f623b4c4b1229d1d9e03d91a28ecb1b147d1407180ba01c2037c05d00dd067e03e819e84ff018413f409180f6024215fc07f057d068603e81a0834b01f40d2444d80c61132046c07b011911be040846e8893018c224445180c61142227c063089d0a0e030828282bb017c0ae415980be0562236c08108d9023e03d808e8ec3133424742c380fe0b0a0cdc6c503350ea60bd83a88cc71fc4331475d8fe21f9a3adc7f10fa91d663f8878a8eaf1fc43b347538fe6455a309c7f30c251d363f987c28e771eb43f547378f5a1f8239ac7ad0fb11cc63d687d08e5f1eb43da472b8fbe1fba379c7df0fd11bc63f687d68c731fd431c46ef8fea1ec2376c7f50f11006639d80188dd71cdc00c46a78e6a0062331c731003118e639780188c271cac00c46078b3a3fb2302c6c50de518063638600871b1b2c1c6438f8d960e3a147c069051d0efe37b83be8a231b2428845858dea16122c3c6f50b0d162637a85888b071bd42c1416580ce05922ffc6c70bfd180e36386068bdf1b1c301458b8d8e181228bc6c90a2d144e36485128a1f1b2428745158d9214521c5c6cb07150e46365839087131b2c1c444d38d8a1bb2225c6c50de10ff636286ee878b1bdc1e243c18dee0f021dec6f707790fa637a858a87571b547f942bd8d963f02143c0691eed02d605a8c70850b02d4637428180ce07cc0bd8164846707cc03381732079056e07480a7014a08840ad821e832f019c0f98196837f193417d419b8a9e3ee20adc7271f05055e32684a081df07dc2e6822081831c0c1fa40938f5a1f1a042c7f30ef501b60498d9500da024c6c7406d810a0654049806d0df203bc1fa81f120ca1bf437d84a702b5024e0778085025202d40498c631b5235e466f829b054246c402f8d3d1a3e08b413f87950fbe1d4c0f890652092323c0e1807b01ba0b7401e808c8127065403681290d4e1aec37d808102ae0a6c15080c103e24194076818b20920c040e181cf037e0e3c309819b012634a411983df1f96020437a81eb218e407c2348a0884671a9c35786f9044e0e942af86ea8127184c37d83010182020437a8d311952321c6898d5100820b6c116827f14121e5423387df0ea6024a0cdc0c1199e33546748ccd18ee3274694822d01ba00ec046874f0e9a1fc43fa878b0f221e9412c82810c560cea0abc0b518b202040f89049039e070c8328129016a314c6228d57187e310c184805f03d600ec0ab808d0e9a1fd43ac877718cd))))) (q (q (q (ReplayFast.packedGroup 6 0x1ce2908c36d077d19be26283250cdd1ce60038738a41f131c906c2030b79482e20b904ca4131654288520797e6105c5e6478b80661e2a0cfc10f033d2e6e03280e7173548161169203862609fa65bc0e7196d480602480ff02ea052a524ca49082e28ca8ffc4e90b0947f636187d123f717a401751f98a5e1b7a8fbc7250d2147d61fd848908d947ce1e183dc9fc309047f051f1821e16040e051ef808a17c421051ed898615fc2de5081820e42028d5c5990e4646aa8f5c6d90c3d19b611c828e8cd719ac06a866ca3d33a9c704829f1d2d446e18480e50cfe446a8f3c07d01f20794828473d80fa018c0f4873d17394796110912f043d1ffe3ff852f1012201a8a9c61522a5478e0e880a6a3c31e3c13f51df8f1e0f3a8eec111218d476e2bf81baa3b31aac352852aa20f441c3d0908a9caf01ec0408e56a3af155c10f51d581ea05628e9c1ed02b1420e16e83070f6a474c1ef874f0eb2420c1bb83a4a3a70b7404651d186660f9a809c1eb2025473e2c884a6a39b01fc1188638a39716746b751c980d2471e36c8624a38b008c00d81510aae05228e1c2dd01213ee61f58fb8a37f190c88847378b5a1cdc3bc46178cae185a8dec06723731af4358852aa36f1b048d8c6b50a5546be118879ea35b094c1c0507f861a41fa8d0c069234146ae323870aa3531a6c1be51a78f7a42f47e190c3001a05628d2c5e10c01468e35e86b10a4d468603282a8a3371b2c7c650138626404a8cac6d922cd464e39291348c4f189c3588622a31f166c6b7518b802211428c4c6d922b9461e3678714a30b19346ce5183819e009c66a517d87fe11b2821c1e5208545ee270850291b3208441f825311b13356322847e800f005c0038cd4a2f3190c2ff51758b22428a8b9c73f20b2112266dccdb011d45c636b9112a2db0484284516980ca11728b2d139067520268b286d70a9e033c0658067101216f28b3c06709ce149a8b2c06722c3153c291515f8da6195c38a480989de149a3fbc8090fed457603491598bc218928abc7450f7a1124004806e8e731ce41e75155845a454e18a83cea2a3053c0a4859d0a1d1f5626a87d50f9940a606480c70ce91e0e24b857d880611f20cfc57d038100161d682d90f06067c002801320511e0e3c187810f421d443ca80070119453e0528f8d015145362b381a4a0530c14814514b81d20744052514989e2102c36151478186100c02b802ea28b015c223850d08b91a3e34787010d25450e0f5815ca283131489fc40b08fd44f6230863a901b203489e88f50242272289ec11b024a255a406c91d1326047455247f78fee1ff409287f8901344f44048121101944f608e811b105d44ee499862d126144de04581cca26b1bdc38551338da21b7a898c63107ad44be393870aa257156480151278d3e0dfa892c1f5202d4476885869d0c75445e36786de89ff1a7427f85f6a2270e7c87751118bc217fa887c5d90be544361b88135071d442e2d1856aa20b194c2ef863aa207193405182fca20310ac21e802e81fb007407e50fd80a602b287dceef1df218dc78150f784d20be287ac079055d3e86390854f1f4143c626685c2a1df1c8426950ed865a0b92875c6430e1543a62cf84a6a1c70d6434a50e1865a0b8286fc6510e2d43762a88524a1b304841be50cf824a0df2866c5550a1d432e08881e0a1931b6429350c78b2a15046b750c58bb617d2860c52f1a6d42fe2989048a173119c32050b389c214c4857c1210a0942b615c83b4a1570e847d04cd9896e3362854c4e10b463e2a851c6cb0e1542862d1856ca13f13bc2c450998c621b7a73ac4cd011639d21fec6d70aa61c841fe50978cba402284ac2b9075d423e37f86f9048f091c12486c2a11b1b0c12483c2a11701fc182875ea11311fc24285911a51421e18981ef2185420e1168256a0fb03ac17480a8a0f707ec1dc81b8a0f303c47ed507781e241d60fb80d6a0db0c64173906b84760b2a832ce7700763ad282dc6d10dc140f631885f8a07718bc3704fb9a0760e9481e81f5043e089c1ea854907b60c8c1e181cf1f72117282bc0d507b5414e0338522a09f16642a08ce989ce33a2826c5db0bed41262708504a08f122c2448e2ea0830ccc1f0503d86da0f5281dc1f5044e3ece36b8fb2997b32f42244fb985420e3c7dc503981d238d2667c4b1199e113a81ac2d7220d40ce019848b011d40a616c9028a05b01540a75029811a41ac8835027818e089a811c1e501f2067a7d9c54b1f6531662458c58a03713847c550198b7e135250cc0431431405e19180d6a023140403790f502553fb608681c09fbf18e43a04fdb83ea035a7ecc3eb1fab07d406383da9fa700d40374fcd80be41027e5c059005d3f0611782db220d3ee61d286d71f671c7c7f342bf860a08bc16b82be9f6312fc30584509f5f19f419f4fa383f60ee41ec4f9d877218627cbc08b09293e5631e8f83878e0ac41de4f778d2e1c526fcc2f501d602a26fac1dd0e1537ce2d4865f0e2937ae24485c29bcf17642fa4de3873e18126efc1390715377613483889bb31c843854dd78b2a1c2a0a9c5950a1d05360a9801d0299374e32a87169b9f10d42ff4dcb8d7a17fa6e3c4e92005370e19183da9b8313a42874dbd8a8a36a26ddc71d0e1536e603d807f1b6f094c1714db38d3e17da6d7c6430d2936ae2d185c49b53) (ReplayFast.packedGroup 6 0x11848558d0f10c626d467589b2a15706541588461058a06d406b90ab1a1e33ac40850ab9a1e204a852c0670a5541e6192867090770ba40418581032a1bd41588461107600a40db82d3064a1a3c83c81c91ace2662844cd67151941e60e489969cbf190434f85db076a29f241dc2e90562118472f90790dfe1a3c41d802f048e1b347ff90678dae1ca27ffc72120ce3ffa41dc8371ace20ea843cda314fd41e638586910d8a0ac423090671f5e445c538863114ed419e2978fae9cbf0ba41768325214a1bfc72f4fff8dc63ebe56b8d6715a93e2629785311245397e33a91a1005e1b6412347d581c61f52002c3090009397637b914e94b309bc52c4c7183ce31c23f0c0ff0fc11e8e06e87a29cb31314844473d897a1cf272bc62d20b5185e36986169c9b038c8ab4e0d81ca3eba703c061210d333e0718cce8ccb12fc332479b896a1e6a6f3c6bf077d34ae01e91c29a1701848e64d018caa447267ec1e922992d2e06f8b4a99e30c7483c4cef8e461a5262fc6450d291e5606f8c5e8f1b0c3c3ca44bb82aa1e32238c4bb08e1332e2ca90cc9973164c911488f8b1e223a651c4af23e932660fe91ec963f07f48ed48d78b3e4612469c1ff20cd20f63158de6906b164c695481f8aa642aa40ec10719311d9e06d8766903701f40408d0119fa01fc67890db19de465c68586b70d5e485a3b2c36d0779067e0fe819e87fb1c7c3b243a187420ff240cc1fd194520561908f888d271a4c03d807f05c62062349c81904a6227a056c6470c8a188c05680c9015602a49108021090502b632386450c46120423f9221004202b2311c8d3245602a205bc815106a20f4243881b016e207c325881c816f235c03e807b01021a4c723807f1cc2188c74386471fc2395c05b80d5059e0ee473f8b1f0e263a2a58fc08100f6199c74488610c223a0a05bc8d70d2602dc03d88d700fe02043498e610c8e3f8466540b780f60204741807b00fe020473086471fc2395c040807b016e381c0328b1f1972189c4304b1f80fa01ec0408e4700fe398419280b983e2035a05bc0af017202dc040807b163e1ce2349c835102a206c41e84871c1a1a4c40f4e45890211fc2748e3f88061452349c835107a121c34980c908fe100c7ff4693906a20543118e0d11ae20f4243870900f601fc7268e3f1cb2235c03f807b00fa1c2441a883d090e188c40a8e0d1c9a38fc720918310361c0424081a901ae0d24040807f0d2538fe03e807b1fc2355c06a84c5059a0b3c0168249090606bc2c28e3f1c96391435992169aaf120423f802d0812355c1684e4da44e20d446b807b00fe20f42438e4d0042396423f4e4d91ae01ec03f8835102a383441e84871c9a39662628e5f1cba380472c82a30d1d39760578003245a01c2726c07b00fe01f472086430e12120423f8581005a00ac201827d1cba393422c80791cce05242f88e270a2a2032916c011017245ca915c01f004248a616680d508fd489e41a88151c1a3f8440d9229064a489a914cfe1107a121c166802d08fe1314913c08100fe189c90d88609d03185439c48d7906a205474080e911ad489634e857091af206c46b883d090e02ac03e808100fe48940e88ec8a44b121c054801f1fc20b3418c84870152011c02882a8a44706bc2c34e81906a205441e84871d020324073847f08061162740c83d090e38348688e8101514886384921d835e3b1e2c28e6b8d820f0a706c8d7103701ec03f881a98cf150c6334d1380fa01fc43148d3818e0324166802d08fd188e40a883500f601fc311881b91c6206c3218db711a5188e41a88151a263834311808100fe01ec730883d11ae121c73580eb1bf24344740c04708b139ae03f80810e021a4e34986510c7d188e41a88151a26235c7f086231997031c166823b06b631be07682a88c4720d440a88d71fc238346898643001e02dc040807b1d8e395c3118e6b243a08ec13e82cd1d12012c02c83251c0e3a047458ccb0c1a31ba311c07b01023f8472b868706323a2474582cd0c1a09243118860a43b01ec040807d1c8e07f415480650d1e4866263832501ad3b1e7f0883d090e02a400f804700a20b3418c82a89c1b20d440a883d11ae121c0578011000602e403e808100f601fc261847f090200b4010840b0afe48647208ec70152039c70680710e7e4164228921b8bbe190290cc07d00f63f8416882cd018e0c8c19280a9077e392c7228e3f0d6a485e30a862910c1344e41e88d7090e207e40f864f010201ec03f82e309261904126840f0bae17ba46bc64b0c8e207667b88d69037238c323881c902b20d490e8db900fa206c41e807b19ea231c10b81c91029206e6dc85a1107a01f4040807b1036486467a84930ade231c2078417116e152490b88a4903748846dc85a1107a01f4040807b1a26486c67a84930ade231c2078417103620642a09216a44336e443f521d906a36e441e921d19ea231a90fc6b50779487638487011919486e40e92198c96234a447c1af23fd20f6040807f107a190c324888b911a359c447483d907a222c32288d711a636e6040807f1acd20f66dc92190c9a20f290cccf7103920f667b888c8dcb18c437248398a86143a41ad219107a190c41c8cf710694866040807f1ace20e2889c6d52225485e2748152a2c715442914cbda2c6000c0088cbca42b1afc312521381c2)) (q (ReplayFast.packedGroup 6 0x1c7c3908224a47f491c8f6905ca467176431585f2a45b36ec60952219b762ada833c34d20cd485e55f8aa91b762ad28fbcaab1a022a8a8f6cd6719d636ec60451db80b6121420491c58dae153c29051a1850e0a9a8cbc2ad05ce0aaa8c1c6d50c3d42268448553229d455e4f6812517e9453e204802b0dae45360b2852a96a7421c5a950a586a21a42850c02f06ea426627986c2a1131b5c290907b8d823df483d5087898a0d44347507b87b60efa5a9c35116a537666ec8c2896eb04944f04b5380b62d4c1768b749bb3168c60a4b5380b612145a98409004e0b14180809b01ae44940f991b1077d36ee270910a9a0b14b42904cc181ca46325a9c35116a532f638e869496eb12142018b74994b1b146dd4b7589561c0c34a4b5380b612141dd840b08121bdc34a86ff0d861a3c36c819c950313848504a7b8e4a26de1a9869491a313148fb405b91a2016a4dac3231a3926ce297850891a311dc23a8591014620d44d981e10b0a13dc4da83010476015446849b5936a0c6407882d3233a007c102814e936720d423a8477035a06a405189b3060226d41a7919c936b009406682d2936708ec13588d093631b146ec48e181a2089a02dc59100b634a246ec655230d02e667580b891a30b4c066802e90772b4c84c8ac6901f33ac6b38c32876b049428240b98c7e1954564405b856211840ca80b900b61c9c391871f076a20ec4689157101e26da468c2b111a209b446e8301063247b416948dd892e180a468d23311a244c491648d190c62dd241dc4610562421c8448d67056226c21dac2c7036e11d402d87230e3e164423b8461076a0ac4032883b19d6359c46a889d886a116241dc06511ce20ec21a854908ad20ee470913111a1203e092864106ab1a7c1be41b9886e12aa02dc80f00b648848fa86f50b221184158819508ea06e490b907b20f20d54385481193e204945fc43558d8e204467589b306aa04948ab4811936a0d54092914c86ab330465787131991016e407859108ea11dc37a82b108c21c2c02d907906aa0b1c0db859107690d56363801b113a47d441d405b91ba1bd42c8870b058e06dc407847508ee175402d80c301360d54017405b8d8e06d41dc82b108c2453c10f805b00ca01a48e2889d02ce20440928cc1195e328465a8c41197607bc18984bd01c632f246ec6f50b221c2c352858108ea0874852914e907701a435486a50c521b1c652881111c2237409286571991203e0ca85910dea0ac4230880f107634148ed49b19b462a0245fc657201106e690b81f1037200a401182d3233a489a41dc4610562164437a912f101e1b1c0ca918290670d4c8fb480f8b02164423a84770dea06dc163870b10760ed68a7802f0136468205cc1950562118440780b9117e0ed441989b110c6190491f8b52876b11841588a7b157e190434f83b4917f11dc45f8855058e06dc2c8802f230b110c25548bf858e06dc2c8847508ee0ac42309185117e453c0178355248e2f844ed8125232d0d561aa84ab00b20c028cbd197049a0e02923cceb1ace3072922cc1b1852490e8988c26a30b0ac42309184a48333ac3208bdd13ae48fe34f90ce917f231467588be9067218c5b440b9901e20cc05c523d8cae461a91dc6b10bfd48e60928380a46f0f241f15231a11e1412916c86316d5460e72f8a74a0db09b4301505d99d6359c5f54ca599d6359c46a4b4f8a5e4262419c581032a164423b86f5056211842558833244232948368b4f0d6241748c182b124472aac6b38aa8a0db065415890ab229a33ac4318b54994b20cc91084750b2212ac2c084770dea32949118b4ea0bb4174347906d0c014176344832520b9488e35891c384da1802847c69d0c81419e1368300969f1bfc84782d3019a0c640178301021a2d3a652c5810dea32948e1923120cd26ce43189b2a3873294910895b0dfe423c91182d3063248b48e18728a4630d44916c30104760b4c7ffc3250d1d3296230922d0d9a3ffc3928ca5032a48c291ac1f1037148ce4318b76a463103c1589231245e26da918c52d0a453ffe15887251ffd48b639290792442256c37f8627244520ce2c884ab08ee0ac40db82c7245a16442558435106548be092850890670b1c0db85910956065423b82b108c210dc0178833106e20464088ceb102548b62308435086e00bc44ec8a319d6227241bc125038d20ce4198ceb106d470e38e90790c4d02e68e192170171489e192868ca447091c16985eb019a1b0c086802ea443007c00e82d301a206e290bc0c7018a0b4c01481b8a3eb04040a851ed8492180205cc475101e470c05c49b7936e26d28edce5f210f421c54551cd86a21a5205cd1cd063202e28e6d07b060208ec16980d1044a08841ce83f481730b4c01280b8a387203c2c0859108ea11dc37a81b7058e1c2c41d914f005e46862558059232f0d3c180483b8d4a4292407c1950b2211d423b82b10106125c050809b1076203c8a78a6f232e343c4d8519790c62d4a4d8c8631361461655d8ceb157d453e16281b501ad203e418880f1a1e226241dc2ed010620ec3018195056211848a78ceb039227228c1d14d22af218c6b38b58a29f07244e6507b864641ec0fd802301ad45364318b56a1572a946758aa890770bb43018083215620ea88ec50521b71a841be49b790c6359c4db49b590c626d2855c1950562) (q (ReplayFast.packedGroup 6 0x6ea82ec05b0b223b1c0da8a7b20ba033483390f987b60ef2857c35105f9419e2c88ec700ce16048d84813906e204a82ec05b08ea164476381b5036e11dc69282fb05fa028412e802e9c93390c72587131c9122de03e807b1a1d229603e88b719ca22927d7c4c5214938fe11985229a5b06f45714b679ef6143c2888403026600ba5aec6410bae17fa5a9c5a31ff126c601781491c7d259606983da825b166c2208d2c8173034c0b2405b80b602e42cf80a3025a13fc40781c103c225940b981850a452596816814f0602007c87c480f805200ac16980d5090913fe06880d31f5d06660158021029d04b605c805b056211845a984ff025a359c82e921b247e2fc2096c9b1025a13fc0cc82b108c2203c5b3821112ca359c90d924f247e25da4b2cd6712e22592407c46116ba359c2308ceb101e493c1088972936313fc05182b108c226c483382b11ace0ac46758bea9363085c857846123d9203e6dd8c1c825b13fc1588461101e26c40968d67242d26c627f81990146167c158846116ba190434f91f7032a491a407c4ff01460ac483386f70b3e26c4230880e89ff2c5c5b884fea4b7258c4b8c6cf1b0513fe0cc84ff08c2496c6dd924324ba493c108913112e14976927821112f5490e9218c1aa4b713fc6039131182542be051906689ff2dc427f4b6ba15e25f25b3c2c701462daa096c59f0dee0b1c0518b5524b604b25aac02716cd13fe16386f709fe2d5458b525b8d8a1c7c3854b5589c2028c2cf846116a936766dd8c28916b13c401744ff8b3e2f646038c150d8a26c43858b910e3e2ffc45a859f09fe103c6ce44ff8146142428184ff049a0c048b1c32d07cd22d645a853112c6458c8e2815f09e200bc21b88d6a4af0ac467552538e461752927c121144549266758c0aa48f078491ec11106f9489e0ca8ce4a3b70d44180412d825a235a899c20501ad2f5e6dd8ac2833306645b8c43511ad2db62cf86f70d8e1c2c0518d3b0e462dae46b842f025a2d9e0678484825b167c2178443090a00bc06480d303560784096822683330ac4230819921552d86391868a83331184158819909c2028c2cf8b5599ca06540f081110a0e29f620788d683332ad46758ab08173016c05c82b108c229f45aa819916c2476c5b34b698db214825b3cceb1ace2fac4f1913316d92d86158846123b62d766758d671811066605c8a7d16ba26ac15884610331152e2a58b578dae14820ccc19916ae138409285050a0e36ec296840f16d2165c22b85d50a461c9c7db4b5d80b602e45b08a7c96ab0ac423091db16d633ac5ae8b6716aa06644e44b67a3b62dac23082b119d62d74910895b16ce486c31389de96cf11841588ceb024a44cc27084611b762d9c5a7c5970e462d3c2ea4b5d97ae274c9128b5c96d70ac45b08b6b16ae27340ccc19910c52dae8ed8b612442256c9138b6b13c227bc1eb862d0c4e279a5b5c46122662ddc5b583d70c5a189c5b852278e3a48843454b6196c227545ec9225824a06f2910c4c5064a3eba8fbd2250c8129f602d80b914fa476e53f82d301aa12140b0c40b02c1397e18c922694ff092411d860094fb0ac423090ab14fe33ac72f8a7d156206644c94a7f94fe2ad44cb9133833233927d7c2d3005a1212606caa123ee2aa205cc2c516a6476c05c82b108c230347d791331ace49148abd23f17dd44ce6b38bf69f5f20ec158846117ea486c9118bf09f0b15342904c0d9f5e0b145a9805b23b602e441d82b108c248847c28d670d8e1bdc8ab9223181a13848998505024a276c4f385a3247944ce2978b2c981b2ffc606852f22654916368903aa26718bc8994f858d8e1bdc2308f8522ae48fc927921b1b76308a7c2c6f7245a309c2cb912f1f09488615884612442359c5a152238bc247aa910c4611876485e90d923f18713ebe5a982b108c2488c23082b116a6476c02d80b91f5e1b1c37b921722ae488291fc435222148866b392211581485e23082b11f5e1b1c37b921722af165c8978d3d0a5a148c21a8fb708ad41ee0fc810703752dd66c589d8969f14b428246e5824a19042eb869d0d3e0dfc283824d081e162a0b0c4030bfd02e68ed8b53058a016c1588461169e02e437f872702c2359c924880f24a633ac82e8c09024a288c372897282c32d3c7c29157248a1bdc91f913116ea301c83d8a230d6a25c42a6852302c2057c1ed81bb077d41ee6038a2312e21534291852102c241ea91fc597182a27bc27081250a0a141c296840f0a4612ac22b81f3013605e48f2515795aa44c45634f8595a62fd460991571876288c4bd86e58a9a148c0b0815f18c606ec1df86c10d6a148205cc2b1169e165c37b8f850e161a9405c86e51ace0ac482e82b124a604946758d052092302241dc4c50ce11b9692d8f85248e20ec37289e10c62341488b46e59f0a049491f8d050dc920ee60a89ef09c2049441d52479826455c91fc4e11077341428240b9969e3e1405c8ad50d9e341441d4b4fa4ae48fc5a751eda3da491a5a7cb4f24b72fd4922cbf722622fa25a7d245245a496c4f78b4f13c1496e09292590a5e4124372c6e5180d49666dd8c14a4af02e456a8ac715a62afc5548b4f8d9e2d3a92acceb0c82279434b8d8aa4a733ac4f15251832a071a924cceb1591476e8ed80c901a649240cd524fa436303a926c43520d9492e2f09182a493) (ReplayFast.packedGroup 6 0xe9c23082e10af20f041e183c70d6a1afc4168c2101130224675482d8d9e425c562882d0e2d0b862bb881305c134ee3288d9498432a64817882d8ca2187a3dbc08b03910b8623082e1074e30844168089882e40bc18884932416022c044822f0f6e3f02416cc2108c20b8403f89f5056a40bc328865f0d1620b433b87231d8e2a540ca852f0b8a17242d381c901be4632610ca9713fa022c94381c894f706540e442e194f633ac31f8a9713fa2aec328808b0e464a441704577902642bc69d85772156308441a89cc98430ac42308d570e4a308467589c89aaf0ac42308ceb13922e142c98d57035e03541f183c706b942ae2bb8813215e34ec15890ab24523f841588461243542ae2308813056242bc69d8577215548a651c8bab24522fa290dcceb243618fc5f3925d8ca2189a610c59314a706bc89a86ab0b09188e6af89d68aef204c8578d3b0c463f84158846124e215dc6108a5313de2f446188593035e078420b85850222137c2834a5399d6190431f89e50bae177c3288593035e294c61752558422053a610c577102649c48578d3b1fc20ac4230925d106a30844f0926d1cae49ec4f34c2188c20ac4675927124c6495469e858d18414976230925d106a265a92ec63f0c8233ac32885d7132649ac2c981af14a718a435985848aef204c2bb9271215e34ec158846124ba294c92f52718e3a48c423f802d1cbf397c166525f94c22f449148c30a4631c744504a5388c20ac4675812524be49c490d92310a5a0eac0e6808b14a549c66758b04a4bf295c89b8bc8a4bb497454d8ceb0c7e190493586510bae460a914c2531a47022c171457788c2204c15890af1a7629ec36d922b038605443118d23024a34dc2968c210b1a15dc2bc9241149a49c42908c1b04a6022c35a87731c45308629682b10dee118469485812452148435286d90e161c8c60d8e57184148a692087230e161a942904d2388c20ac453d8fe10dee2a6c6758abb0b1a33ac31f8641157649ac32885d70e46348c31450af805200ac9144a7ba51a29ec54dc9ff158e2a6c833c41720bb022c2494d3ba456058423f8a7f1f7929ee946925e93b3014405348138dee417469d881313b232942bc83c120ce4a7c53d83daa0cf0314069847f0042029c85749d9a0ba34ec4ec881314f64a7c94e928320ce2742941d05d13b2204c53d8a6b252e4a0c5c552979a764a7c94e90678d9e419c3715291865a1a32941d29707ce0d84196929106f5487e1a882faa0cf14b483349d9a0ba34ec4098a7b253e27642c692831d8e1ab40da90f893b3204c53d89d8a0cf419c29083db243d276694c89d8a53f031c06a834508fe0bf401080a6a53b1b042c083c2a5370934301529986a247b294bc3c3077a06541e381c907ca020c19682fc93b3204c82e8d3b08c24a5c4ec8c1b13b62ef455f9295882e49d24ecc9d9183e4a545e049d9a532275c69e852d1cae49e44ec5299a53204941c0837d049a0d8417f83c301060654687529995764a5454a5297a52e357c5a152979026417469d84611abe4a5c4f29295138d4a5e94b8b99252a2e0294bd297024a071c0e6819501060f0417e83c71fed4a5e5658a9f252b105c249904d049a020c17f5291849a0bea54cca971532498632e902ea3870eac296911c914700ac948481390264732450c4c50d15204e82e82c724c2470c40982b10e0649fc94288a111464a42450c4612436228494851c38e3a4732409d1c31686204c8e6528d824a4302409d05d24c2470c409928ca527357c4ed5291a20217fc301840b04f200ba91dc24d06f5204e163870324fe34ec69481950b02204c36786e30a5a440491d8520a51f049494381c6a51b2b5436786c72506362c55f528b855e4a2665b8300a50f065469452858bc218042ff827908063ef423f52838e46163489a51c3a3864982940c4c50d21470e15884610c82175c8e1527f89ee06dc2c2526194f6498293ec7250d2949ee296927989de2da2937c08306012b3672b8acca4d72b1c90d8ac4a4c30ac423084ef24c249ac675926f238a2fda937c6cf0dc61b84296862d0a421b645f7526b97d2486c5f386410c7e1b642eb86970ca214848c1852d0dc62fb2930c4ef24c20b14158905d1a7611849358ceb24de14b429085230d6a1a9436b8c63077e15e489a872324e2105c93a89ef24ef14bc4ed5275824a49ce86d8506a4e32f442978bbca4df4714936cceb24da105c28481251a7a27ba936cbd124ca2712935c4ef24c20b14158905d1a761184935852d0a42148c35a86a50dae1b6463183bf0af244d4391926d186214bc60d526da4c6486c0928c2f21823062935d1c524d349a4618926513c149a6320869d0a0614142078125101a498c933c54d08a949960928d36a4c749544eb526188c20ac453a925f8c7e190467586510bae177c8f58ac4a4bb2b2c6758ad4a48f1154026845c9a771bdc2c981af0b0a3b1c35584f708120b1c69d913508fe1c8c06480d31f7a02740f08137044d485e2628674a3db09b417d5067a42e419a82bd05d20ae034c242840900b647b490bc1fb03fe46c68d883c2a3db034c242840920cf0ef41e086b503f214aa82bc05b20ba419c82b83c10f860f6c1a2868ea0af016c82e9067037600ac1ba848520ae0ef2833c6f70e4a0d4c17d82fd11a2126417b84850d5a00ac1e183bd03f6)))) (q (q (ReplayFast.packedGroup 6 0x118409088ef102649c41d589c6902749844e1475d8112198415a86450c861c243809291024a11846ab8bc30d9e2ee2330c0890eba204c44d83a708c2095620b902f19d619849058493091e09547e080df1085226e3ae8813252a0222409c2b50c8e1914502475d856a191c3218a0c8d270d64347408981120ad4322864308c229a48578a70811320d415a864708c20e9c3218645130227f404489f48c470d6c34a42e18a5e2af215ac2e11026227417085910dee329431182b5106a27244e886cf0dc218b44e5927b0dc50ad617082b5102622721f2c6030c02110c6a942b58c460b842c886f7056a329439185d50a5a11841f28d3d105a2fb215ac2e10b221bdc652846110260b8431182b50d2611843ae859108c2226c58b498b86b20fd244dc89b04a640bc8268651081e486c347489b970a20be39292568ebb28d451c8d3b14391a4e230881305c2188c2c882b508ea20bc5548aa513162a1215acff7162e0ad493c852d03861644349875d17da094c826840f23851d7636786e11aae19dc1f183e707960f3419683310d1e1944817918711362f7431985a50eba430a93cc52d146a28e4817865d24f228da15ac4870cee0ad41f2cd3d17ed0ad694f86931a7a2fb44548be519d640bc2e282b50cbe17242d38713231a0cc41f2529f9a7a28f27fbcaa9154a2a8c817865d154e49ec32885c50e263fdc3475119a2321a52894d1290d29188e311881305c222762c88435113a17fc30181af253b1afc3b9529b849a18023bdc5530ef54a3e296877a8757154c1d552878a0a1424350840f25360dfa44ec4350956427444e5253886a470e255909d08bd32f6068821e93171c948c986ab205e161432892868c47188c65e82e10b22204c8e19253106a265c4c489ef04a61c744c5840f18be486e255832d01060b928e1c623197a11848e1921b08c24a3c41652938a5a3f9a947c71d135d470e41a89a68c4732f417085910c46470c3918d870ba9495e1ac8c5ea38720d49494623997a0b842c884610c461c8c529882d134d188e23086232386486e92b89fea38734f429789a48c4720d43114cbd85c2204c65e91c324364a3a948c25324714a3e092859124a646b437b8ca514c1494e37b8ca51861486e2c881251a6e14b4929928d1659470e40982e1197a118494791c319d60ac409285912435470e09284611672355c8e18b32a51f204c1708cbd08c24a3c4168591024a4a44931529787020df4350869b0a0e17c437052919ad634da947c1250e46498c8d6928d1415498e0928d370a5e2ca265eca75197a498c5385287836a0d2c346526388c220b265ec7230e4a1c7465e8a66968f0d6c5a34cbd88c232f4675902f0562498c0ca8a79250e29bc29787130b894a1e4f990ab83920b641f24cbd959631366af8aba8aef094c62642e18aee27fc17089a305c2204c23090ab14722eac0458cbd02c211fc2628a9917ee124c207913e997b204c17090ab14722eac0458aa908c22fa412982e509260cb4207913f197a2fda89fc6cf251d42ae170857710261184855816108fe1314914913f1aae2ea404588a114f6498a89fcd57146d42ae170881308c24a4485592969a7734ec81750ab88c2355c9438b1304a640bc328913f011642aa89fcba9175e460c918913ea50f118451a928714794a5e552928715594a463678a0715fe022c249840f251f1b8c2968454a4ef022c1298b75a05e0b944c7c651065a1a3a4c2d02f0ca219745538493081e1a3c313829908b10b862bb89ff10260b844c78985138a26244c389e102c211fc26292291532279c4f786d1098a2a644f788a10e4649dc371498784a6105c4c389ef131717dc34e85d90a06279c29683aa930f17e431685f713ce1a7493d8502930b15dc4ff82e108c226140b0847f098a48a454c89871aae27aa4c3c46111421c8c3678d5716e92616409857713fe0b844c78461130a261c230898b215e269a4c5c461138e2704918902f1aae11fc32889c30816460a4c3c461130e262c943c71d105926164ff898524e242bc6ab8d3d24f6277a938c9c104a648768d68d3d0a0241324c2c9ff130e34f4297882d0e4626124c7c4611302265c4c7816108fe13149148d571329263e2308997131e264c857c41719d6124c16d920a93ff164c90e42e190260b844ff90af02c211fc4508703251d42be40982e113fe118485751378e3a066a857c12514972844525808b0926105c59a4a4ba35a2f124ffc46113fe42bc54d42e18aee204c170913702c211fc2628a99245211845258bbb24e22f32941c35925012f366ab8a5c9777355c5e64a4b898a48a45258bbb24e3022c68781951142498e3818ec6977711846ab88a10e464a345dd5229a34a189c148868e949711846ab88a10e4604949468381149609348d2513785c215dc409913697872f248e18bc2a26f049423092290e06498c8d69137160949b604592871a1d2ee692f8125251a0e041298bb8a4c720b4506525f9ad61b8a914c1252437494476342e190260b8485789f2a1db1c0c34550af88c229a40458493081e17fc3019141049a42ae876868e9aaf177c32e863a85c311841708703184329c4416d02f0af3194434542e185c2204c37b84610af240bc328882d082e124c0458a0115331c74345482d953e2a6438e86d50c4e134c14b868c8af3329456542e18aee) (q (ReplayFast.packedGroup 6 0x20b65db90af148d1c363868dbb141642bc581470d9abe2ec48578a3e84ab0954514454d8d6a187a27ed13f1385016e044805b09fa1bdc4fd405b8112016c27e871d0d8a1534230882d11de1c32372d14f0aa6148227ec6e5011213f439188a2914322844cb48d1982a275436788a18b32497a27ec0890a9a016c37288a109c21c8c27e8ad513de16642ea82110a5a2daa27ec0890e461b3c27e859724bd228660a89d50422496a372c05b01121b944688161090611844eb8d9d0d9e228437148d188c223444eb89871b7630a452686cf1566094c3718501149736cc1bd49d7982a357c5ff49d393a636ec89f8c2893a744fc60a482d93b636ec4ea405b80b6153404486f7136a27ec41649b582c248c4242482d8e3a1b14230870d11de20b44eb8dbb13a523be37b8f8c8e1b1c74386463f8b460cf202dc63f00b61c8c04488a3914613145b048a396aa121466e802101d239748a580a50d5a0f0c4da83be8c7f016c391808909fa42942628cdd0146415a27ec7231f5e120202dc08909fa016c0b08485098a36540b08485098a48a406980d508c218fc2308d5f1496355c5fe48a18a5a10d422a433d8cba0cf202dc4fd01122d5402d8483005a228a02dd05701122db402d80a304ca0bfa44ecdbb16611c36450848089fb022423088ef09fa13845ba89c30bb640bc67582b10ad633943868195113a1a8a5bac4e10d9e36ec59485db252e2ee469e44fd964e1b3c5ba85db252e34f427e8bb98d460de6280837920992dd66af8bfa91df2dd45eb84e10d9e36ec55d85db0c821a8c158836111dd2dd65578d5f15712ad61298f7895132ac454990af13f1292e672819513eb0f6c1ae46e581121b9484384808dcb415c02d86e4914b048469b46e586a2440a2a6c0890a9a058424284c51b2a058424280d30192070c4508723044915364fa854d01121b944524a1d9b762c8a372ca1d024a070c2308a890dca292a50ec1c308c22ad454d86e5130f36ec55f48a5838615342308089114a27d450e898724621214016802b004209f40a89231090a100c1fb8125166a2d3e5088a8584a63a7474d8e991d3e12cc031841d06fe0d9c1b286390f722e724fdd23113f612024c3c12508c2261c5308c31182a419c270925917a22d3c6144987824a11844c38a8495132acc46849879512261c559d1ad148a36ec5264a8991a2261e69b8723130d2a160e18a7b8902120c06a80d3005a00ac16682b4943b118455a8a9b1b762afc3918597191927d604481c320ae120c24080d501a61314419854d13ea42245a149f58112070c82b8483080644fa468cc071b76306a421c19507811b962cb88432326035406988d10d5a0fb41ae83bd037600a4166454d81121184372854d02c212142629231114248a4391863f9aae30946dd8c108a9b1b940e1863f20ae153409280890dee11844fa87230b2e175429689fb105a412460549fb8b2e32924fac12508c227d44168461138648c4242840b1aae27ec32883550c7527ee8c18c051b7630624fac1250e3a270c67582b113c2094c1bf836124a20f0a4f0ca471b7629424e1cc1f1b76302a372c1c30c7e415c2a6812501124a5c37284c5090a00840b0926319ba270607480a48dcb02242a681250c7e070c82b92970dca058424288a10e064a1c2969252932314b422e46e58dca1a2a4c3c5971ad51b9639192628c7f0224240848301aa1314016802b0c7e0b346ca80d301aa070c15a463f8112120c201840b0056120426280d301aa15340e1846110660ad415889870dca4a0419682e70b1642246758bc91732302c31f84e11f161c4c1f046e588c21c8c38e86e519d6070c5e48c0b215249024c3c1c30902131441984830056034c06a82b516c20ac423086e50db60ac467581c324d214bc9204843890a008466e821d0149198635286a90c3d15e688c92168a9b02242bc866108c2210c2a6902f0ca21a2c391871d158636ec55c484388c2058424284c5246248a46ab8ad08cc3118424186610e4a0584610466183861204241802b01a6035423088430902120c0b09231159515e623085790e4a20b433049818b2e1752477d227078522761b083c28af3070c04484610cc2227482b8ceb205e19442bc898511de2a1c6dd868b0e462a22477c68b0e46260447749858d6a1afc30f498185620f0c1de8195078e42aa477c9f91b7627ea2bcd02f1aae2acc6dd8abd0e4615e244ec1c311371184240848301aa034c015884399d60ac415ac1bb0569198604484610cc215340b08485098a228491487231aae2acc6dd8abc8a9b070c55884e11b762aec2cb87230baa14b42a6880d0a09198624184030816102423085ff1aae2b1436c83ab9a0a34f215ac3db0781022604482b50c8a190c3238709106a0eac3308bab139a28e40458be904a60b8c1588a7b1d8d198641a80890cc2268a409c6510d1d19861d582b50112190c2308b130cc2094c409864515fd204e0458b748cc3191c50343ab856a191c3228835011227dc54889910116190c5528aa90c8a2a44230898481130ad432286430c8e118441a8089075627844cb8989130e27121d5c6450c86191c38483ab153604948d68a1087572f14563926d14a902262308661075642bc15a8643106a269c1d580890cc21d76045812503990eae3308089056a20d43ae86430c8a270412983811382) (ReplayFast.packedGroup 6 0x175424084830aae0354069802d00560084204840313622ee428a81cf13e9022615a8a7b132e228c241840300b6022456a855908a9022653d82b5132e228c24180890902102c26286db23d6152a53dc9971146120c20482b500b629ec1738b4294f7228c53d899709021314241840308122d3c02d4a7b932e228c2418021005a0ad402d808904fa29ec542456395620b9c2b14ab185ce30a2542c48109061024596802d01aa0b3406480210152100c1fb84c50ac648c438488338ab2143a2b1cc1514c230c45e882530ac6168c4198eec94f7228c4cb8483005a1204201840900561314069805b14f61c945b681bb16ba1ad468289e102221454384868a94f7228c4cb805b16da29ea4c3c64519491c360e381111b791a4e32391348d232ef44ed894b149918fe0e389aa8abb1b648fe42b58c7e016c15a855d09061024173455d96aa1c7436486450b3623bc9188485005a00ac0108409080626c42ae850e8c7f016c27482e705691536129904c85cf15145ab42b580b61b2437b899716aa0ad42ca87230baa155c54d848109060354069802d00560084204840317722dd44d842b5932e228c241840b090213143498461056a355c8f58ad0856b265c34988a30906100c20584090902131402d84610a9a0ad4386859d0a2a2fec17382b123d633ac32085df185d0b9e323835101a603541ed82fd03aa0f0215ac99711461204262854d0e1a120c01580d301aa1a4c23082b505620b9c67592491792307c56385a315090b9e4cb88a3090213142a6870d01a6120c01580d5056a191c201840b0812016c230858b049a0b9c34887030a2a04448938ac68a9b265c451869300b6153424184090b3a0224240840b098a118431f91eb130d28a614c8626930f261c2ed86e516d62f3444dc25311f118fe8f5889a8a9b265c4518693090600ac24080d303760224016840b098a11842a6889b130e2eec3728bcd24ee18fc4f549879aae304244dcd57185d1a4e4cb88a30902131434989971146120c20184090902034c06a805b0d921bdc4c389971146120c010802d16aa016c514889b0b3a2a5e2a18b6694532f5c54b89971146120c201840b004200b45aa805b145216745b3852d17f62ac46d58aba97f7191c2ff4a29932e2a5c4518481090600ac5eb80d301aa0ad43238483080600ac0168a29250a29c2514c2b108c228a49354bd7932e228c2418021005600b424080d516aa016c1668bd70b3a361c5b34bd781a6035415a4bc3832a0d72220c59b088115362a68b5c8883027c22084aa825b166c096802f080612ac0ea851496bb0f0c7eb83be952f265c02d8a9716b92ee62ca8217043626c254bcbb1090600b4201840900422d545dc859d152e2d9a5dccbb10902120c0168403081200840158b550e4a2ee43849282977326c428a81850a1d2ec636486450b36464a4c3c5950e46261c5bac515039e1c2c32389f496bb265c451805b16ba2db624184030812167454c4b6b8d42442a5aec4830806102424084c500b629ec5a7c64721da2a6254dc59b0c8a1b2454d4ab395660f02566c59b09ce2a62563c2b515670ac43204a9b8e4644d254cc50f152f14542968a89822227824c3c0d30b2a261a542c69d1f1528a6158864708c22d7247cc37f11f217da4fec5e513f7098430049e1a3521b8a4ebc6d11a3127562f282650c01274e28a840f2099270e36c86c2932f016c274858f111e49fc2a18996936b1b3437149978a1e36a402b8fe90291261e39180c923ae17524a5c08b0926072c47cc40f02221452468ca97011627f2451cc2d00b51b966ab8c2482c3131434740ad80aa1452044c64302c1016e02d8b1701121b940568645136a02b4372805b08c2228c328902f1625228e3228a98815b022445180890902035437280d309060f6c01680ad059a0ef435a84fc815b1c7405648a3890213143494833891a3942386c64710651b9604486e50e1a228c32185e1245217fc262842f0909228e02d84611aae2c52386c64302c2120a372c05b0dca2c6c230870d205e194469e852d11431a3c313829908b920b61e383c08e1b395c58a46e580b62c4a2a5cac7159a2b5227ec4090dc909562cf8ffa815b191c7d7405b8112016c3228483081213f42a5805b0e02022432284810e1213f432380d5090600b416680210c8609f420183f70056034c05680b708c2095441685d50a5a22843868151056a086c47c8b4e8e1b070c108870d11a1228669e8c30905b2b543678a9b11410956416808900b61c2432380ad0c86191427e848101aa120c01682cd004209f4201840907ee00ac06980b708c2261c45183a7056a070c108814f03c2065412a90af150a0484672894a84ab339412a49878112016c38087090c8e02b4321864509fa12042ea852d01aa120c01682cd004200ac26280d308c2261c10b81bb06ba0fb43474987856a08440a781e1032a339469e8c0a905b1184044805b0c8e1914240848301aa00b4166870909fa02b432184090056034c41688a3842e086c0dd8165236120b6010802b056a2a24108870d829e489c0f0456384a63bac7738ee91d9e17e41888fb10cca1cac3df44fd8112016c32284830902131427e840301a6032434984550ac6089a27ec08900b61914241840308c2274c230808900b6191c32186450906100c27e870d105a27846dd90af1781))) (q (ReplayFast.packedGroup 6 0x17b4502824f032a2fbc1d58f78849f2124426852f19ca0fec21087af0c26093c7bc4bbb97de1b6431285211fc239aa26fcb2d1606138469e852d1efe06547c585a108ce355c26f8b2b0c861b6460286c10a412eae32191a4975316848c348838c86180a2b5c8830ad62b1c5168b16910715ac563888317561b3c2d18715067a19545d48bad237e190c21e842b177646922b5cac71621123e233848f0926170416d908f0ad534ee3c086a69a0b2fdc5168bae98c71384540917b0a0a065420781110b172fbc3b98b5d0b16007c3848c26979b2f045e68c031efe30a2613c1e101d202a2610c4e11efd306e37186990a0530165f787730c012ffe139860297fb17942f18ab093f710bc4fd423d97de19242ff8601085e08f455849fba2ba27ec5584ad38c922b4c5f78dce95a719245fd8ad31b9d2fee2cf8649013e4612043cc99010d2b4e0d581a7035e17942f18fbd15a62ac25f7c6bf0bca2d725f4c3bf07820dcc5ab4bd9819a0f6a5ebc14f15992f3e5fb909717e52f3660184e117c92f160328069055929fe53f8b5697872a641de424b804a092c16480d696af2d5c5584bbd84c20f925ddc26115612ee64188ab096eb177c329863c96db189430f828d0ce12b4e2de91bc953b2a7455b8a2d15a52dae032845896af03341664b4f955e2a547bf8abe959b2a140fa83be958f10e441c4abb95320efa558ca99005e2a6e0d58b5c95330dcc1ba802e8173120405c852a950b0784074822694f70c641664a5f963a3dfc5814a4d880611fa516c4670d21287636386f706e61794361483989ce167441c49e788ce34024edc4671619273686d856c938b177c32e8f95201126f634c83c70c7a15b4421c2b11085265e2338d5693130d841bd469d8caa119c7c382e70c760ac41e3869d078206547bf494ba47617ba419c5ff253a180a416c4671ace0ac41de83c705cd1cf6273883286ff0344096c20306b9021e41a8087025a016c1bf84610d222c3a386c649247d18fe363864911dd0dfe2308be306fe19545ea846109022e9406a863b05ce1a741e38bc31efd0dfe5f18649220a48fc5ef412d80b6021c31f888f0b3a11843488b250caa04b431d84830bae1a7c20484030a2a04441d5837e8d23168c6a6910b032a1a7434c86410e32196e158882c8c7f016c447808708c2137e5978b1d0caa359c173863b05620f1c34e83c1032a15c2173c6550c761a5c38b40879422016c04382e709be2c5c31f8b41166a094c41e89ab024a0dfc350850524f62cea31fc08705ce137c58b863f08c2287231fca4d13b64a4460d44e586fe0b8c04190ca89bf20d4230808705ce2cb450e805b17ea28e45f48253106a11845ec85a309ca15ac26f869d0d3217d438a86d90a4219e429685c289a30efc1e1832318c50b9e26882e70806103c043805b08c21c34241873d0c7e2d042308691024a26cc32d473d949a276c82e8bbc8e1b10d417344d185ce100c21a883509050eae12685ee85cf0b9c043805b08c20eac59684d10c7e2d046af865b88c2196c39e870d09de471239ed17113dd196e32d8125039a28440458b088e1b29842488bd08cb726244de89ef138a0ccc26686850ca2195c92589e68c7f2fd451c8bab139a1246266808b0921134604382e70756164458b84d11a52065431f454b86661a12268c12513550eae02d82e7010e0eac2408483019213140158021014a0544268913f129513465f08c27149a276c5de8125011638bc6878e351c7238f471884d10cb61cf21d5cb2d08c20eac2a589970e1a2fda4f6c6d1167526c612688e58bc217ba173c83500b6021c173913f11ca1204262894b88c20eac4a589978e1a49624a5cbf724961392472c2e70d8e1bdc324859f0e161184472872124b22fda472c7290e1b153c22a44e597b213945f7454b8c920f5c69e862f0a5e455a1d5d22d17e90b9e2308be117fe1384672819505ce44fc61486d70a4214b42a98505024225aa173c6bd0d8210243b984830c92162a0e3c6f7005e0dcc8fe4087810e223c2c784e90b0a065402d846105ce152c0e3840f08661a441d587610e1a2f42348c9c50ec227b22a5c2e7010e223c2c784e90b0a06542308c2922561a420e3c087111e163c274858505ce065428a850f0222071c2a5456385ba0e022a5c54513dd0b9e02d8087111e163c2748585032a118417392431532103c21983ab0ec22f142a58a2c87572f3c52f894b13d90b9e21c80870b1e13a454c408780b60eac04382e70902120c06a80c9098a00b401083f70812100c13e82cd0152158a173c4330b36016c1d58087132e139c28a88e5022211841738a611862094c5b5837e932f0eac4cb4087810e10fc451c4030905021e23089971146120424180d5095a00b4204808711cb0b9c60a4087859a26c4173808689cb168c8af408794c223945e884cd0b46442c6a684911e461a642728087011631c438c49b185ce30ea451c9971362228c60a49b18b3626c428a811108c2436c88549b18c92372a4cbcc291147139c17343ab91462b34240848301aa034c016802b08120b3454c859d03760f0c35a83aa9147100c2198482825b192421f84e70bfe166c21f85150c922d5435f85e508162d74242810101a604b40dd45598a5a27822a5c25320790ad632485fe81130934172405b80b61b244cb8b55011216543918a9b0d26) (q (ReplayFast.packedGroup 6 0x130c23f8021184e05de0a785530a4e05dc2254119958e20d44a581af17de164c36386f70dae0e8427785b90d8616241ba84d2810f009c1b681af0ee648441e18323057a0fac41a837f07b5009e04386db0232009c2cf84350c9222ac1338027804e021c36d81190a96162c44388af118a119c6ab91891185152e0138b1d004e2b1c04386db02320db4367854b17c21b8c31fc533075625aa2a5c027010e1b6c08c836d158e152c5d2882d17c5152e01380870db604641b6854b07561b3c1b686e30a6620b44a6454b89c21b3c5df8f8b0dc616846108ab10a5a06545dd4027810e1b6c08c80270b3e10d432488ab004e099e31f80870db604641b690070e51009e0438ac7004e357c58b4027958e021c36d811906da137c133858b004a009c5ab8765078e2d4c6af889484cf2b1c04386db0232099c372836d0caa357c5188ba3099a152c8038b828dcb357c5ed4267958e099c04343ab872e377a133cd5f0b4623741d58bac810f099c5968ad304ce021c08c88e70b16099c04388e702320db426f8bfd182a168c5638bf717a230ec26686e517420e544be85310b851b965e88c3b099a29842a586510cae47ac61b40879486021c53a4267810e099c3728aaf1486300a372cad304ce1b9408c8bb7148e22ec42a858b182d21561b68655099a152c8038b928dcb021c5218a930dca44dc55b46e58caa13348b889f90a962a1a133c08710aa1b945fd826713f60462133c6490c7e10d439085ff0bca178c1338bb88dcb215437281191782232c2c5836d105a30aa372cac7010e290c55184e10dc90e561ca8dde90ab2b4c42a48ab89422d542c548918a62171242acac710aa04644488baf1156119c680858b17f1224642a81190b46138453f8a450b163e2c4484a7f90aa276e4ed8d00948b13847c58bd290ab021c5638a43148a44dc42a4a4589c2168c7c58a6894870db4522458b86da137c5fe86430b1645e4521860094bf130c2404a4587323422521c1ab2229281613885ee93f7232c1b68649180a06ac26f8bfd0bfe18042178f9093db40dc3dc485595222a84554846718190f962d181951fdd099e3248a7f06da1d941e181fb0356099c42a83e484cf099c4194855804a20ce0178b57019a0f6c3b244df828209ec1c744d388fe00840a78c26810f0ddc5029171010d0eae5168bda849f309c044c05303c1021e4a58ac7010e164c0d7883517de0dfc404808917ae1b0435a83750b12130c127847f0e02008420184d31fce063c4198c26810f021c4a58ac7148a21541d585e10daa27b426f8b250caa2bc440fca0917b22c0226fca5f032a27ea1d5c855148a021c4a5881f09be0eac3608b21067a16848e244df8d22168c233833d160d0eae1d584df138a303c5c78a4297b313342a5481f8c922fec40f81a7086a35642ff8a7f0d7e2ff45ec83bc94bf1a44540846715fd2916043894b158e44dc52f86d50bc2291458b8a81164529160ca8a4513f7168c4fd87011fce14b42e249ed92961b542f0864917f627b252fd13714be29166098b9123a2291252fc5a314bd207e324881e97af0f0c6e183be979b0ccc3414bbd803e00a45eb4a5f9682457c59d484d887a17ba419d02d0bdd021e4198087165a297c5de88350b422cbc32a87150e361a5c1e3884c977b2ef4581869d16392ef652f8b2e976b0cc419782c0956330045df89971845297e5f7864313f7301430083612475215689b894a9067252c043823c903f20cc044842f019603341ed8be8847b2024044c6491066110c11e408792962b1c0d780870e4218fc5968089032a2c7439086d7103e4a4c42a4087835e06544a58ac7010e2cb40448b1d09c2297a42ac4e11efe1414090894c81132f545d2869d226e2f8a043c1af12961bdc324859f194a021c5978b1d17f60654672846115e6167c42a8a0b17fa0ccc04449ed93f64442044c649094e18040418088810f021c563889917f6167c32481ab094210bc5de8ab09297281453c894b158e046456989ed140a20d42d08bb50a5e17125dacaa911ba2aaa4a5cad3023227b45028ac112962afa502cad3023227b441a85a1140a2cc45a28b0d099a171a4a5c94b10692e3e19984cd0caa1a124f6c1af0b2627b25a7c4c308fd281608c8ad3106a16845024a9d878e3fe2502c1af0b263fe41e383c1077e1b041b0858924560df40888c2693db2fbc3219179180a10f421586c106e60dd47de847f0b1126c62d08cb89297168446e484d87822126158863c82330464536811910922b545698a9f08ce1a44561484995a604645638a6f14ea2124297884d0d7e168c8bd840f22f2237454e484d958e2b4c08c8c63109328b454846e5957e20c454a8b4f0d3a0654560858b8c86093e602883306e60dd4880411995a604641278b268ad70a2c312424f849e15ac5a1852d09c221245638bc1179a119c7c581950dca16845dd456b849e45ec207856b0b1621268548b0c8b172f04233869d0dca46fc615456ba2f630a45e892590b4637aa127cac71a0a2f9208cc119163a093c2978d310a0614142078121125a1b8c36686d1164217842a885ef0c4a0a5422d44df938a2e3a1d5c9c51769093e5638b0e824f14cc452411995a615ac26f852f09c245ec207850502220464093824f075606545f7858b06c2252a1d5c52f09c23dfc3718f79136227b2127c40f0a5e) (ReplayFast.packedGroup 6 0x25542ce8feb09ce27e44c5852d0a6a143c4838963081e15324fcc4e51156092c53649559156092c520898b0a6a14bc1078954931734f452049198e4a262a455ca4109ca246450989f90b3a282427388aa93f327e46af8a3093f3287c2978b0e923329042728a1313f229245508feb123129262978a1e942706bc5098834948b1674455491993f2246429a8a1e9157094c4554a4395aa28b46168a9e94830f94273859d010e139453c88ab1473094c50a48ab87020dec088869f11561452509c5bb17ad139650983e51abe1392419ca3904be09bc4194a3989d634642884a13828a274e2ce89869363139c4e949878a8635ba49fc25f04de00ba3a5c5e70c49197e3b981cf071513961f28d3d0a6a24fa20ec3db06560c9c31343e587ca1056043802716710f960438b3107ca021c50a424b835e0f0c3b98b5d1fc206bc1e18249077e0f4c41a85b90426092a1f2c3e5082a0d8426989b0882b28e41f2808709ca2d0c04381c31362261c20a82b108d62c9a20ac253209a107420a85db19d618f46db82df0caa197c06e808f0e961d543a6873108da135c7d649b1810e29e2272cb43035e0f0c15883bf078e164c53c84e519d61a6c23089b10e31261e516920b04a62ae245dc3bf03ea2f5a1f2c08707ca2cc2421c64509550dfe0d78bd706fe20d21f2c087142a021c5a18a3910860db445d8cf907ca1dca45dc0871472210c4c3836d14260db467c824d0d961bdc9058bb71482305c45d86cb0caa27ec3158a59182228fe27885e71385284e1c9838a930f0db451f4843810e28e44c38b43164e176c42186510cba2a0459f81950db2284a4c3c36d035e164c90883c317ae0f1c158837f0b0e1184675898694831c9434e4a3f835e1dcc7e84a39810e2c6a515d0b509a90eae1d58960944b18c44fd4a1f956a29b22fac6e30d2e17d2509c36d0d9622541e186bd1fc218824fdd0c50d060b5c42a498787c62e824a3c36d0d9622541e186bd1fc218924a2c231060a441a49fc3ab1255239e826850107011cf61ad868e8dcb30549058bb68d3b191447741778426035a043c177010e009c594417782ee021c596417791ce1b940bb8087004e24fc34e8a3f1456119c817856d0caa1c74527469d8b3a1cf4207856d0e3a41341298aaf152a1a74560493f8dae24fc51f8a2b149228cc34e917b149e14b47f9493f96222c0c905846904a62aba372d171010e282c043859f0dca1bdc4c38b2e8dcb239c2cf808715e61b94462c655114f2314817486580522a6a372c25314dd05de0d788350b7216ec40481770e421b92043d171010d207e129883c8e6715146b746e58426035c1e883c1233a0e7c1fa469186ea2d72303c05515b5071e2cf8986810f009c0bb81c7010e181c3488b05145a2cd2348ca41180e2ecc5c791371811181e5cb8b7d145a2e32043c1c7010e181c3488a2d226e2d02348d1371615181e0bb80870b9344dc592456d8dae4002234c467215d021e0e3817711ce021c23489bd142229d41298f7505622624235c5a3077a0f0c1e381950e321a642b6446982ee071c47380871646195440f408788d2168c33b89bd010e171a234cb7b17222a1c50f8253209a482c0cd840f17061c0c39e439b899a17220e3c0270dee167c4c381c7166e071c0138af50736474452a439b804e05dc0e38af5073619548e88469185a28d2234c5a31eee210a1cdd1d11481071e37b859f130e1b5c2438177127e2c941cd81c70aa63fac2348b411fd62c6450985db03861a44421808108d618dc540819514ee219412984e5209a0b7c171836706ca10741988733011d11a637b8987151a2e7c5128b8904a6176c42186910c6e11847f382e3209a1c04041840f0951071e0bb859f0dee261c49f8b250b46071c4bd85c50a6230b45fa41c782ee167c37b8987127e2c941cd86070b4620240e3846911222442234c4f90bb61a44421863715020654372836109ca29da0e3c6f70b3e261c0e38c2d1475071e2d186d70dee167c4c384870d8a1a440408469067a229c27385450e7a35bc0998143081e10b482681c704a62b3a453c8a707c60f2c1e685c707ce0cc48c64607928e2a345cf8a2504a64134207873d21662e221cdc6f70b3e261c303839b06da05dc49f8b2516322a040ca8acd022242fc49b493f927e28444de8944927f474449f49bd8b46176c32a871b137a1c524a2c177128a28224a6c531024244724a2c8e7127e167c0bb8b230caa40bc462825314d924fe36b88af1406239c0bb893f129a27ec54590b3128927ee0bb88e7127e25342ed8655108525ae2a7844a9087168c38d8a810c7a0f1c421494d985a2bba49fc93f150e094c6168b83129704841c048e78dae153c1cc844a8747154c36b83a2918b118419982e50106413420784a2915f154c1d1c3a3089522ae20785f6910f195442a44e584a613920bbc6c5035e164c44386d7106a13bc2dc8589112a11fc1b683750042100c613873d02ed221e2c981af0d8a1b5c41a84ef0b76337c4048477112a2a644fa8887204d225637b908d16b9221e09b809f03c121562ed863c8dcb2ef45ae458b803e00a40a7454b88ce40ba269c25306f50e8609091ac84cf3fac51c423d84a6482a08cc29f08b1021e5cf84cd16fd009e01381af010e252c11e8087004e252c0d78593158e20d41bf811917ae1b0435a83750b12)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35d247cc71b201230442d18c2491cf028c87448dd8a5e2b7246cc6d3167d23161e48aea875f0f241d748ab8206041436148998192034c113420d841a44ca0c2c1e1205a06140f0488f8b26160a432c1090a4d20fe1e488be906713dc2c2469d84060f6a32fc3d1188515362cc912e8a07197c1c443e5804e085c1f2448f873e0ff21f2c3950a5a009c2cc848f0e46191434e85d50d5a08241f28bd703a2129c66e84731f75123e1ca852d004e15342818395004e123c108883e891f140c1ca80270422123c4198b16891f14b4447848f10c9223e36086b506ea229a247c533091e24da432c865004e08240b285230b42237458c483f907e14cc8988910907f44c451d48338a6644c44bd45038a0620cc50a8b43004e166453c825315fa23145a2454d9b8e1532419c0270e3e4a3c1ca4503872a14b4013836d11ce0e2c455838e872b16cc1ca8503111e009c2cc86c1113214445448833111e0e5444c883e914f149c6298520907f009c2cc86c10a1e14440a18429104e2a62416c62d0c622b3a2a6c5990866400c28b84eb0a9a1c040ed84aa8a9b16642ea81db1f76128a281c833072a1b2401385991132140c391869d111e1b0435a83730a22143c09d8143081e3f9c13e83a51db6236441f8b671e8e15742a68a6104a62b522a6c46715721534523455d835e1622281c833114e22641ca86c9004e16645a18c2d218e139c7f58503028604cc28783a50aba1ad41b980b904fa3d1c76d883f08ce2c9a2aec40f16861bdc4168b27209a236441f82530aba119c86a902e905b2b5c55c882d153d239e10481cf17ad229e44c80270e3e223c35a8fe6911f009c1ca888f1137073c8634899872a1504013488f804e08245eb483f945e094c54f4833872a413c0134831863a0f6a1cacd3d0729134e49f8388882b13c48a4840c872b134c1ca8415004e1ab4391869d06da20c458d883f1686223c523823d176d105626983950d5a009c2cc86f7082a193c385883316362c9c447d17b082e2c3241fca9f15aa28042348ab89067009c36085cf1ac910560138217004e140c1b685991636105459384e10a0a048441948358e021282419c211127110565478ad515ae280455c84e1082920c61b683750d82009c2cc81af1aca16242d8847f004249546134395804e1c7c35a83948a0716bc41a44d389a616cc281482194c6094c56b45b3842e009a281cb1b004e140c2d9481d881e194e2a48454882b195420a45b394262c9a281c4e10a92140c2afc40f08a9134e7d9802687cb19140138723035e0f940128b5c882b229c28185f113f50f962cc81af14a60efc1e182150b6216cc80b43958abe3f9a125c62b0ca627ea043c59d0a21009e043802704962ca21bfc5df0c79092e1258087004e0dfc7f58d3d0a6a24c21bfc24b010e009c69e83798a5e2c4a133c53512ad092e20a8087810e2cb4133837f0b3a092c1b0837886ff099c1ca808714160dfc5884267810e092c1b68a6e810f092c043826706c20dec1298a1084cf021c125836d14e902e652f80b8810f021c125826706ea0dcc35a86c11a7a167429691670a22143c0a18429005d099e04382671a7a14bc503426784ce092c1b084d284cf092c1b680871a7a14bc535408784ce0f9412583610d82021c418426784960db40438267157220741f285db10422a7c2338d5715a218ec328898490432ec44de8ad684cf0f942ce824b06da0dcc1b086c1010e223c0d785890b72099c0a188330b3a20fc4108a96907f176c44d48338b3a20fc54b481d87ca092c1b086c1010e2074418ca390b3a176c47c481d84960f9440e836d010e290c55c481d9fd6223c0d785bb204e27d2133c59d0a2a078424b8e448497092c1338a0a86f3150c91e8d6e84cf0de42738a4504cd18fe36c86c30ad7179c8fd44e58c8a10cc250437984962cb41ca837907ca099c1258b1106fe083c40e437f84a6239a1bcc24b04ce0f941bf83950d9e176c2728b1d09c21a8c1bc929689cb092c588446b8bd215aa1cacd3d07c9099e125863f10620e542ce86c904ce219437b84e50a5a139c6b7850f02861574235463f872a05141c5839304ce0e540a286cf071e1dcc0d3859d10ca20ca1cac24b072a2afc5f082670c7e34f23ffc1af077d0e5612583951546099c27283ab8a5a14cc7f4891a872b099c12588650dee13941d5839507261ffc1c4481d946614cc48443ab89ca099c12588650dee0eac1c48ddf0fff093486286cb0c5a226429987ff103a25a244cc6cb11322f7c40eca3f127d0eae133824b09ca0eac40e838f0a5a22ae150845c903b14b41eb813902221594316881d144624ba40ecbdf0db2251c0d3881d2346148c873861e87571394133824b1156059c09c838f0ee606bc1d548ab94262f54299896089cb34f4133446b9cae2af2133c24b010e2b0c125808707ca30a40a2838f049a16744d8424b9482092c235898b0a6a14bc45585a309ca099c48748ab9482262c297853508d6092c2d184e511563fac50348ab920a30b4516890289cb1b3c1298719078e0efc1bd81951ff9123e32a8a2488d72904272898b0a6a14bc247846b14e9123e4fb8feb11fd11ae2ed8a41131614d4296824b09ca11ac2ce8feb09ce143c616840f122e123c2fb446b9482262c297824b09ca1b3c2d1846b1fc20cf438a925d154d092e52088ab0496) (ReplayFast.packedGroup 6 0x14b436382670a663b346bc8ed112de3b8e31789729d9b14cc29789690c5a259a133c52d0d8e1b247668d791daa18b41338bdc9dab2f7c29a89589d3f3b54565862b15ad25a6297853312d12b0e36386c50d923b6c36286cb1daa3e2456149d18d8e1b1436486cb101a3b4474f88fd13372744090899a9da33b34318862d1da125b6297853312d93b6e5f68bf90c562fca76ac6c70d8a39b4090897f0c5625d2768c53312ed2f5676386a90d4a1aac30f86250a4e14841948201098e2f52767c24d20493b3636386c91d9a2f9e317863117cd3b3636386c917e32fac3168bf08c471bfc38286229d8f1a9435580670a4d3b0e2968fe89d3f1b1436486cb1d3e18ac5fc812515ad3a7e36286c90d962fcc0928ad093d727ac31589f09af31c1c37f87051af13a76557868a9af335e46774e9b8d4a1bfc38286ab01923a667da85209d0304844bf4e6d8d8a1b2c4bc812115a12dee0218b7a8ad303942b44e6b8726246263ec6c918f915ee204857b0909398e455802e9cbb0b1c1e14e5184da192c3004e4f81da0882557c4c7155d3936321868a9c8b0a9c1548079074929060fe8a409c3b0d941be4e0d81c219fc67c4deb805a009400f8bc293bf18c44ef4dcf8d921bd42c7870a9b9716342cc81ba97a316745e840e7808e039a6e3d0c70b2a15046e1c0570a1d370632a863c9583192c5604dbd898e34c26d9c6490c05367608081050b0936562ce85149b171b64235874b005d35d625f8e809ad7036c0384d598b36145a6a9cd531e163d8c30a8f689aa7354c784860b1e19354e308860d1ec934c619586709a5700a40a44d1f864e0aa268cc565098615f219cd1390671342e1ff84b708a1342603f807d1c8115a618585689a0b01fc18282d7203d33e6182833e99c31cbc3aa4cdd99ba184477185f11ea5337676685f11e0932e607681f3044d2a160f98a84979701245e54c638092053a629c60d22aa1e5c39d86329887338422880110f3f005c3cf4c2388062d3a60acd0b23bd304e38082fa981f191c17d4c0d873a2462604c5b10ba9301e070916500e13016194866c9807346422d4c01895e135a5eacbd501ad2ff64c88d3c97f7016413e496b8dae25aa5fac28d07b92fbe2ca87231a3d2fa603c8ace8beb18c42fa4be18d7a16142c4840b169d2f6e37a8593194928ce261847c92131b0435a8524920b28cc484852f12092f6651e8a510a62244a519c5350a6628ca3edc5ad034241843ed4bd581da11725e8cf7b0a1d2efe1588ade977b13cc2934bbba2260e7c8d04bb981ca12cc80f4bb38dea45d25d8c05914452eb632391928f5b0c1c909435d877e1ab4477864d06b91e3662287ad0f191a9e1fd80450d4d2e960ea81ba974712248f74b9f897a2e725cdc4b117392e5e25b8b9387fe11225c8c107163d2e3e01a901097130fbc385415d83da05725bdc3f90a02107a4dac58f23fd216603486269013093415542298dae216411488c3101221ac29a852f10a23fac3fd4809936a202443547a5897e08b43d248679cae2002425c867099a212a4ebc615230d217e21c917890b32dec36c885f13ae033c065854320a616f458084391cae21624ebc9d711862dec5c486cd00ce0194011801b1722083c0a88b8f03252e466c587fc971f1b346c5839d0ff92e264618b7b0d9a3e3a5bdc6d710d5275e36b886b0d9a3462465c54322cd230e032845d1012232c5bd89d711852dee40488cb239246f42d08b7a97073f7c0384b7f814e0c025bdc0690c4e2d9e328918696af190c21c911096ab080c439919307b92d4e2588e4c96970c2c706455d8b261572272c59b09c92d06325906c964b080c5cd4b0b81ba34aa529c58d14a520ce2c9883293ab192c4ea4b018b1e370250fc6f7143d2b6e06d9082894b017c8d344a3894a1c2425147a58c2a1e948a94ad580fa410a569c04b1fe123fe47f80268ac7158c1f34acf8aa21172566c35104d20aba560c26d23492afe2ff89fd22012af61b8838a956f1384558c11d0a092abe18f9076955344a43454aa19d6238740b48ec2953703440698670952f12e42b3917c86930d24334868e8887190c2218bfe81cf039c05444318bc610c42ff400581ba0012447c593111d2a5630e86c295270f24492488f911e162465481fd01ad2a360fa83d89517256c3108a898cd20b4a470c0c711c12a1e0f881c094ff015c0a74a55805e06ac55d498b89e2103213dc27b1315294e2d78d2891ff1bdc47f4a4f8db24262524c6430c012916814868e948716f464c8a4184060efa51fc1ab0262078251dca3b1e1e39b416d8ed4947728ec16b82dd1cc528ee72782d91da10ec61e483b0827304e41134833835a20ca51cc03f169528c61b6838a945b07e40838164944b0ae44314a23880600ba4b1c9631401287e01680290dea070481f80d31427429c03648d991b21c62508c6bf0d62468c6ef838b0a420804098816493f70cac33a49f988ee12824fac59309ee06b44fa89f7969e16224fac593111e161423f81ad1f7926f60d48584936300dc667498b9f22251c4c548c5918a2bf24c5c131071525ee7958edb05ae3c5a4b1ca8305722b524b0c6010d7e178c2f2838f12ab04c4017494786de0dc4017491b86520a3a48bc1f7150924461e48718921f44341c7836f005d241e57c865d15ed240e2ce8f7b005e04cc28848ff8b32)) (q (ReplayFast.packedGroup 6 0x57406b901f05a6389c19d9026a03f0c0c011830d005600740148c7518e62a642798a95851e1dfe30d8a94861b0c0c011802902ba389418a8307061a38f47148e270efe0b3469286708eff38941898e2d060605741ee83151c7a13147198e3107fe131c71c830d1c4e0c4c71680bf01e60e9c1dc8e2119fa1dfc85e901ea0af18243b48e30a08712d418b90c29fe70c7c38844a5894a11220aece3502ba12cc0fb8e3882bb38d47fb90431fe638940f1815d03e207d46fd8e21236638b27fbc0e31fed410e3048ff31c4a034c0688e3b0c1a19d471e503f848e0b4a7f9c1e30fda07c40fb81f51bf6388471c8e2d00fa38ac14b82931c52388c0708309006e3fcc71a500b81c23fde3f68dfa9c1f0c2c7074ff3896645da3bcc779223e113a7efce291c6f0a5c7154e0f8cf60cfa629c0e322ed300614c8fd71c511fb60ae872b853638aa0aece3118a638dc3f68e3908a638bc3958e251c7603b430883f9097a11443df90bd20621f3483f8e27064a057470f822b098a38d47198ff31c520a0e072867f180105767128e3b0c22314c71b84531c5e0fe43f68e39097a11443df90310f7a3f0c141801302b91cae39584531c6e314e71d8e351fbe38c2395ce3b1c4a38f4707872b18a5383e71d867b1fed314e7118e0f18a52e8e1fd8ba2998319f4660433b867603b46fd433b9c76036401b80710e8e03c43d48e29060a0b5c19d867f1c6932c60f681e91c3e3884658900b1bf540f682c82871c6240de304844ea04f38ac1498e228e2301943884ffd80fe0c3c8614fcb8fa23f2a3f6c06501da114c0fb8e2f1c6238d41fc84b11c763ff426380d706060c941948e270fda389280fc4512023184471d500b9c52039401b80710e7e41647da8e3d098a2e5c719500781da40e46fd9001806e3fee07180709fbf03b403284b100c63fec00883ff1c663ff47ef84c520021844712832901ae078c0fb81f51c7238b42e0911b1fed4006258844e9ff73fec7fece3d0b4e3fda7fdc4b108923f7e076806509621efc85e90310f9a3fec7f98e291fbe13627fdd0bd0f9a12c42638e390b8213647fbce291fe70a8c71544d981ca13627efc5c11c7207dc06b8303064a0ca47138e25046218441e74fd78b4e38ea7e6c4bf089d15ee261857a9f5f01fc8d74b4b88a21e9e00b91528e570a8471546659f5e38aa2d3c7a71696182c185867d01ca12c40318fcd08a21efc85e86f30e561f3431986350cca136c67b85a721853f3633e830b01ca182c25880630022113c3df90bd0de61f34861863509b6169e1e685a71ff11e9e30584b10f4e42f42274fb59c520c2c0728d751c4a26c64d88fb1852638aa4d8ce3b0c1626c47114faf850205ec0838e2103ce38b41f58fd51f713e6e8a98e3091e723c4479852f11f93e5602a814a97bb14cc29a8bdc86cf191c1a883669f2323145728e5715c72bd41e48ae295cb2bdc1e48ae49f1b19b41574bd9918a23765ec83c911ba3caa5eccaef0a5e2bca47cd00b11f12e2e5c589bf024a2a3a482c90517b126f62c989bc9f13167c2504a49805a091452484469f0f0fe47d84f77a40e30ba7bacdf71b9a18546a34ee780b2111a6e8c04f02a1352e02986c70d92100c7734c01891230020d1c6c70d92007c0d14d399a7218343088dd09a73352c3058d389ed342d426b4f659f9a12947b1c01508913d4e1e181fb0779265647b89cb02422652549ca93124d3d1e5378a0b04a62ca2795c3c915c13c8e0fb8226871b24fc1c64f1789ce270a787c359055d3c2e34f81110bee103c6c74f0984e22eaa782c43922221c2463349e182362782776c5351a793b1e2aa92089d5310e46334e958c8a1a2a708c2db05b23a52701c24d05f138060b48ea89bfb38047088dfd05ae380a708c2d905b63842761c29b0c49385635a92149c1f388c2f88e2e9c03380470782dd1c293a0627783e888971b5c2254ca58c8e32922a3c12f02be151c0c94d79886612aa5efcbd5058e2f0a5eac02f036e2aea564c2ff01d6029a1b3c26905f5045e1b3811706f92b1636286c90d962b5c7408bf895872454495812511d9274637f87050d2920b631689768c2f20b4562862f1591094607180e11af5047e08f89d11d861404128812107ae185a48ecb5f172d185e362852d0d8e25d45ea910f12f1094629686c70d8a1b2c1288acb17aa443c56842518d9614b436385331dda247208fc9d10d8a1b24365811f07ae2ab208fcec313a214b436286c9023e3c144af411f823e14d4561411f8a5a3b1c08f86c90d8a2f945ea8bdf0d8e395c5ee411f9d861b24495852d17aa35e4784811f0226274436386c50d9222b45f68bf90a6e2fcc45487d30c2e184c128883c8c2f17642f985d907f2185a784c9d107ad3c165ea905b12b13bb636586c512462f5472b891e9dd712c4774cf9b172d3b9e24b844699b7037c5cb848b19b53b4614782a481131c1c36386c9080615f4223857f01113a7e0f591d49d37038c8964e9993ba04945f24e6d8dfe1c1476386a50d563a624e8c52d1d8e1b1c36286cb1d862f5413389d11d363a7c7364e9b8d8e1b143648eda93a3274437f870522312b0e36286c9163527462968ec717aa099c4e88ac30a5a188c74d80d317aa1bfc3828aa89d9b1a9435581f703e6149274dcec71d36035a4e8c52d1d8e1c1c37f8d7913a234742da8c8c84cf) (q (ReplayFast.packedGroup 6 0x3c4416d8ed680270b7416c8ed2801f014c51140038006043c0788e29060a389c1838e25017e003c81e873e801f043c0788e2900060c1c7129007204d000e8338003021e3f64715400d86da0e3a001c10f000603c47144003821e03643f68dfb00ba057470f8e2d03d6000c8619045210a0034712827f0026450a006c15d1c3e38b40f587ed1bf6017408780d900061d4c39f800d1c5e003c01880371c4608e408780c701861fb46fd810b051e18245118e330f3238c2007c15d1c3e38b40f587ed1bf6017408780d900061d4c39f810c8007043c061810b00fe02040078e271c66000c711823b176238bc006873f20c609fc7d88e24801b043c3f68dfb007240e2001c00d02ba387c71680031c4a48143c98fc32285000e08790390fda37ec03f8e270022000c06c828700e21cfc82c9056821b1fb46fd810d021d057e11c8fca82bb043c0788e311c52057c712830702ba1cfc82c906320220f3c00b844c82bb1fb46fd810f01b2042c0ae816502ce01ca0afc10b075238aa087c10f1c6100e601c8ffa821f38d40af810f1c4a0c1c3f68dfb201612c48088738862b15d40dd410f821e0ca471e815f1c6a3f5c718410f9c6a01a40af815d1c76035c18a8e310b4e043c14743159c7638c430484ad0fda37ec0af867f201605742d38e3d098a38cc8cf87bf217a447c3d487cd0e92136403985bf02ce089c1ef8e0d0682389c16a8fe082bf38a471d815f062a184471843158fda37ec18a80690e5638947188e2b053a388c116803700e21cfc82c9063079e02fc227431582be0c8471e87ed1bf60c543958e31097e1ce2190c7ed1bf6057418f8e3501ae3fdc25684c5098e38c47198e39233e020485e8cd9006e388c1488e2502ba381c716830f87da0f6a186c4c51fe50b0e25887ea821f0cb471e84c51c66131c71c83ff0102018c7fb84ad047209047118e27060a32c482a410d81b201c2085ce31064238c40868e250046043c71e810b1c722abc71487ed1bf640443d6410f9c620434712872b061a0cea086c7ed1bf6043418d83291c7a38c47da8e34821b0c3c710810f021a00a463a8c7305862a5471e42c39c6a0b0c6fd89b11c610b0e6008e3082170eb4712810b1c3e07b4718830d1c6e38a4715900b05360a4c6fd8e23006e01c43a482c322ee447c304918a875b1cac0858e1f03da38c4186901118850c3e18783ad1c510c3e1878e3d0046057418f872b09820c3c71e810b1c3e079403e8e3100be0c3425684c5230238cc88f8b92875b402c718832107590c3e3958e31097e0c3c71286150216387c0f2807d00be0c343af91812062447c5a5430f80520c3c228900b1c52118e18d828e88a30c3c228810b1c3e079403e8e31061a118c71e8e2b053638ec6fd860b216d118e1878029123511467188029097e246c71e43ad8216387c03e81e501e60c34396430f9c620c3c190c4b11c690c3e39586090216387c0f2807d1c620c34715829b216e37ea161c30d050e389c03f917682bf38dc712410b9c62042c0af8e3d065238941928e2704620c341619011079d0b0e085815f1c7a0ca47128061020e38841958e2d064a389c1d6831f1c52402c18780d500fa0c34079802b0f1e4114830908d2185057e161878f0216057c714831b1c4a0c6471382311f350b0e0838e210216057c714831d1c5a0c6471383ad06363894118830f01aa0c34079802b21ae418416181a50c6e42220afc4511c4a1fb46fd805d020e388408583271c5a0c84713900b061e031c03e830d01e6057480f875f18e2057c3d481c308c60f7c10f4463a016383c71d4451a03e402c1878061020e388403e830d0f3d0c3e08580c7020e38841868023016607a40f38e391c5a30fc3f683271c7a37ec7128d751c61042e0858e3085831594242410b821638f4011815d0582035c1878e25061a036419dc7ed1aea37ea085c2c11fbe38b40858107005631cc4fd86710c1238c419d8e3320fe121466a857316a90cee011815d0582035c06c830f1c4a0c3425b87ed0e7237ea160ce31061e389439582c11c4e12b403081071c4201f4186833b1c7a131c2628e391c6607a4231433b846212b40838e21061a454c30a87971f5e447c0f484511c720ffc2618e3285831994256830f1c4a01840838e2100fa0c34160875f21861e0481890bd067638f471886150f4e11462568450867703cc01484c7098a38e419d8e329fbf041c710810901e600a41e3905b20ee1e047ef84c7098a420c71c4fdfa0ee1e0439581071c420f1c1878e25021200a484386091c623f7c0f3830d01e600ac1d68faf211b069425b90898aca121471950878cea416a841ce3319fa0eb47ef507f890a11fc2c88584a0ef1cac0838e2103ce0c3c712806100fa0c3416090679c6a12c4718505b8e56416a7efcfdf1c4d416e71e81071c42079c1878e2500c201f4186901f0f3f430c85e8e310c2a1e7c228501f897e38c27efc3bf05a50c3e718810b021200a414781071c420c34187872b9fee38d219dccfd074e0b4a187c72b1bf631cc63a877f1c7a12fc304807d0cca42da186c30d061e38f41858fde861f0c341818029051e0cec71884c51c660ffc2638e39061a02fc079802b003a008c63a8c730c1211443dc9061061e0e9c54c8cfd0efe043c710430f860600a40ae82d31c4e0c3c1ee8e2c86770c3418180230052) (ReplayFast.packedGroup 6 0x3fcc065839310ce0194011801b0186052c2a1845c8197054443540c38196030c033806508a215241104151904e219c0a888031ff10546413886710a23fcc3fc87fd0fee15641f88150904f209c00d802310ce052446f90c71ff1237e428801b0046219c0a487f70ab2237a803c3f90f493fe62a1822891bf3fcc033806507e2114246ac27d0555233e1388ff306b2237c46a88cf11bf18b431888de91ab3fcc1ac827111a921467fc8850978b1c946d74851904e21ac7f98065178a0e7422e87fb0a5a150c45288509ff33fcc034806507260ab2754cea9071d3fde7e18b529b4b163c6d24ff3a2d23fcc2a488c29fe7032c43380c30b7e089a754c6c10a29345e1348d1693af048493948cf8c5e233a395c0a30e55219e2a89168900716542aa91951d52219c4014151a0a6168403391a306ee13e486088c302a201a4011801b029e3aac75091c913ae200a3ffc36d0ffd3fc60a28d951fbf1b041c54151842205427edc06900ca0aaa7ecc5950ba93f5e3218f929efb13a47be4e39864638e250ec6c70dee28748504f6592b60be279cc6790cfe3ce2723ccb7213a165c0ab456992b60bea252c4b50ad100467b2801109491de603d80811c8d05663bc81589f97191c6774fc59ef614527dac41709293ec660f8c33186234046054faf827a144a7cdc6f50d8613de27b84f5005d3e3625a867d09b53db616c8e8e9e6b03c41f6835e92e707dc2ea482d8cf225cc416897e9c03380470b4f33898a11fa3e2c07d0f893c96060821902153c5e244863a9d7b017c0308ebc9cc701940248e62836706cc2dd8d289e2301342234a5d94c622fc52e48fb8b4e23ec0928920998312d46604e119c22000a746cf251d1a0b6479a4ed79eda19ec7994ed587aa2a645eb4ed394ba298c3158a5693f3109c4fc4ec19f8a1f9a74ec07f060a430a719ce3323762e5a253c7230b2e1a5425380eb1d2139be3258e6f13aa44020fec1fd0986401401590a69d23129c8b784a09c07155466585171a8a13b40a44ab78a622ada3c3c0831c05184e309878704b139e61a88dae9cdf39bc2ff41518036008c03281509cdf1ec413c860292bf257c4ce415182a2064a4cdc25d04d600ba473c3f911cd257e1e4899e9247139c0a948fd91fa266c08e811b155923f64af88fd024a248a532c3c914c9399e1b190d895d306f45744e53985614c45fc4c29984a0cf461442298452459a71ec26d110538ee1e490f29c731ad435686bb0d8240fa71bc6bf0d6a1aec360824712b64644310413d825e04f40174e358d923c5a604c58d181127d601489f487cb17b41f243958bda0e52002c1e7000938ce25b917c9bf7156c6fd4e318c9a49323f5c7250fd52ece3268bb28e5b1b643964bcb82ea2f2a6b5c0331ad532e60bc8cb88e971b643a54e2f898a41e26c9c5431b251efe0ed87be8377073c0dd4d0980f634226e3c4e71b8d38b60fc90209c571abc35b86250cd52b4e0328ad29487130c521488f89de223a46ccff911b138a602f91e693eb00744fa450386da140a3f0c01d0fc127e62c889f89c4f192c94c47378e6e4752712cf8d0559388e074915a9c4303a48f1431580aa3fc20ebc1fd0202075c18a4e1f8afe3eea4c0c723130131f63238c7c9c37009c477c64d11dd383639283591b5d382e36390ea9c1308ec8c84dfb827a10ec289477b8e3a1dea6ebc8190a4d373e2f091590c3e0ca44e74db38852143a6bac6d909ce148269dc64d226933860ca8a528f271b243c94b6796ce1a3a66ac64b069a47b21a9c72506a532f65508287077932c678d8e7905b23cba63acc731872197461d4c738caa195c61b4c438b7626f2600c08b05c917a62f482d297ff10d48bc43ad8cae0eb25d2ce9d0d292e4e2cd850e96ab03c41134b4b8a4e03fc4534abfa17a2e72550c327051d1a8e0fd83da89f713ec3514a958962135a509c03f083e338404749cf898e19c2344c4c713f51a1e34486870e15185630a85eb1fca007c0a449b7886a36ca4d8c01f0052052a4ccc0c7197915ae0a081310ad526561c3902c92b326544ac811d024a247a4acc95902362a9a4b4c0e90155246e2558591090a128a473c07d045e34ec62248b59ff612c48b9484d80aa01440f0483585722dd23f6c10511690e361cb8595027e144436084eb09da0e323f5c6471b9d06ee08081f103751efe07487ad809e029a3d3c7030e12438a3cfc6cb128e284c3614799898a1e0a340c4cd0d011e5e32287231f011e4e3918dd68ccb0504332478f8c8e09ac8ed4785957e27f43d8910117fd1d7e3928647136d1d5e4a3838e8ea317bc35f838e8e731784426472d8bce187a395c64d0601199613a800c8c2b00ac01081488b4f169c08e81211331169e4e7811b155515d65318a51099a28ba2b9c9691da915be26190748027004c7378e5305ae399a260c70107e912fe7608eaf02d2386a236c1f11c9d114655084511d2205bc705445182da05ac704435386a60fd2226c07b060a0b6480e43cf88ce15ba1d6c62b0d01057e034815e84ef0dc4098827687531ac43598d5486771d5c095432b84ea051c1c74321818609545d884a684ff1934013415d8e0620d2087c64d11cd043625981ef0ea5042e1958fda81b301942298902817f125c451409382022e92018c4b301be122c2b381a10f0a1e04049875108da002404740138026)))) (q (q (ReplayFast.packedGroup 6 0x46c4868b83182a24ac03c8dff1c0a0a4c6fe4469847a01a42348a0715fe2c5c69182b105722b741c0837b02360d844958b7d077911a61298a06847b08f4234898c92370e7487a4469847a29d403484688abf1a3c1e390de88d329a453889f3082e4174234846114da2fa464a891514de04744d9423d8abe01a44d089a7135608f44c1455f824a4994296855f24e501a66168069140e2c4c58b8a6b04a6176c69e86cf0a5a3e8458885f71f1e103c6a2892a80d301a448d898d134e26ac90e8982923701a448d840f180629d48268a709807246c034882f024a1b6c36c8be908d60e940a68bfb1d2d246e48d909d08b101a60348a0d13e6260c2f8927480d301a44c68253134d01a660d840f00d242743678c02983749d453a8a710bb61b3c2538f4718133e3c5f4891492371914255870318be3a543338459123601d414c802b118501a620785f100d2498c5384be38db24562476c98d114a23b24e4c64706a241b413689c9060125664ac82fa974f04440e64b8d87c62bd220ecf79049a2e3447241fb8eca1dcc0fd841c971b103c60d4b858e46317a5bec3590432197c5b1c6670d1d10be94482a8856b10bc15a4b599156052a51bc439146d291613884448ea317bc3a8850e946f155466585ef0ea313ac276875092db0484860493b92762d649278b62923f25b45f1853512b91d461398261005d180e2a48c95181211fa2ffc10514fd17be2f786030d7a3592222c5ef0ea2178c2f281468233046444144318a92117218ac01d088a247c21886c70bfe1af435b86b1062928d60998d949447150c2934a21859a0c647ff49cb8ff61ec42ff49418872156c4a049c9a2b603ac52249bb852a4562251c6430946246c25584c50e0639324c9c0a5205629124b3cb4f00b525664ec82fc928310c42ff86bd0bca288a48fc6030c0211143d8490b9fca22aa253cfaf0c8a259c25346758b2a1c8c2aa897316d624fc34789990ce923d65c289bb144225045be8533023a022c28284e1039633845c648d1901a053400188f511a2049c4e48a3501162e9a468c8d1132523d647a894f0116242a486d0fd01ce117a47bc62d12b223dc4e58aa70ac628da47bc62d1a6e14cc47b891f252224322bcc7231f5e19142bc84a6a01b044428449678ca244f24abc9670a5e255a805c429104d2d9e1f3832d16cd3fe632385590d293fce2ad8fe8988713bc6214fdb8e4a13043464f9b8cce3e6a7e5cfe30c4d3f1636486c30dfa1442737c43b08be012428b447b88f61a3a3bfc2c705f511ee23d89d10efd051e0a38e6e9f5f1c8c74a4dc39b8614427d0c723130319144a389808a2b1c24381868c862b0c5428a4f9b8cd2035a7bdc3511f953c96214802e9dab087406b4ecf898e0c7c06b4ea98852332a737c135005d362e1268f7893871fb44e14d658e12143a692c4f10c7d34761b68fd1072609bc3b98a3119e304040a54ce986da0e4c6ee4c3f84062f5a5efcecf0e552f567358bd183ea403411049238a82248a5e1c59d19d108a62cb8228976331f40134557881e04446c7438d8aae0e322b1c563039909d61cf851084c7145475484ed09d609d4131802e869f0d0c1a780d6974b1eb417c4b938cfa3d425b5c0c901a6087a5a6c5671c652d1e1828eee950f2a1c0f04abb83fe14aa542ca2d15091c46153871105552abe4d8838e919f0d5c4674a9981d602aa00dc01b1f89296600d921894ab006c7cd44f7803613da511c01b1f5d287600d8f2493ff006c50e431580360c524cdc01b133504f600d813c92c3006c737495580363b524a3c01b174924fe00d8b46871b006c1c6475780361d5a2b7c01b0add1fb600d87ec8c7f006c31f456b803615aa3cfc01b0f3d003e00d800e921f006c5d8410b8036042a0bbc01b02ed240e00d8bde91bf006c5ea47b180361ec246ac01b2141233e00d8b4c9197006c5e848c38036362a447c01b1785099e00d826690d7006c557478580361e12433c01b14a9083600d820c90b3006c447485180362582425c01b144509ee00d827a8cbf006c32f48278036240a403c01b128d201600d890e9007006c49f480180362a623fec01b15751fee00d91008ff3006c89247f78036405a2fac01b19e1156600d8d2489a7006c8e044bf80363472228c01b14b110b600d8c3e8697006c1a540d78036035a017c01b005d0e7e00d8f7a845319348514151832a0ac443140cf8c9a028c17f40cd882e48ca065c01b09a5030e00d89ff1aca0b1c27b40698c8a3e92033c1f1039e087a032c42d172500963df81db0292053408290028047006c0a0895480373fcc00d839f00363e847f9401b90a2019c0a88867004a45a4296801b1fe6008c0a78359019e0334338885900c9019e00d81511fe6219c0118025029e0e4c7ed40259fe6214403483f1004a0e441c58e1522d214b4032c86b119e445a012cff30186085c461806710a20fc45b5835900ca009421a80ca804b3fcc42883f1069a01a4032801b004a23520a8c0c30b3a319c7f981510726150c061821704510546219843910a23fcc1a6806900ca006c01288d510a23fcc061835900ce01940a282171186032e065884b097d032e43387fa8187219c06580c3100d032e7f980cb10a20d644338065018620140a8824d04e220044c885f482a33fcc065839310ce008c00d83911fa2052c35a88ca8187) (q (ReplayFast.packedGroup 6 0x3bcc79482911db10cc6497853316210b8e35f836f06e208f63fd91788327048c36380510c8623fc03486cf032634f446e871707c6241a0c9c0690d4504660918051086a35245ff85e30d62190c2cf87bb086a04640b0868f090a19445d484ce82470144171859d00d208f43918bef0aaa39bc4b982170b42048c44d8192847b014417180691a7a3fac11e42e380a201a436d8be910321c8c2cc82171a7a14b413385d512e6251c37d82e30b6a12fc49f868f13f60c941948765077a37ac72283a50d821ad41ba827d055a008456942e38b42048e36d812311b10ade69e813f8ae618b436e412395c602ae3168ae480a301a40288723015636bc3218b61155204fc81480d306b2087a055c05100d2048c05582b7071a19d215bcd3d00d201442bc8123015604fc15b862d11ea0f8c571836d0fe50ade58a8533227502ae091806900a202ac2aa8fe90ce902ae091806900a215e411280ab056e23443168d3d11ee2e1c2998942856f014409fc5611fd1048e02887231a7a14b41ac8cef0d1e1c243288ba90ba901460288d3d0a5a048c32184390ea225043d38222824734f4034822500a21f94091823d072e04fa091c7e500a230b403481230c5a2cd44d38a0d160a2e3442d885714e22bd46ab833d246e1edc1e68117097233f41f387811769048e4308b3314e62bdc5838b3b141e2cac42e89a907c6045c045825318020f341e582e3039a41341988b67056e048c20985a520a11f960348d3d0d4608f689d8535165618b45944225a0521cf2028c2251032190c3c289fd00a20dd43f2405180d234f402888190d220894321878506ea08f44e28b16847b14bc11e8a6f134a1d7450548199a7a01a41bcc6910c5a0de4594405180d234f4028852d044a1a4431686dd1a8a109c21b88010fe7271459a47e584e22d74080800c85c30b845534691965614bc58a44a3836e1a42112cd3d0db61f945ec83e3044901463228785136e10d401584a300a2264a3f2c0690e4a34f41ac86a30ae618b46d786dd97ba255a351c079073a18ce1ac82af055a19b419483271fb5064e5eb86c11d522002034c19300d2157e2ce8feb0a29155e0a28ff10716151e21d8429100d145636c854309ce2d2c4c3432f88ca09bc12f832e899f310c27788332299064e03481931a7a14b41a484bf0cce2282265c02b094f13c445344698fda2d2a172c6c106e2229a0c9c069004e0b940c9446587120e440a08806865f008c403838a85cb01a41098359040e3e6c34741ff840607fc2914219923207d41a483dc834b109c22c4193844a1b6c3678d3d17b20f844c7871680d301a47848349034a064c0348d3d0a5a267c1f183c712be08641b6832e832701a40d282e508ca34f429683e308d20db40c9832f872e0cba234c3c90a5a1b3c5f48a931b062b7436c84e71696431a232c2e5034a01a4232819308d20e5c1b68bef218e29045b58387127e2f5c10f8f7d08f631ba232c2e5034a1192234c549086211549238fa1053603f4461446595b22bd457c8a030bb60ae4253863d15da194404590e10d1d0b960d2806905ca0db40c983971a7a14b4197c6d908d62d7451690c91032148a172c465065e06940348d3d05ca0f8c54985351e55119619781a51a7a23741f1432f834a01a411282e515e63bb449342e5872e0cba112caf31abe2bba0c9c34905c904fe03c813f0ab6064c0f9822485cb0db415e82190d461dca10cc36d057a33ec1de41a580d20e4c735835903ea069412f826f04320b94234839f1f8e0884063807708c90b9673581f505c908661ac807904320ab41468b6301ad11c61b78aae88cb0f74156836d08f50b961a48d1d07b908f66af8b02834b0a9c15e8bf480d301a438691bf081e2eac12686090cee17b431987e30fca46d40d28a7514d22634414882513e6022c367849520ba300469180e508ce11942388305230e043438b41a580d2190c3c28bab049a46fc215843d034a1784812899d0db213cc4ff41a5847a182433b80690bda18cc3798bab237e103c3868b570c8609340d28cef065a48e45038c0115fd069691c8a0715fe213c58881a515de106c6008d230996133c1e6908a847b383403441a5940e3e5c57f4069834a2634034823d034a0b92197c0790db2139c2a38dfb1a9211ac79242e594d227cc04582e5174e431a172c6cf181229ba0d2c1a5047a269c4d5898304a62ad4296904d0aae0e020d2c2e500d2182433b85150c662c145068b3510b6215c57a87e50e761b3c08b808b20c20f9c91b83e303920cbc19883cd034a37cc8c0451585ca08f428a8a031a7a14b45b385a11ae9145611e82531ef20e041bd852d1e150b9611e846906b21b2403482e516522c1450686cf01161b8c776852d126224341ce90f50db2139c6448dfb0fe50b961ac82e50d9e1b8c28a83810236157c60689008a2b0d6412685151236240228ac5351e8e11a65f786d909ce16d41a4821d045631e2172c35904a60b9458486cf1a460ac4812837b15ce0d842af83bc85cb094c1ac904d081e0e047bc8111023614b436e8da905ca145c28a88130cce40bc233892d073a2872172c3591252157c606423d847a29ac11e82e51345106e1f18aee85cb08f4589823d00d218242348117140e2bfc5778b1710a6213c129808b1b6e0b947bc832f066241341c082b1056e0cb4296841b0826) (ReplayFast.packedGroup 6 0xade2a18d7483630e4c3658269069a33a46ee8e3705f50676202844682bf014469e8b190a6624da04bc09702be06743178a72833b025c0d8415f82be09ac0ce4273881e499a135c5e10d8e10c42a486d917c6194c23582950ff6469427986fb10ca1b0a0cec097033a057c139809700a21b3c5558be91b062482131c3150c5e277a04bc26304d618c4317809702be28dc59942738b2a2fa428a426b84c6057c0288097146e064a131c15f012e165428a8ff3012f025c131862f162a18bc09389330c5e057c93389a9081e49d2131c0511632014413186cf1b0624da131c15f24ce103c0288b1924ea26b204bc09702be014469e852d08621b644dd91a50e021c246e785d4830b09cc39c409784c618c45f4880d012e098c3188be9101a057c028852d08aa10c436c8185084e013403b846b005e13cc5b485270b6a16bc2db907b16da035c14686271a62379c69640979a6e014404b426380a226b40af805104c609ac213843717d234f429684310db201dc235802f09e62da429385b50b5e16dc83d810901ae0a3431390791a620f1449d8363219e2c62135c65302bd098e89f815f17d2061607e84310a921b642bc8f1082bf0614195862f14e6057c7828185065606763188a70830b057c195862f030a067461689a908722d041bc82b7160214b44f08932833b0614195863105c106160c2826b02bd06160af8c2d065618c459481850a5a057c19586310a6a2fa44a784cd1aea16842e3418582be0cac31889a713c218c47f9893082bf0cac317819d030a0cac0ce863102be1c34131415f865606740af8423033a0cac1e683ab1545108e537839b14d1098e6268aa4833b0cac3178263162a26a434888a5024a24cc0ce8508879b2b04296890d0db614bc29a8be317d2117448288f312920a6c73a426384c62fa4198c3310a5e14d4495426384c6268c5f488ec84c7098c20789e117d248bc495426384c6057e195863102bd09ae21c88e5049a09ac7bc432b80a20cac53b43798ab63512195c051165e0de429a832a86f301444d689e106572fa449b431593d218b44f142b793522cac5838a0f16760adc59042e382223692170c62f16650ade233849084d714b42f084e71aa9098e6c588e48363014453b419d881e352200cc0190e5e108a0c9cb370c5a2cf20c2c2e11a79057e5948b1314e24a344d341238d661af45b640c99d7e05b470b4097963218c4589405180a2025c06481230b3a0514131843b085209a4402412380a2025c09180c906a20d9c1e6815f09c904f621c88828193048c04b80510c8e1b6c1a8875f0d2a1a3c253870304d609741cf80c9074a04f40c2802b0266365406c8c0505590616028864706a21b6c091875f094e025c34a8703133605862148c66827b40a4381801b185a25640ce919101a61f0c01587fd0202261a091c097185a01441a880970d92191c3478123036204f4134836705c638dc68b8cb6827b01441a881230c8e1a54381875f012e1b6c09e82b68247025c2af805106a2025c323812304d20d9c1b6832b221a0c04163802f196e10a422c412380a20d4432386950e061d7c04b86db024604f6135825d073e032428a401b873e03240a4802f0852006a064c55b01921442091d28b1fe60e92064c55b1b6604f204bc0510246025c064810f06a2440c0afc68f02c20672064c0970246014446b8427021e1d7c05183510e561a3c0b0825d133603240d8409780a2057c04b81230c8e3dec09f819306f1057e028815f012e048c09f83670692256c16980291185057e0288123012e09a41b3813f0d961bdc1b6800d058e04662b589c2819300ac00e88671faa00ac00e8119035607d44aa409780a2048c32386db06a204fc26f8315018e031406480970c4601dc39e820d1ff21d7c18082fd074a1be438183db04ba0b4c156902910ce187422e802b08b206141dd815e89bf0d443238ac104da1d7c253431580a23dec1bc805106a2191c3af8123027e1b6c18a82b71a7a14b422e82950e96111c22a431580a20d4434786670692191c34a87030df227443af8123027e137c18a4579880a229a26fc12300a20d4434786670692035c09f81f701850c5624080d7034e137c5f486d903ea04641e0831505da061226fc6db1c8a187430d86db1c8a0a2c5f483a5055e235401584f1081a114c45344b98da22cca253ce4508270a1c17d413f813a1e3a091c12300ee2ff2091c12300a20d447bd813f0d1e199c1bcc3791a79048e028813f02450f361a88647079a0d9a09fcac11c622722091c0511ef62fa40918d3d0a5a04fc22a83490db2109c21b80d708d600bc0b18bbc856f15a4722412380a23dec09182b6879b0a1c134842e824701441a886471a7a14b436c812312b20f3435586b90d7a13c4545924711a90f3636c8b690a4e080452c868e862b129c4cd41b5836a0c542c386c114810c560da858885c715a415441b186a2191c18082fd04ba2a22091c01f04ba2dfa08cc02b003a223c3fe82c50362035a034c05b0b0d0146028812300d2190c2ce885f08720c5435e8a350f6101a609180510c8601a408c87230b322d8455484c71919046609180510c86046417184df032709c442841198326046409186c700a2190c47f80690d9e1b6c69e89050ae608943c289fd003a0b440548e0d07aa0e9446e87171ce23c4c30682d905b6))) (q (ReplayFast.packedGroup 6 0x1c0c0b0826f02961b2c1348271070a1de41428d9d0b421be428c8b590bae04043f685891f8e14b4015824d08fe15a422c840f0b8a17dc59445698e061c0484e845309550a163f68fc70f761c04381872102960a1437c85bd1c9e20a48dc8852850b0344062901503660a1433686d901de14aa142c52d02220ab422984ab043219cc1428bc70ad2014440c88f6850b14247a58b93114905861c9813502c20f320adcc43104a216205ac09704d209c40ad829108a21d2c1c9896b053e1b2c14281a507e619ac028864f18ea02d46fa47e1982230942d188f2850b025c0ad8451053e09c413486cb050a06941f9864f1be90c8602883210f3f2ce4388c62b0bf318c459f45699a7a0c82284d1170641056e04b829f02b61172190c9f117f2305c4bf8ab71855056e04b834705220e4c134827102b6200c3f081050432097c137879f0a9e14b414f8111049a0c84207845886430c8469e85091db50c8688b85090bf22fb210cc6d90c4e273c295415b812e0a7c137802b029610a422d809704de00ac2a1814a812f0e4c15e838906de025c1ac8e6b054e086455040978e220e4c1c88389057a056c15380970e560c842b4409787260a9c1c4836f012e216a0adc39307121ad487787110d960e4435d86bf06de237473183710d820af434b852d08a610341538461102a23b41478aa101a20ca4060886702ca056c29585a111f601445a18d5711e523ee009911718ea15d47b748ed8d6a1b04450c28d11b1206640c8467148e302c1258c1090332fdc61b80cd18611c4645083930712237436583910d761ad435f836f1cc620641a38299065a43bc1bc86c10d2e14b4229840d08c211cc3888c4311da01445a288f79f6218ac6128c111a0230da450c39311ba01d445048f5968640bc7d848dd87263c3c1c988dd055d23ce2e28c2491bb0e4c1a3838906e22374432447388e611e405c48eda22e31d43418b4491bb0d1c35a86c111b3049c4c248d591a21a0c1eb8c7491a32cbc48f8b190a6225fa452d11718ea1a0c58c9049182d22861c483910d2e150c61a489b80421afc35a86c1131614ac64c85bd0b2611dc613488fa22e31d47a84867898241c4255486587120aac1b7828e90bb0e4c157485b8fca0a3a42bc233157a059205cc0b90056120a429ca4f1a4a00ba428c8a300da417c80789d8909f41cc26048298f86389439387e4904b11e406b432189821efc19082f88f3f201c3cf45139fbe144a40cc2991c291ace359840c82db3bf40b68eba8c1b206430686111e85206677b860b1e05203617683c2900b00ac010814a8fe730d41c847e5818e034411047db806a00cc00147c3855a2a841fa47bb97a20fd23dbcf4d1e8a18dc78a41b183623dc479b867d1ed51e9e35f840c8f3f051c1c547938c9a47923c7c2b914791dfe06a90ba8ef30e241c580551f4d1d9636c82e50a4e0e241c584f31f291a8e63a86a2892312441c8475189d21bec20185888e731cac0678319207d1b7e395910311ae043c11d80590806243c4338833101d13ee27d86de8e1b00b41a8899b0c8e1dfa37dc4e913ee26d236dcfbb00b51b4646b884b021d1ae61848bb88d4f23ec2d3895c8d4719ac7a742258e4608942a48973043d1a5e35a82e484ef09dc4b046938dee2ec2348c0e51f19156e11c855a8bff142c2ff46758b263662317c31d1e69178e01589f4856b178c15a462380fa1de2190c3b71c71026604c83208c3b1bdc46a461b80ba2e0a226c03315b5037606e844c81b3013406c45e1861633022d2c59b1af115e60f487da8ad71af4508455b803e2922018c1e90061022626180888a5f020435344fd82de2e3a232c6d709f909ee13d84648a2b1c8c349449180ae30d204bcce9069a0e4c6ee82690d96025c24845118c8e1e4a152c28d06860a92276c14b005604046ce8c3f120513967a990f889bf0c0417f834305a5129e02b844689230abc71b8cb721ed11ee36c84e70a86229a234c2e1199510c67e3822101da11ec1564423884e10dc3cf441d8dea13bc31f43cd828e200c1c841858db211ac0c243c59d8611621cfc05107ad0cae2398b6c81970e4c36084ed09d6032a170c43b0852051c1cf8ec684d7014437041b19e723b5a0c9c59d0a86261c6338dc3026610a4400899b005e0b1c1e181d505f1057e14681279536273c8a640978c9a06c2028cbe900a218bc0c98097146e057c1358b1514e6049c499426b812e09ac0c9415f812e01440c9862f146e057c58a89711265025e028862f05c20cac04b8b15165629cc4b68932812f0cac04b819300a20b8438683c50662107487885a10db2133c1e68b23126a2c5c8598a74883b2bfc534896d12510f360c992230ca21b64170805106560f1404b833121e2168426786e30d2e18ec2338a6d083a2c3a1e2c331125e29bc4528b1086570b8419880510c5e064c0af8b2b04e226dc1cd8b0682bf057c0c942e183260b84563809685c30cac0c9cbe900a218c43178b331a7a24c4299853516260c54594418585ca0e4c7e8838b04de11a20afc37904e246941c786fb030a17843638be30516270a028cbe900a20b840af819305c22b1c0af41938abe064a1d5c5e713150de635f836f06e21fec50242e185c2025c0af832b88722912170c15f00a20b842ca851503250c562ca851485c3057c0288b2f126e064c29a85c50b42) (q (ReplayFast.packedGroup 6 0xac26286710cd6327454d8329017203f436a82bc81fb025c3948e2b233502e62cf849b02722a1a055c96b01563fa42a880ab812e032405c8bc30ca2058403a80ab02b609c407e8447080a0e7c4628145114d056e05c815a8157032405c80ab0ad6262c1974161817211720adc0c907220e2409886c10d6a229a093c31f06bd02e605580c9065e00b401580b91bba09a436086b50d7e10342298225054a2b3409340b98a5a025c05586510192155c27880b908a6103435f838b073e044446287170d321a6c2828160817313c404b83d5015601b405c802d0ca2089422c8407073e40a4462836f02b60e2c35a8f230a55056e36583850d860516366871681730084015852d012e0f54055806d01921b2c2f3839f118a155c278898b0c7e103c2298361028a058405c83851c020dbc75f40b9a01a0e42055c0c901560cbc2018d450aa202ae3659141098a032419780ab02b6025c05c86cd0ca20e7c462871682b700840168a55090102e62048403082a1b5c37a80b881571ad417280c9065e1ad4201809706f2153c289845900ee056c0558c43044d02ae7f883610ca20cac05588f886570f5479f832b15c5056e204834902b602e2289c4c5228219ac35a8b6c882b1b5c20a44fb8caa2fe2252cac905f512461cf88c507aa3b8416d8a1488e70e7c5b78c33173220fc6174463873e2ce21e6c39f18ea2314804818487272fc45fc432b918a2b9419586cf0bb213ec887432b95de0f2456e42bd8bce0caa112c2af08c60aaa0c2c39f167d03265f480c882c30e4c51e40c9879a03241b682bd146237741378512819312941fe80c9016a3772064c15f079a12940b08185012e0f542a484730eca0e7c11288c50e12032414f8cee830b12443f9807508b105861e6816104e2025c1ea84a50a9211cc3b28f91073e19ac0c240c981923cf20b0c3cd094a1fcc03a84710722025c2a481610eca26647cf8ed08a2733c43b945098c5625fa252c097044511ce34b877888d31b041b888a11c2910c62b9897881572b8c05588c4879b10c42a18469071604d412f83cd08521152234c3850a8e144a218c3890a861a5a211c39f16850e4e5fb909516b50dbe0f9885686af0e7c46242e1918a061663a8f4082c3025c3bc87e9070a0334157415f873e24e20a2c39f1526244c49e909512f9033606880c506bd032e5169121077d025e5f48393012e1c9c10e80cb06b22464677868f0e1210b464640cb8726025c06580b50715032e04b8217012e033412f80cb04d2347404b80cd04be032c1388393028a0ff4393829f07ea0f1c14a826f029600ac1349071043a18643bf810b02c2114c22387770c4e35f42d0815f153a0fd20b0c653012d057e3278a5c828b11742a480968197165417080cb2199033604b86cb1fa21b0435d86b50d7e0dbc234821716b201d442e86cb1fa21afc04b86c106de11a435a86bb042e2d6403a8347072615240c28864816b152434b4097872602d4518809706b224640a28bd4812f0e4c05a838b06e2025c134826f100e1ad43608a3104e2097c34b80cd02be1dfc0b0835720960594252889a86af1ad436082031575057e1c9809704be09a4138826f016a0e2c518880706e21a5c06686b521de14b435f83610d8209340af835701a203541a381650182226c2958423049e16840ca847300a22d14479883d1686295c8568b6e86af057c33590ef0a5a0a3c218835702b611cc028860d0fc111ce335888e886312941038213131611cc06b415f8c4a057c8f540cd8d6a1afc36080cd21de1f94093805123d61e7c5a240cd8d6a1afc3608bd101990c862d0871a82c3234c1939090819b43bc29687e5024e47ac1479117168a31d4341832d0182129491a898b08c223d42c285a10b8a30a205ac393016a24640fa8359012e09a41c2826f04be1fb40668027028b084c3bf810b0d1d033611087e5086201dc71240b5812e09a40b08027012e09bc12f87ed02c204c419080b51886059406681451bc6229c29186cd0b4206ce63a8714828b164c12f8023070a1b2c0a28c93213d051637a91490a32324c69440b5812e09bc12f87ed02c205140988321072602d46f188a70d9a033471f85a10d460a146398714819b05840a2809704e20c840d98d3c816b025c137826904be1fb40b08023028a0c8405a838504e20e4c3658d87019a2a84890877f0ad2483429586b10a1115a62a7845188c21142066c54f0a5a1fb40e1824d07ea130406086f9040e076c11985690d6214645a2866d1316109c0668819161919b663a866b0a5a11847d8866d0c561f82336cf73218a3762066c0cd07362edc6dd8bae819b2f945e08c1f019a30922b4c7d1229214ac25485a10b7a439c5a28c7511e603541478d530ad220645e345699e963d847478f67007e336a284c98b094b114c1564451963622745934321812e0584228813104be09bc0d8c7ed11861b640af872c82c3025c134816103623472142ce5312fd06ce36e8e570ae506c604b825f072604d41e684290a862c047e38fbf1c7d058604b826f04be02d41c2827104d20e4c3dd870302c2052c3bc82850eca06c40d985688363216c0a581010f761c847e383df105201dc110909d01a2078c83586731a120c8475e81b1120a235474684a51eda3c9a0d8c1b10a11193e63a8cb08ad3393c4144285816a0e4c3dd809704be) (ReplayFast.packedGroup 6 0x2fbc6778689098108962c787508433163c37d406589d601920fdc5951c05064e273819283af139c51141b1801a391204cc59f01310096027802481b310a406c4131805604c43ab41a58696197c1fa40c7809e031a0cec34d066905862638d7c818f12943d680c705a5056e3938602828f022c51e414183da1cda09fcb5108ce2d9209cc64319dd04665e48c0b08ce30c207ec23f190d03464268c2681971ec411e40c9865a49ba05cc4390bdd02d62fb904d0bb230da04bcbed0a62307a03ac02f0fda03fc292402d9c223a4a006c139012e00b41cc800d073e23141f1400d801a0db40168399073e2cfc4e28b42801b0db437b80b50d9601d405c8269027e050408c800c817301d405a8027017219a433384be80eb02d404b802d072e01d413483510c8e0d9c7bd8141001a0c04027868f06da03f437b86cb0db2214c3f685e70a56051c5208a59019613b47e44075816a0db437b802d072e025c06480b90cd2199c2728cfb1fc638d403a40b9812e0db4064862680eb00341b6847116ba02e4678893f00e902e606882cd1ea502d60168399073e2d1404b802d073202d40ad80b9012e00b41cc839f016a23145608135208228520adc39f118a058205ac39f005a0e6405c8271016a26dc0ad8c75073e2cfc80483c716862c343ff8997164d056e05c827104ee056a091c2b116e902d605c8271016a10e422240b5824602e4138800d06da00b41cb839908e2067465e843d016905061638140833b33c41df83c702c322fc0c240b5805a0e5c05c827108e200341b680970d9628147c986bd0d62192c05a88948273025c1cf802d07322bf2091c097005a02e4560836d019209c4472800d072e10e409140b9812e00b41cc80b9073e31d409c88c502c2402461c41618172025c1cf802d073231d409c83d5118a19ac23981850c563d7a09cc097005a0e6405c813902820ac41cf8c7516720e7c42a8b42828309a4006836d012e13941e180c7068606fc17c81d50f5904e61cf8b4508c60e7c63a839f167e18ac09c8bcd142904e65d0824b144d03f651684d0819729040eb8bd6817303f413486d908d6032c1c781390171032e36c802d072e11a205cc0fd04d2032c05c85490a8600b41cb880502820a5c14d895b1eca06fc027844708b105060168399012e1ca436c846b04d20e5c31286270d7a2a6c64e91910fd214ac10c90e706862ecc5d240b98db211ac01683970172132c34b838f02c2051c90040cb8db211ac07e8269012e00b41cb836d001a032c09c80b90a92088a09ac39f15f903f604b802d07320e7c09a88c501fa0a4c13783971186189c2798651153632743a1832116d104d601680fd07060a4c137825f012e1bdc36588531f9607ea07ec0fd026a0a2c146802d072e1b6409c838f0d820dc446c4139805a0e5c0a081310362008a09ac0fd1c2a04e41c740fd812e00b41cc80fd072e04d42a1852d073e23145a2815f1636067455889ae833b1a646e98b42826b00b41cb8697026901d603a82a8826b00b41cb838f026a0a2c14d81618db22d2c22d80570fd904d61c7802d072e05840ce813508f5067690080b882c30e3c04b802d072e0aa406687e9017103f607e815b812e0db4064800d027304c40a088c281fb025c1b680c9005a0e5c00681230a8603f2091c9b116ba02d66788075055229ec05a83bc81fb00b41cb836d001a032c05c40c9851a3f8427240b9a192148c8d191eb098e048a05acfd518ed00b636580c9005a166407e80b50a2a140a05ac02d01fa15247d0802d01fa03242cc87230a9217542d7821106de02d4138904f07fa025c1cf88c504de093405c838b08c6044409c8bcf0dca138422a840f0a0d04e62a48653033a432205cc26f04d2166436086b506e20e1405c8c2702722a1a05ac0c9005a0e2410880b481fb056c064802d07fa03f41b68a311bbe032c19784f10a92149c29186cd0b420e7c0d9415b805a0ff407e866b012e0e7c1ea82e0827302a406281c081fb032407e83891bbe0e2c12f826f026206c419740fd805a032410880b5005902e62d78f85099d00b6016836d0192377401340ab81aa2592016c0c9065e02e4016826906a20d9c4ad82a6805b02e4055896b005902ae2158fd6805b025c1ea80ab017200b416881610e5a0e7c39e8b3901fa103c201842721a204e459f85d90be617dc3058f571e3e39f431b82db14c104e61ea8f5f1eb62cfc307871681fb032404b80ab01720e7c2ab8b3907aa058401682d10e5a1cf41fb802102720694347829f053203f466e8b3e82730f5459c80a902b604e459f85d9161a105c78e85f71cf60934248415b9eaa4024903413997ee19745f940b9812e02ac05c816102720e7c1ea896b02b5058604b839f12d623120adcc751eb6121c0ad8f5d1c66159447c415b88ee23e20a2cbf70f1e2d6a09cc0ab0e5902e605c896b012e0f3205cc0b9080e02ac8f540b9819202e409c83890156056c2ab827112d605120adc5e70d66187a0a2c097073e31d446283d51eaa3ddc45f8b4482731b043d340b992d602e207ecf5f1eb23b943d28f068173025c05583cd081647aa055c0c9015602e407e864502723e2207ec0b90cd603f406480ab0273109c19740fd81920eac19740b98156032405c80fd038e1abc7fa40fd819202ac197839f08063fc423b84508173032404b832f08ee))))) (q (q (q (ReplayFast.packedGroup 6 0x59c0028ef5047e3aec2298e1302d23a842868261042e155a130c04b07e608fc75d8d3301e2059c0028ef508a6384c0b48ea104b63bcc0f5805f1caa037c69a82210386073c6fa8ec501f2098477f84b318e23bbc18c82eb0809098606f807b01e23bdc2588c711dde0c6452c856f1e063be418b90d32065096e18e830e847f395402581fb01be3bdc03181f302ce1fa4750803b145a3b140e2816501e600ac00e8029047e3bcc0f38c711dde0c643fe82ca847f0fb405585f481bb0c7c262822a815b03fc172404b9de2001477a8e5501be01ec0b380f11a6634d400682ad08a6013477e8f01054e19fc77b80630962012c75d816b1d4217fc11f8149029a00a4080877508723b1405681e505aa037480e8eef06120bbc77981f523c908fe0028ef508a63bf40b58ea11dee12c403181671e0219fc0068e551a6634d40e181cf1d8a079406e8eef047603640cc823f1e22121c3c48126847f07742fe85fb1ca21c2c1b585cf1c7d04e6113891f0c0a0a12025c0051dea0ab407881671de23c0433f82a708a63bf4026800d1a6634d40f9804b1d4208fc2fe85fb04c2394421c89cb020e04e412d82270c0a2f14468425b886a1664613413982ce088409c85a6847f07cc0028ef5055a03c40b38ef709623bc4780867f054e013472a80df047e088410f85bf07be13643e787a919f20d0477782d504f908fe69a8d3302ce001477a800d055a0a9c02581c31caa001477a8ef101e2059c1568f010cfe3bdc2588ea10076049c24382a708a6336c77c84031dce1dd46b7412781be3da4047404b809a114c07f8fcf029e38fc11f80d8800b3954002804b065a384c02e848d007e037c0b381fb00721f543a0874914b616fc872873114721d9c26b81c305aa19dc8bf862f03c63bcc7fe880905bd012e0028e131de23954278848d0e9e1f343b38b0b0f360b5416c8ecb09d63c0a002ce55000a012c7658f010be23bdc246803f07f20bb421040059caa123406f8f01000a3c0c20687cd217a3e1c77b40059e0200140fd8e55053e3b2c0938ec500d612344358eff04b61ecc8f78ba307ee396477c425b891a037c3a787cd147213540e285c102e107ee25a84b31e0621ac77f412781e207c40fd84ad096a0d3c49f88cf024e3c0a0fdc1f11e0217c4246803f01be059c0fd8525147216fc3a7917f0eb21ecc0e791ef084a3a8400b812104b507ee0f8800d081e059c07881c3044216fc0fd84d523ea1f3475087b3023a1092002cf01001a3954246803f081e037c0b380f11de20a9c33f80051d8a07c414184d70f96439451c809103860b5416c8221043e3bbc0fd872704fa47d46d786a71d410a0e2588ef6800b19fc24680df02ce03c420c82830f36137426b8ef91e0616fc25684b302163bfc779856f0fca0c940e180051ddd1066246803f01be1f343e587b321ca28e404881c3038a0b5416c8ea11dde053413e84f90bda1092176c5130f5d006678080f1090e02a416a82ed053e41f400c8ecb1dde105c20c822f0c250bb67808ef1054e19fc1c182ed168d006614f907d1d963bbc02285f1045e00622b5c07d1e023bc4153867f0706135c18483050f963bcc777906104760bb43fa86188ad312345094557801a0532165c07b0596464416a8f03011a0c5c8694547801a053a292c48d145628e2290c1bb0aca15fc6518ef88a3f308c77c451da17a2e6a28cc4d51f322e6a289d0591735103625a840c81e303b407882ac8a0b42f47e645039c26400476544f194b635aa276c16f1d4113ae6818eee89a3146c75d44cf998e331438544bd8ade043a0a8c15103c109a625e831f04d112f63958e0922050f361e483cc895f008436844ab8dee13fc80240c987ce03240e641318cca0db40d58a3f101a04c2248c46705cd11f6812824d07c22b7c19682b1181d11ce87f832d17bd11c616282fc813f193404f86d088d30f1c63a871686ab0d5431e445b873e23f2140c5210a4613cc1404445801a1112228c9af024a2c6a222cfe90e4617542cc8fd9029a0e7c3848cef065a1174035829905460ff447e8eab23d23a847598eb5097a08b43088b72888724bc49484cd126d10f62bf8a3285cb143453f41b985ca2b2a016c1b9005910ae00f8d2a882b01fc623440d8cf2135a1c4c2030fed09e68208f8305bd099613c8265005d0cc61c48331163614c4598440b8fb601ba204c063010212dc86144078c561082202c027059d0dae013836a84fb08ec006827c879b1954173871b0ace38ea1d5c6ad07850e3e129838e86df1c9c1b74399a5360b7a1b7c6c706dd0e5e4008bd6871f003453c438b8db22d2a1c4c331127108fe28e851f047d0e1625784890f210e0e072901d231a0b5424380e686f341bc82c84bd1ec6474a068c2f701a10cbe19781e086e3452423e436f8c923e021b3c05d00c638621afcef7097a3bfa1a5c3d922120bf21a1c1191f610cd626185bc865f07c45aa432ba13a2a6483482ae856b190c4fe8443056a00ba190c5a30b8502b613e8bfb015906e60018e1105ba3a8a0a1c5430372050c21d8d9485cb2b5c3158ad085c3103c12680b485a3091c25242cd8e1a00ba15ec59b09410a961638dea8373402c465409f8b3e027c0dc428d83560f0a138ca2d0a4909be53f84aa84d320ec08740c7818e137a12fc39d069a43d2125c39d06b243d211ec3590d1e) (q (ReplayFast.packedGroup 6 0x1f747098a5b1d35082e77d813b1d7600140a58ef6827702ec078817303e605d4110813b1c25012e20780ad1df602ec00281f704163aec02581811c9e070c0ed81cf1caa3b1451c8ccd0fcd012e05d80ad081e082c75d8efb000a384c74d873f20de1d34290804a8417115c0bac0ff009205d42a340ad8aa202b20fdce13000a1f7a0a5cec1173503be0788487091a1eb472a40ad9df602ec00280f103f63bd402b84531c263bdc05680ef02963ea477f80f31d763fdc8e940ad9df6384c0718ef7000a070c0ed81cf1caa3b140198c4b0e7e1d0404290e5011e40cc2438ef90806451413d82e5015a03cc75d81e506f2068468c8efe83f702ec0fd8e131dee3c0400683f9096205340e181db1caa00fc2468a39024e05b43a782c30f66101a0fdc00501e23a6c39f906f027608840f981f100963aea09dc0050386076c3ca8e548177150c77e84f9000a03c405d813b185a1eb472a81fb0de21d1462581811c2507ee002839f0a75078e1cf8bc08177150c61684550872142c7808efb000a112c05d845d001a2f2c29190c903c607ec28f40bb8266150c2258c2d08aa10a421c80571e023bec00288c303c607ec77c847f1e02131402880bb18ea3c0a0fdc48b0f7e39520f1c94f12a618b44a8416d87f21ee485e86ef0f9a47bc765829f1de2039433f8a9482d705ac771897482d718b428440bb9e021f04313860d00a22cfa025c7e71d89010656a8eba800b3bec0b380f1000a010402580bb1c2632dc84e85970eee0d3411140bb80960104002816701e202ec11085d10b2e3bf43d684ec8177012c020800502ce34d40fa81f302da3aec1118169018231fc750404b80823bdc258800502ce03c402585bf02da087c0b580b303c6059c0788041009605b410f816b016602ec39383df1a6a34cc00281dd05aa479417b82f51de20ce4281416d808200140b3816d196e0ff4616800d08b60534750416d83e63aec020800502ce34d4709816d02d2174c75087bf20e208a42a0814c82d7012c2df80411dee12c4002816701e234cc69a820b03ba384c071816b03c725a44e0848700a6135477a8abf0f9905ae69a8d3301e2059c00280410096082c0ee8e1301c61c9c1ef8ef70962018c17b91e51d960bc417a816a83bb32dc3c9909c8097010477b8063000a059c07882210446078c0f881f703ea0f7c7628eff1de601f4025909d189e0b5435c8ef080973bdc0788167008208840f98ebb03e23b1403e81f51de6078c7e382230fca12c403180051a6a384c07181691d421efc8388c7f090e0d4c77885e106123c0c8618673217a40da020cef70962018c002816701e2076c0e881df1d423b140208e1302d205bc01a8ebb1dfa07cc025822703d2077477a83f903f508de2628ef883f700d445a41e983d2146c77f41dd87be384c071807d1a6634d40ee8b8918d63bcc778830918a5077602980f10f8e127c76590d11bf20bc40b5cef11a0a3bba025c00503b63a840208e1302de3bf407181d11d8a077c77b84b100c603c46998d350b9a174c77f870b03d2012c77a80530f8e127c6fc80a90a063bc41788a5b1d3a3bba025c00503a23b140ed8ea10082384c0b78efd0b9a3bfc0f485bf02d23aec0f9803501ee01f477b83f901c612c403891770faa186c3a483030912001c39884d31df2136c26286591e05010600281db1d42074476280f703be070c77b84b11a6634d4023804100963aec0b58efd08a63bd478081dd0b7e17342e98eff0e162e6c2bc90bd0ace1f3477c84d9093637e477841dd82ce3bdc03180f1000a076c750804100963aec0b58efd08a63bd41fc804703a23b140f2807d096203dc00c80431e02070c11381f51de62e6c3dc90610dde18e48118c4523de10842ee8369046d0106002804703b63a840e88ec501ee077c0e18ef700c634cc69a80cd18d60fb41f9829f069a0d1c6fc8ef31d960d7424f8041059e3bd44738eee819b3c041ef8ef70962018c77880e50cfe0334781860d1c1e1eac39d80d180a218d2066cef103a23b1403e81df03b619fc06683ef1de6079c1848382819b0a9c77880e51d423b1407b81c31a6634d41fa80d1164a121c77f81e90ad5012e65c8549000a32e41fe85bf03e600340ed8ea103a23b1477b84b11dfa294c7808455007a1ef485e86f10f9a1364778804b024214cc55c80671452183459f406790d60c3477f85671df1012e2df80310a6d00f677b8b97089e3be43cc860c8063014478040059caa00c40f88ec503ee3bfc77b803d047e3aec12d8ef9000a3bd4709816d02d23a84286805701f207d4779804b03f6034c02f80df02ce34cc69a8067050a070c0ee820718e21a1c06691971ddd0a160a58805020a41fa01ec03103ee3bfc0f88ec501a608fc75d804b000a3bd472a816708a60a7c77e800d1d9605ac77b8ea10bfe00f40a68433136a15f477c825b89162d3201ec03d01a6070c4de8cdb22d63be2018c23f1d76012c72a80311dfa05b47098f01050a096c77942859dee07ec02f80df00f607ac1428eff10d63c0c306850520850a1677b80df0b82019c1868ef904c3122c77440678e263c0a018c0051dea012c11f8ebb00be395406f816701e234cc69a84531c2605a4750805704b63bcc130821f16aa019c0e181dd0b9a174c762870b1dfe03e4259803118e23be4777840306320bac3fe82ce84c3) (ReplayFast.packedGroup 6 0x2e6c258816d090e3884762807d01ee052c00c81e91d7500ae0078ef5002e0044750802b031a3bdc77d800b01be12345cd84b10386071485e8ec50f9a4064236402b8106384c06d8e13001e3bd400b80111d42001477b840b0e7e41648378b9d017a0d7c8ea84d0801f005c00780931ca9005e01e8e5508ba011c77e80111d4203c477b8017014e121c24b8efb00763bd200bc0171dfe3bf477b80111d4200ac76280f7007a395400281c300ae003c77a401780223a8401e8e551dfa00140208487092e3bec77a80af008200f472a80170146126c24c80f11a6634d40fb807923c9005e0088ea11dfa00f472a8041092e3bd428080431df6121c0158ec501ee001407880b1014a070c50c87630ed61db407d909b010a1ea439787450ade109420f8e9b060617b400b8e13017e0a7c13e8ef11dde3c04072878d0cfe0f8c19f40bf802200f472a8041092e3bd40788ea100563b1407b84871df602c405281c3000a3bf450c80430a021db439784251d9617c478040b180223a8477e8005008e02be7098e9b0e821bbc5bd8ef6808301040108b4e8083010477a84c300223a840158ec501ee00f472a8efd000a03c405381c314321d8c04284810bc615940d080b303ca13f475d81971c25010601e800f1ca900ee1768b7a805700ec77f8041038600aa020cefb1dfa00f472a803b1dfe130c2bf87831dea0044750800500823aec07a8a190ec602b682c8b9b1ded010601e8e5500763bfc0e88b90807700f472a81d1007600f472a845d1dfa00447508005196e125c77a8d590a0201e4478403b807a395477d845d1dfa170425980111d4200140e18cb7090e125c77a8501007613543e6875b073e14fa01dcefb1dfa00f472a81c308c2117465b84971dea00447508043090e42742e084b3032a001405880af01ca3bc401d82e920563aec7778ecb045e05042718570807b117477b8efd00223a840028efb0016037c0e181c51d8a00ec75d804119323bfc2e0803c8083004475080050b7e00f477f802b8afe2c7c0158fba807b03d425881ed06f205643e487d309b6491429e403b83e22e447db8fab020e372c6be4015923a01ba005c0bf055a02fc05682d51c2600f4077805900223a8402080f71d8a03d475d800b01e6005477d80df0076001407880bb1896121c2458a5b1df2100c425843d04763bfc77784b301ba18bc7818ef303de105205fc0111d42010407a8ebb01ee3b1407981f9017d03be0088ea1008203d475d80f71d8a07e407982ab017f01e40b240ad9c2600143c54041817e117477d803d017e3bf407780111d4200ec00280f9090e0104095876d0e6a308c77f85c10a71010677d80df002a02fc077803d08063bdc25880f9090e010478080ad0cf23ccc78140ad9df63bdc25880bf1dfa037c00280ac808313e42438efd000a03c42df85c1099a3bfc2b781f7087a0c0c09c8ec502f2010207ccefb1dee12c405f8efd01de037c0088ea1007603c404781270e9e1d5485e873109aa170477f844f0ade3c0433f860d063e3bc2077c0111d4200ec77d8ef919b63bda05fcefb01be0044750803b000a02fc70980ef18b23be2077c093007902fe229803d9df63bd477b8a390a3a1d3a00acefb01be0044750803b000a00f477e80bf1dea140451c85690e9e005419d40bf9df619dc01e8ef709620044750803b024e122c77c848701be3bec77e8ef70962100c33b80051e022d3c77f85c1015b136c3e6875b00a214f201ec6771df60044750803b007a3bdc03284531de90196258848d024d00f677d80111d4200ec0028e130f2a3bd405d848b01263be2007c00f092e03c48ad8011239603c402984970806111c8ad90d1007a02fc325883304ca1ec4300403d892e308a007cef700a6125c078915b21a2100c0088ea1000a114c2a18e131df63c04223803501c612c44ea806f03f6003c39f87cd01e64164032803d1d76146c419409388060014078807b08a63bdc70983671df63c040718c4b096207ec39f87cd20b2112422780150c1a01942628ebb0a363bfc115810b060604347794065800a2d4c7e184b100223a8407887e71d3e474c7628ef31dfe15bc21e842d063a121c781876f1de1015e5cf89ed1431012e74d82350709004677b804b002201944914011802202b472a809300ae3aea049c0f902aa02b472a80651dea012c00285230b5e16dc0498ec502963bea056cefb00ca3bd4008804b0b7e12c407780df0a31019677d80f908ba019400880ac80cb3bdc07c84b10022012c2df80f10276100c0328ef922b6395406f8260827713e477b80f91dfa12c402585bf000a14e43e9875b20b21f345cb8ef91c7e16bc2618a330f06121c72a80df09a903e60258555002215842ab40118022076c72a40118386012c002813b1df6073c7628f011dee12c41198ebb03ca03e4008800102b20c0c66d860d046e12fa09dc0df1df502ee62580db18ad02b603c855680af03fc0068dd0809702ec0258ef500ae02b407f81730a8d02b675d80ad1dfa3bec0258ef5050604ec77f81f7017600140788f0108ba06041108227001a378c0ed81cf0bfe395476290c901be2b5421883030c1a131c06b4031806214f209dc13b04663aea09dc0ad02aa1684291404b9df6012c77f84b3015a3bf42e0800501e204ec75d820b03da3b140e781bb03e2159411085ad0302))) (q (ReplayFast.packedGroup 6 0x3a9c7528e9705ae3b4a04bc0f1012a3b7479682d71e3100b602b828701b20a6414d800d052a378c1ef80e7005a02e40788097123102e60098e771e5a3c64832891314020c1408d87a2812f013414482990e4a025c07681f501ae1a3c22a81610ab61dfc3498e4e805b00b450a4057809a0a2406c82990536003414a8de313fa0e7c38484c1167e07d407680d70172041472788fd00ae058475a860b1d6d04160fa85b307b9013614380d905320a6c006829515420a3c1fa80c112320ca402687271826378c1cf8b3f023a0254082411d92f6234432b8edf1e360b5c797404d8a2e013413a4105920a3ac206cc049001a036408284e7029d036614c829b001a00941198049052a378c06c8c35042e4324143833105f2378c51d80de81b30a6414d800d01da08cc06c842b023a4324550411d8d920fd426086f90b9638fa06cc299053603b43ba850f08520a5480186c9023a00340128de3042e073c10380d905160a24122824101ae0f0c17c877f07ea246437c866b0d86086424186cd09921684093839f0aea1edc5304127802601440d9411d809200343608243020645440248103029e03640a44107945a375c2914031958600c44d18121131903ee35f89c481f30424527401d805200747f2861c81eb003405840f3837a2b82078c0ef001a003c09080f10236044407989d304c503ce4e989eb13c903c61c98be71db503be0b589770bf225ba075c4e71695038638e86472399037e1cf8a1481bb1bdc652805b0b26297a06dc305045e40d2066c00d074902fe1f09025065a09345df82fa80df01bc4b340bb806602ea05ec6f5095502ce06f903281630e7c56b40af8dea214204bc70924f901965ee8096807f00fc03240ad8e661c0c2b640a9849a0322053c34d19aa09b45dd40a589ce050a050c34508e1026e38e8e78812b244c50081211479019e0338a148127046c4ee406f808e1b6a02cc7870391015e755839111f9014e02985490889014e3918daf0b6a16dc49f404f88a229e2025c13f16ed005e54f80171571011e02580470e46009c02c85910c8a014c04a8e910b22012c391805900a60254023806f009e00340138475056a016c0108e1f0e3a0e7c00f8b5d06c216842308093167e1b4c38c83c707820ac41cf8b3919d6015a04ac0951085024e1a4812d01ad014e00680590096014c0ae404f801a164402c8da50126013c421409380b2191402982bc80b310dc2c8804b00b2011c391802700de1bfc32291cf1d2203ac347902901260dcc20e4093808e01bc213802e80b30034023804b0e4a11d423b805300b6007c02c804d1c3e024c51083c08127080c1ed893f1a3d01be01484a280a7012c392805b0b7611dc70f83968097014c0254067871e2ce2029c0530dea164432290a300b615fc1d5870a80af27bc53a90cf17ed014e023804b0c8a397c1248fe108ea471c554404b8c8a164437a870b0c8a473c355855d008e164432291991d21011e02b80470b22014c0da80670ab206fc050804b036e19144fc899a80cf011c2c88ca880af011c2c88053036a026c1628ca901ad012e66f86c11cba13da023c0470c8a164437a857f08ea015c02580670e15012e356835114820efc1e187f70136012a033c35100ae11dc322899b00c70c0460980a1058e00ba02bc04708ee11d42bf8029003a0dd446f8a410ab2317c3928954808f011c2c8927f0b0613d402980a10599014e32291ce8097191417e830110860b1c4874047801a016a020c6d908f6150c5de403d801a29da01dcb450c562ce2018c11d023629aa00cc2c507a20f0200bc99714e90056027810103aa0522008c59f01460544067400f8c2e06e2005c0e1057e00dc3ec400583ea393a000c00f1df23bdc5cb87bd0de200042df8005001600c477e400b8a9200060088ea1002a070c0058e5503a23b1407b81df1df600040f98ef7001e3be40028d331a6a2e5c3dc9061002e02cc07180e50342384c7788179216232e40338c6b07e60d645148f031bf2066c78086491059005e0078ef91dee2e5c88f8749002a070c0058e5503be074477d800100223a8400280f11fa6384c8588cb9002e121c054834d0199005e000800f1df23bdc5cb80150386002c72a90bd0f9a1ee48da81d11d8a3bec0f984b7152e135c77f80171e0100560008ef7001e3be40088ea1000a3bec00c8fab1c2600d4071801480333bec00081f31dee003c77c80f11a6634d42df801902f200ec72a80df09163baa01dccb703ba127472340199df6003c77c8ef7096e384c0078ef900223a84002803501c6012c0378ef50e921cc426a84870916388c72a400180023aec0078ef91dee00645cb402b8772424a00cc0111d4203d40078ef907fe12dc00280f10f721ef48da8fc308de474c3f38e9f1dfe3b14779842d056643ea000cebb1df6121c0088ea101ea003c77c8ef707fe018c040800501e2122c2448e551dea014c71190d11c42070c76281e50032039477882e905e63bbc7658001045e2bea00cc1e500223a8407a8ef7001e3be400c8771210a418420481a10606159c77f81f709a6131c781830b06223bc41748eee803307940088ea1000a475200bc0f10cfe19e47788ecf1e05003e77d800f1dea001400c873f1d36005c7094019801e02b477a4017805639540078ef5002e00447508005008e3bdc780806307f2) (q (ReplayFast.packedGroup 6 0x390416382c5003a003433a81af0c4601f403f807b1c820b1c16285e3004602dc0cc8b4f0179008e106813708f23ef200ec6750d8a09fc5b8847508ee08340118005017a15ec0fb80d70dae09548a3801d01fe153c86440bd8b2606bc33a88330b0a40b436083010bea0efa034c00d00d200ac32686f50b26329406181a90696020403d826901b2031c73f80bd1d15031e37a8593194a01a401580c30b0211dc06340d980fa01fc438886314e9031e37a8593194a030c0d686c50dae266c39c40c380fa01ec03f86231c8238bc5468e4b1c861c4c38780c3017b195405e8880818721c4488887e80d31bd42c98ca5005601f403d807f0236031c0348e41151a030c7214069823601a406340c3816a33d405ec3c910e901a637a8593194a042a015c02b1036028c03e808100d21c743238c7d17b602f406e80c31112353444240c381b2030a06ec71d0c8e028c03e808100fe09dc06e8ec905d21a5206cc07d010203644588ce516210366040807b1aa2369c44b40c380fa23044598a81113d02f6034864717b6049c06c4069823203cc034888100fa01fc05e802b01e6028c2c98069013a020406185e317c2238c0828d5709ea21842c486d509862db2034c0a300d1046e03e807f10da218c006882a80d3020403f8cf500d1036643e80c780fa01fc6d18ae08057020403f802b0e3a046c06c81af0146031a093c07d00fe354443d8da310dd047603e8889118e0f3c458411b80561c7408cc08100fe036405180b51aa233d445c410b835e031a081ce2d0d8a1b5c8db852b06e2034c8f840fd88ca120a079c08100fe03664638d671191031e05a807d00fe33d444080bd9b4621d205ac08100fe222a034cd67111900ae0ec86c5005601a4385406d89fe203c0e0402b810201ec03f86f70dea206c0158c83016a323a015c81b143e1bd437b80a3017a00ac169806d01aa120205ec81b0252020403f8cd11ab612ec0fe8d60816b203c05e40418082123c05a40c18dee0dba05ac8e90082028667b88db00a636e44754041814201048b88d511179028602088cd1162378c2a28d41162101068b8804080d3003405b4041801a210405088e9001a010440b859300fa020401381af0032084c6dc88eb175a01a43568cff1482130c06b4041808202be0068840808301f403d80af1046343c45681cb00820b8a057c8b7115a020403f87eb11d6359c47440a590c621e2050cd1310f10106207808100f601fc6db88db20ba10fc449402f85aa009a016ccbb194e19f4664401786b2059c00b891907a600b4706875f0d1e009c1108e4f20520ab4157828b17f61162016c3fd02ce005c10e821712320f4c1ac87250ebe1a545c2868f0e120cac016814d08b63ad475781a500a2199c26281610c663ab42299047161900b61ac868f12320f4c1e8823d0cce3b5200bc3590d1e005c1ac87250cd2213c34a40178c660d6439286950d1e130403b877f021500560798a6e800b00147f9847b0082058c2a184e7071636a415b83150abe3f1c2de40058142261c0068ff3000a10ec0168149020200bc00a8017073e2cfc36984290872103c61686c9014a2eb423487fc814b10ac0888b3f016a09340638647221e48cc00781bd16f102860508709002a00b4002843b185a1294143834d085d0286002802f002e0e7c170402d815e005407e8015000a00340178017073e0d3459f84e70a86021c088840f221e18ac0c9811a802f00543af8005087200bc2a18c2d002e00b46d480a1068500b60168017005e001421c8c2d02060d0c0028439014312e4135404ba2460c02016c005005e10e400b8c2d001a10ec2148ff3015e1b240a48615020222ac10c86cd04d60d0a00bcc2d000a10e400a802f001a10ec2148ff3015e150c36490c702b6005c0a48615115600b4366826b167d00b6451866b08ba00b46a9839f0231005e10b8015815e005428890c7005e3fcc06680050a8630b427c85bf073e1a8c63a866b0a6e1f4c82c801711463d245cb8f42802f16bc71f4015800a003406c8647005e3fcc066843b0852150c61684e7073e04740938087014a04cc08888a3002e2004163810509ca00540504017967e0f5446280c1002e3cec1b1804a824f3fcc111411d9fe6088c2a18da9020700146168225035e324a06cc39f01b200bc002840f167e48cc5a240d9805e3fcc00284391672036425c8c1d2076306206cc4b90dc614d407786e0805f02bc61684e70d921b5c0cd87010e06261c017825d048e1efc17f402f800a10a421d854303361c0c4c386d709ce1c0421c80af185a1b24413802f020603644554005824e3fcc2a1811d107204ac4918c67025a001422b412d8542117a095c34d024f20e47f98923044504767f988391246088c1a68c670e1220e46168543060232dc22f411b95d202c2082c02f10023972057c543185a1bdc37a86fd18ce228c03683d5020a3fac12f86f5114601b437b80af03fe412a082c5430dee30b437a86fd18ce228c03683d50efe1abc27386bb0d6e3f141c589fb033903f63928c7c81b317ac07e801f05a1030659f837d002d02e62298bbc812f0a940134005800a030202bccab195a1c2a026c6d9099500b614c829b052a0a1c026801f04860a2401682fb037e0be42608e2103ea47ca016c39f00ae0a1c06c82990536003414a8de3005a20bc8c780971d6a) (ReplayFast.packedGroup 6 0x36462280d51b02353c52c8d88803f00243a090e50e7e017400081671ad2007c653816f02d235fc669807f006e03a47dc8d6d0626036428d8d80806f000465387070d8a1b2436581e108b5007e0b380010d8e1b243658199029a070c00f8c85006628e40478d71090e129a00fc1670d921b2c009c1db0299002600086c70d921b2c01c8d710fe235ac03880731a22321401a8167194e35a40508199029a028c2534007800e00040048d7b025a004c16b82871ab9004e00080070012379400f82930e0a104c01b4009800e004c00482870d8a002c028803b167d002e0008d851a4e0b5c6b14009800e0a1c00080070e0a004c17d80370016002201bc6c70d8a0144769400b80023614693800b0cd637da00fc01300020aba009c2930472001c00086ad0dfe1b146028aa1197a1f0c1cf807d003d0026004829318a900260038c6d00a21b14363800118a2319433f8c330d961c1462484131041001e0048c6d0002001c04680090c121c146f28dcd08b2367c1498090801700dc36286cb0cfa02c418586c70d92301c66182530e9230cc5f587310d9e47e43484007800202f4128828b011a002430486c70d9637946e6866108b212c43288bfb000e349c01b8cc30e7e1d0482c86ed1a16376c6a58fe11ac6004c005902f04b102f60048c6c81230c046938d4b006e330c6ed8b5f233d023600480011b0902060f580bc801302040008009052635a2040c081000200246288d7b0c12344480087470de60342040c001001231446bd80e30c121b1436487051ae6116422e84b10a5a020414980071a22400401b873f0e82336482c90e50dda35dc3b48d4b080232141808fe10252096412b8091011a18c41da8146810300046b480098c1204ac004867b0cfe37a46e284590002094409680370fe233643a08dd521ca13146a58c911616121c526400982561824040829301a2000412886090fc61cec82c874900e21fc4004812d0ed2346a040c6090256365c04087e30e7641643a48d911ff600243b4412d9a420a4c6cb412b8c12264469e8c650cfe000436386c50e0a1b2c31a8c330fc6416462a8293189204ac410830118ba352c6858c60825731242f88c5a825300040528c8518f60b5c640402583060092093c4fb17ed048e00082a8823b34e47ba403b8d8e1b1401d411b8d52471a08cc11f18d104363088b3e81a732d43088ca080fb1b1463a401f918a36d2007d013195d000600f82970002003c62a82911a2a00dc3048d91199e365a00fc6a9238e0002007c0010d521a9414c86248003000436386c50d9601f40078be901e20e0436386c5073e007c1a6806680fb007c1f88d9e803f0e7c000801f0d8a19ac63a8df6803f0e7c000801f05462b3c3f7401f8d8a2cfc356801f10623634462807d024d007e36280d30a5231d46d04001821a0a8c00086cf1b3e01e413386e28003007c08682a30d8a2cfc00081231b3d043600f86c5021a0d6408d8b3f023204743f781278002048e3088d908237046c028811d9a4e0a746cf411b86b2043400f8119849a1fbc155410d86b6154473685511d99007e14c845d0aa20a5c1ac829906361c1c35686ff0d8a1b2438286cb18aa0a3c00f8029029e015c22d810d19ae05a403e83d515263632086c70702ca2a1406984be82170f2405f40a981520e02081c36306fa28948128111032a093441a8b3f234a23943848649049d03f65608cd502462cfa079ca6f15be2b82049c09314dd026e3af8ac10136389c1a8826d050e06c206ec0471486016a062c0c523c1007600e8fdc81b3007408640d5803a410a063c01d1c0d031600e8638818700743a940bd803a430a05bc01d0dd502d600e8662815f409457040a5814a0b6c16e8d4e814b343416c8d10814326541c3860681031824068407f82fe28b203ec31b050e139203dc9f10caa27ba036c40f02ad01a6239892480831a6c1b0869f005f37047c18dd280230444008402b9026215200ec01d04d61b3c00ecced10160074474801d01420074057801d0056208c00e807d010201fc4748ceb11b62dc48fb88bd0bc62582015c01d00fa01fc01780a4803b01047d9801c80470484588401d803a009c422802300fa01fc1d94023908e0f24422401d803a008c015806d0c4638b4034916080db01a4011801d005601b405a807b00fe320c05b81c704d102de03f807b1a12320c08140b580460f540158069017901b6011801d244202d41ec806d00d200ac03e807b1c9102d6011801d09fd01a60fb801d004600ac19a86d70d8a020403d8c8f0c463fb40cf86c30b7a01ec040807f1cc2035426385e91d163a0c430860b1d11008e00e802b0046043c05a833500d102d6087859f04fe01f403d807f018a034c0d38e4103c21fe41028485242216940cc40698056008c2cf806903c22f5c11991b680d3008c03483b91062440a034c2a50356027c011c02b00f602040348023003a02dc2d0877b023a02d474284cd10d102de034808100f600ac01186d70aa60a047394023803a008c05b40bd80f601fc7348e650e26396a05bc899005601ec040862300fe39841dc8e7f034e1bdc00e80b703a6329205bc07b010201fc73090790b7a3a2c3898e8680d30074011c48101a6130c07e401d805601f403d807f00d206bc33a86231c820b1c162801d0bc6008c44c8005035e188c03e807f00f6)))) (q (q (ReplayFast.packedGroup 6 0xe7c6154091873e2cc2047c39f16a102361cf8a1a81130e7c5bc4085873e2baa040c39f16b501fe1cf887680fb0e7c4df4079873e26e203bc39f140101d61cf89ae80e70e7c5fc4071873e22a2035c83300050196274800280c33a04001405f8b3e06ac137404b8356028c326804b013d01764da800280b32d144ed8b42802340940de824d00210006000890a80af000407c40518002214a024c0010a29010e000854c807f00048d5403b8002386a01bc0011a7500d600088ee806700043cb402d800223fa014c0011129007e0009134803b0004385400f8b22000a005c0051621000e001854f1bc62bc40068a6d0016003c00191d10b91003e0078b1d14120014587894d1259004e1e4847c801f3ecc001400b8746000a004c2531495001e1de83c106c2065402c837a80070e7c5934001800e000c33080010a5a1c1c35286ff0d8a1b2438286ab00f2149c08f8175199232d426782670015000600180010dfe1c1434680090006001c36386a90d4a1b14364800f1bda01e40ba8d9b197e0a6c31080f0801f001c00982a1001d004e00180070cc205f438386c70dfe1b1436487051b3e03c40ba8056801f001c22980030026003c6fb40138006001c330845302fa000436386c50d9203c414d8175023a00b464f877d1965003e0038dcd1b7e349c14d90071a8d002600486a50d56149a004c5490011002e3058b3e8013000c330800723b2000438286ff0d1a003c22980ed03ee089c0048df719ce36146f28dcd1b7e367c02f830b01ca12c45cd83eb217a02046d840098d8a001c03586c7003d000e00380090542001c00980010dfe1c1434a845300120644001839f0e0e1b1c35486a50d8a1b2436583c501e23614693801d012a002c33782dd0942039c64b401d800e004c00086ff0e0a1a5400186c70d8a00240c886a908a61a941e280f11b0a0a6c6a383071b9a36fc1fc8043073e379469386c90d9623f417d88d70cde00742448dda80270e7c004800700260a6c0144013823e000e1cf8009000e000c14d80130053350c6f686a90d4a1b146e486250219004e0018009002600a436580070d92318c08081750536000422980331b7e36146938de51a8e339c6838dcd008a0394183822d07f212c471440338012000c0194029800e002414d839f0e0e1aa435286ff0d8a1c142678cbf08a60f140698b3e8027001c0c880128007003c01a8003000e1b2c36480770012318c014814d033201243828001060214b435286c500ea3b3452c81290fde085c48240038e0a000401a8301001e0e7c00480070e0e1b1c35486ff0d8a1b242678003120a0a6c67791c71da500d6362839f001e24e4004800700021b1c35486c90e0a0a6c01a8037007600fc64f85f100ca33bc8e3866a807f14b400486cb004900ee29680090e0e1bfc38286cb004a133a01ac0070e0e1a9437f86c90e0a1b2c01a84cf18c605d405c40378a5a00243658025196500d60038009053614b41cf86a90d4a1b143658625167e009406940038002327c65382dd000500ce0038453000e062c03580010d8e1aa435286ff0d8a1c1434a83c5003f03c40b880ee8027061c65f400f80f2001a004cd9f000235a46cb867f00121b140288b44800f001c004c00113a1001e35286ab006e004c0bd90dd006e004c0bd818f03060e740b3803b0002007c1288009000e003c08f8de11a86338c33e8def202621cc6d6400f80020944650802d193621cc0074013806e007c00480070d8a1b2436580131a7e00d465d814d0066070c0ed8d21089a324201ac03500261b1c36280f11bc900d6003811a8067000412886c70d921b2c0a680a10386076c16a80331921004e00386a9238e002401d867d0cfe00dc000801f04a2001c15487070dfe1b2438286cb1a8e37dc01f873f1ad601c464b80350026133a01fc30700ba00fc6f884b301b21f140618db11a0e07b48408ce6807f418c38386ff0e0a07dc50b84c71b6200fc26781f70d8a1b2436580cd08b6084c52c8d630462480a01fc0010d8e1b1436487050d96053405081db05fa0c940bb80cc80771b1401cc39f168900ce01987d6806f000400382ac803f315401b80391882007c0c4845e806f319400f8c5b006e00e462086c90d9605340e18c5d007e076c61e4039806e046429680391a7a2b1201cc119031e315201bc009006e319200ec22d00c21b24365801d1522245408a80c4803b1b1400e83d7127100760908113003900de33f8c6c803f007c126840f18ca002436386c518da19fc0288c3b209a30ca00fc007024500260008d7b18a209440038d2f003e00246b481830d8a000436386a91b0a471c0774009800235ec62880071a5e094400f86c50d921b2c65380370012116c0008d7b18a2001c6978251003e00dc0048ca7073e00ea004c001190a00243a090e514b61c1c36386c9038607843c58795017602cc16a8d71090e35dc20181a301123b9c6c080a50966031c7ce8d6c806f00046538d7b18a2001c6978251007200da01dc6c50d961b240008d7b18a2001c6978251003e047c6bf8d6902fe0e746698b8b20260f8201cc11f000235a40c78d7e806f0004653801f0d8a1b24365845b0002002439f906f14b6017401b8cd30fce07446794037800235a4653803700fe047c6bf4037838600046b48ca7010a33cc07b80e903e63ee46b6831303ce) (q (ReplayFast.packedGroup 6 0x17642fb923301ed00a62a18fe909ce150c86486d9010e01cc002800d1ade04ac6c984630dfa363c20790c7185a057c23d810700ae04242eb8423005217dc02380f708ce1d84049801480e701cc056409583ee0542039c6d7115e1b5c2a280ea807f00fc0c2407180f20494040406f825a01c4039806f2036108a037c0730b3a01c43848043025a020457783c900dd01ce2cf800d01a61c24021808f01a240941b18709075e43fc08582d701a901be38c869900dd01c60068599025a168c384804315c203941e48a6f01e60f8405f902505ae0282037cf8b084501760a58b4f025a000a021c6f70016009c0218135003a00b421180590072195408f82b102361e1201fc42301da0dfa01dc20f02bd007601a801d001a118c02c8c2d017200ec05e4021866609e200ec59908c6002c1ca852d00ba04dc00e803f0e0201bc360836d0006051c5a78021184e08440cc406f826e16641df83c3064612fc0a085d480bb017408e80590016118c1ca805d0b32094c2968381149604442808d6f01c50176211846300ba0162032c00d018901762338ceb00ba0b6c40e849280bb207482640598016037a01fc06500ba051c0a98141149900ee01d800b07c900ee12980d9082e292a016c00b0059007609b80350dee04b400e803b0b9e000a01dc0350076002c36083c316ba0b2425f403b825a05040aa40358016009a00fc0950142207c53740198b3e193416382c5026e0efc4268375013212f400f400b884600640058217006a3e8c09b81a7032a1bdc01f80ab07b620c469883272206053401d800505aa0e9c06c865508ce0f3c6728f311e423c342d585a915de01c419b89448077002c37b803f007100d60028035077a0ac404b84630dee002c01f8019026e00ec21181951efe176c320885508c2043c066403b884613844438072806b006409b803509c202e201ac36d017a00641dd8361026e0654211837b1efe093406780d88033002c37b803f012e118c00c8035078248441df82b1058e0dd421185db00b2166432680a303c208447d286d1088229fa01ac6f7001600fc10b8035040636f41e38bd707b61ad435f83270c5206140769008806b002c10b8211007600d45eb86b506ea453202cc63d2172033201dc209001500d600582090d82002c10b8bd68033002c2cc8155001600d410a8018806b16641e083bf058a1b0425f81410005007e03580030266041200cc00b042e05041c480588017002c00c803b006a01bc3944019812e118c21185db001604b409b801900560efc360814708c22aca00cc00b025a04dc00c800b025a04dc394801f01360f0490883bf058a0bc4360837503c2051c0018b4f098600841068005029d026e005813700b20edc45d4059884604b409b83c30d821ad435f81470006118406e88731aae0c9c31481848017026c005809708c6108c02c802b01ae119c06c40d78bb62aca02cc0590071026e005803b006a026a02cc00b0cee016401d809b81ae1ca202cc09708c6108c32a80590a96078a02cc42313ce0362005c0910016016401d8729001601641a6804a8017065401a800b03c6168c0028fef01c5002e21184671a9a308400540198032084c07e809b0005035e01d801904260fcc1f784bd0dbd01be10381370032084c25e80d7028601ba06ec69d0781026e09d813f01ad025e08a8b410136182407684230bbe27543fd8849023501be09b812d029100d601a859f0e3a00ac04b806f02621994368406f806a1c740158097021e03740378375095d03be07c807701de0ae40908ae1018314c488e40b181aa46b406940a5814a46b4058408b82b2123c0b2821702d2030404581cc8183123c00680bd091e05940ac80c08117037c04580d882d3123c03a4165801a123c05e81590ebe0df40ae816380721a7c1b0869b005e108a060c38106fa019c060806c82c309340069273081e23942318417008d0576036837c82b7003405e4077816601dc733808c82b3003410b91dd091e086c22d4157a04a0202066c6550199055607e800282a315942de414d8aca12020a5c5650905000e2c280028293161c00141478b12000a0a2c3e90005050e23a8002828316c4001413f8b72000a09dc5bb000504e62d78002826f06bc001413389ea000a096c593000504ae2c780028253163400140fd89de000a053c0a701f9049e89b80b8802f003400b4123a46e030a08fc3330c7a175c1cc411d801a034a036c3630109011e069825301a900ae002802b0c8e487c3af83c7008e0934211809b00d9046e1ba828c80db118c08d920b0835011e00680471ef6108c04d84630bb60474126835118be1a3c381920f0bee016c036411d80560d440df402b86a200aa08dc3e301a10466333868a80570ac4211809b0056118a031c64d13360d3c031411595820612089c39f1d3101661cf8058821b0e7c0934103873e040a07ec39f01f9024e1cf8092809f0e7c027407b873e01ea033c39f00cd04061cf845081f30e7c4b140f7873e2082078c39f102103be1cf814481db0e7c63a40e9873e2e2a073c39f169103961cf8b9481c70e7c5d740d9873e2c3206ac39f145d034e1cf8a9e81a30e7c5c040cd873e2f4a063c39f138d03161cf8a8e81870e7c54140bd873e29e205dc39f155902e61cf8b1a81670e7c51e40a5873e298a050c39f14a1027e1cf8a26812b) (ReplayFast.packedGroup 6 0x44dc00540478a9e002a022cfe70015010e38f800a80831b9c005403f8dae002a01dc6d5001500e60098aee806b004c11140338026249a018c01314cd00b60098af280571ba400540298336002a00bc017000f001c4d140179f5a005c2e3402780262f5a011c0131915007e0098a6514cd00764b5800a800f001c5898013001600345779137074600c458c91d1140e09b432580c880373ecc0054007801a006c0098aef163229ac8e8923707c6281c1f38add078e0cb400382b1110e2c5a00dc00d0036004c0058aef14d6281c1d180310ac5006e070800a802f03f42d085a3025a0152009d171001500460118a6e801f24041298930801700140ad800f00260044015808d0036005c0408423069a029c231800b110e093415882f9037e020c047802d1f69004e16a801f0025002e0088081001648e403c4013810a004605c800b244a01d2005c017001e007410b800b00222b84040802716e209b401680130642170c2d0806b12c1004e2988012804f003c01d8463003a002c0088081004e023c20b800f042e2b84298916c804f007400580110102003c1a6872b049a083c4a5815e80230074008801d001e085c01381c3041e108c23180170cee003c1ef815f1cce4094588810d0066038a013c00f002e029c211401d801e085c01a8377002e19dc00e8029049a26dc211802702be01dc0778103007e02040908160805b2b84266808e805300d4014401d803a019c014c02702be252c0ab4027841e003a00bc00f00721d7c00d8017006a056c01380b3010240941298e0d08c5009e0ad8029002e003c090803a802f00340078017004e00a600680bd0072003c3af801f02b9009e1ce845a8037022c0074017804e006c00b804102b5009e01c800f0ebe007a00bc00f0072005c01d401b8072003c00b824b02bd004e12f815e801f004c00780f5003600a4009800f01e206f401380888037004c014800f01ea03c40de801f0111003e09a8013005200b405c804902b6108c0078655024a0e0400d83c9079601fc8679275022e38741aa869f008a18ec1fd852f016e1e043d08fc10d36343c67e871480371c5c34d90ce801f108c03c807b018e0f2471d83cd05ce1c6c0ca800f08c2006a016c013005a010c040923715dd00b621180290caa00b4024807f00f2003406190cf00e248e493a81170d420d940238355008a104405a86850f3a036a024c0130085011e283837d0d3e3c5a021c027003d00b6014802d00fa4894032402d884619541e48dd305ce124438d869b08c216841d8819500c100a6014800b003d004e00680bd00260e9c014c35707c604d2009c01300de00b404240138052007c0098047010100a601480430109011e93a8078808704d4014864706ae02fa015c029003d004e0068013018a010c04f802901ce00ac0098043013e2bbc53e804f01a1010e009800d018a103c021806f005a039c02490248087003400980c505aa2bbc03e9225003e039a009c1270026010c006806f005a048a021c01300de00b4021864714fa011c027c40f082e38f423140478216023a021c013008e01bc0168043009e015c02980ae80af118c05782730742057a027c059204a0232021c40f049a220c23182530085011e02185bf006a103c0238049849a094c4418462808f01b41bd401380260124023840f001a013c05e894d1a92057a023c04900a6118c20b8013001a09cc22d805700a6118c391911d070214b44c0804680af1c8c069916318bd013e0068a6f022606f400f8ae08093004c91b801f0101004e014800d017a191c0098071015201e2009c00d002602f2016c6f7005a00743808e0a8087007c91b808c808309348128071070100ce26688550d021a1415d85f10f6a1252015c0e9037900a6006802901fa009c014802b000a02440058075017a00cc2e285a100b605140ca8837017100ce05c853117d2057a015c129009100a60068029032a108c013800b0dee02f4002804f005600cc04885a3139900ae86d8f7f01b100a60028027001600ac90880bd077e0d84027837c804f003401380050171009e00580bd00ea04940b1837c803f007c01380430e12015c0148041003a010c2118649010e04742708f7f032a01ca043c01d0086190c07a407388ce124432d8d66808300a4002800d017500a600280b9003e009c020802880af03f409c8055826e000a020c121084600741be89d707020d84207824d138a23940c240298422057a00fc01f02b6001401480750172010441780d880831d7406f4029800a056c1bb804f00ea04d42b180de803f00e4014801f084500a60ad80050201007e020837d02b5006e2d08148800b150c00d80051b26217c09e83a90bca01540eb80ff0195001600d854309ce001486482b70402007c8638d6f0e121c0c095811902a1007e006800509ce150c864855f17961172002c073030a01cc00285a1003d001600d8073001a02f45f78091000a04ac2d1801f867a108a002c073000a118c633840f0aee037a00dc00500e6007c4918a37081e118c00d8185001a015a00dc4e70a8600a41c5812f0abe007c1c68dc70db21654235801a803f00a42a184e7003e2fa41c5401f8a86007c21c8454803f0034039800508c606140148111185a007c052818508c61c4405886570d0100a603980050a86364c6c78463081e0034014818500af))) (q (ReplayFast.packedGroup 4 0x29bc0b38a6b0a62171453785a10b46000a009c01b002a004c00b8027001a29bc0118531003e059c00e4023800a29aa00ecdab0049004e0b38023008e00b4013801702ce00a43808005001a162c009801d039e08cc01784df05a6014c17e402f804a0efc02d8908805b00540068a6f005a011c75c402d800a14c4021402782ce00d200cc047071601548644017801a005c00a801923a227ca00cc0150061005e01e80158036001400a8039018200b400ac015002e00140b38b190a6222446d585a10005005e00a801b165d005600d803f002e0064296804506ee0df400a869f06c21a6c0178b2c8033001400d8017223a2c4200bd237000f0014003853115ba005c2e0915f00562c52003c00507360f9c1f191d1065a0f1c4a68add140e001c57f872b220636ac00c4025800a00a438180fd000604dc09f813b0092051c013819906ea018c02e400381fa011c0148703007e09c4001402193120082000c00114fd0076012801c8083010400e4059852e0072029c29d0039010e1f1803880570074029802b00510056021801480a700ec022804317d2013c02c8043006a1c0c029405b809e025202cc03f0a4e148c04a80fc80a708cc02a402380a6008a009c01311c1015e009832e80ab004c542405380263f52027c0131131012600989168017) (q (ReplayFast.packedGroup 3 0x42c4928ac11ca203ec4994005800600ca000c0030066003c00480070006003448a8069000a003c00380090b3e003432680a300361bdc01b804100220784015804f0332000401282c109510046002864d0146167c02f80570095003e0088003001a245400989251202003c0104013922a003c8124009803600140068003122a001c008892b126224a4221841700120eb44808933007611ac023804d00521c0c37c870100321af436084f3238e01444cd8059013a0c02008c003126d001e00d80348007003400280070006004c0908042800f00140018013024200e41e48b19003600140908039000e0042001c01b000a) (ReplayFast.packedGroup 1 0x162fa40018937000a000c00091d11201000600080050006003449a864b122a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38966 : (runProg 6 (evenMask 217) (s38966,get4 s38966 0) p38966).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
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
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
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
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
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
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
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
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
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
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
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
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h46 h54 h58 h61 h63 h64 h69 h80 h84 h91 h94 h99 h100 h104 h107 h116 h117 h127
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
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
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u145 := (R Z3477 u205 205)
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
  have good : Claims4 f s38966 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4026,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z749 71),Z5206,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1674 1),Z5820,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2608 u116 116),Z6719,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4459,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z940 u20 20),Z5337,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1921 u69 69) u117 117),Z6054,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),Z7010,(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4769 u27 27) u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1128 u94 94),(R (R Z5456 u27 27) u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2151,Z6272,Z2151,Z2151⟩,⟨(R u126 Z3201 126),(R (R Z7595 u28 28) u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u80 Z583 80),Z4921,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5606,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2339,Z6522,Z2339,Z2339⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4246,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u80 Z806 80),Z5241,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R Z1735 u36 36),(R Z5843 u117 117),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2661 u116 116),Z6885,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z292,Z4570,Z292,Z292⟩,⟨(R u84 Z1010 84),Z5374,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1971 u104 104),Z6118,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z2947 57),(R Z7097 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z456,Z4796,Z456,Z456⟩,⟨(R u71 Z1167 71),(R (R Z5483 u27 27) u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 (R Z2236 u99 99) 107),(R Z6382 u104 104),(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,⟨(R u126 Z3303 126),Z7677,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z621,(R (R Z4955 u27 27) u91 91),Z621,Z621⟩,⟨Z1439,(R Z5648 u117 117),Z1439,Z1439⟩,⟨Z2401,(R Z6566 u28 28),Z2401,Z2401⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4307,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z849 65),Z5286,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1756,Z5958,Z1756,Z1756⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6920,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z317 7),Z4651,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1047,Z5400,Z1047,Z1047⟩,⟨(R u7 Z1997 7),Z6158,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2963 121),(R (R Z7252 u28 28) u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z483,Z4832,Z483,Z483⟩,⟨(R Z1208 u20 20),(R (R (R Z5503 u27 27) u91 91) u117 117),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u107 Z2269 107),(R Z6432 u104 104),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3352,(R Z7740 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R Z651 u69 69),Z5006,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R Z1497 u94 94),Z5736,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2459,Z6628,Z2459,Z2459⟩,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4351 u27 27) u91 91),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z894 84),(R Z5308 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1871,Z6006,Z1871,Z1871⟩,⟨(R u63 Z2840 63),Z6976,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4710 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R Z5424 u27 27) u91 91),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u57 Z2089 57),(R Z6216 u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7531,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u107 Z526 107),Z4876,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1235,(R Z5562 u117 117),Z1235,Z1235⟩,⟨(R u100 Z2286 100),Z6484,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3390,(R Z7817 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R Z703 u94 94),(R Z5043 u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5770 u117 117),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2535 121),(R Z6674 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4058,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u80 Z788 80),(R (R Z5214 u27 27) u91 91),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u65 Z1703 65),Z5825,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,(R Z6738 u28 28),Z2613,Z2613⟩⟩,⟨⟨Z265,Z4527,Z265,Z265⟩,⟨(R u84 Z944 84),Z5345,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1925,(R Z6064 u28 28),Z1925,Z1925⟩,⟨Z2913,(R Z7025 u116 116),Z2913,Z2913⟩⟩,⟨⟨(R u65 Z427 65),Z4777,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1137 7),(R (R (R Z5460 u27 27) u91 91) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6288 u116 116),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3207 126),(R Z7612 u99 99),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z588,(R Z4933 u117 117),Z588,Z588⟩,⟨(R Z1336 u94 94),Z5614,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2346,Z6530,Z2346,Z2346⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4255 u27 27) u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u80 Z810 80),Z5260,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u100 Z1740 100),(R Z5848 u117 117),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2665 u99 99),Z6890,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R Z296 u69 69),Z4581,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5378 u117 117),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1975,Z6128,Z1975,Z1975⟩,⟨(R u121 Z2951 121),(R Z7128 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z461,(R (R Z4802 u27 27) u91 91),Z461,Z461⟩,⟨(R u71 Z1174 71),(R (R Z5488 u27 27) u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 (R Z2240 u99 99) 107),(R Z6396 u116 116),(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,⟨(R Z3315 u127 127),(R Z7688 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z629,(R (R Z4961 u27 27) u91 91),Z629,Z629⟩,⟨Z1458,Z5712,Z1458,Z1458⟩,⟨(R u63 Z2415 63),Z6580,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4325 u27 27) u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z856 65),Z5292,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1787 u36 36) u43 43),Z5974,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨(R u126 Z2815 126),Z6929,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4663,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1060,Z5405,Z1060,Z1060⟩,⟨(R (R Z2024 u99 99) u104 104),Z6166,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7337,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z487,Z4849,Z487,Z487⟩,⟨(R u84 Z1215 84),Z5519,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u107 (R u100 Z2273 100) 107),(R Z6444 u116 116),(R u107 (R u100 Z2273 100) 107),(R u107 (R u100 Z2273 100) 107)⟩,⟨Z3359,(R Z7758 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),Z5015,(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R u63 Z1557 63),Z5741,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),(R Z6638 u99 99),(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176)⟩,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4359 u27 27) u91 91),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z901 84),(R (R Z5316 u27 27) u91 91),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1885,Z6014,Z1885,Z1885⟩,⟨Z2858,Z6981,Z2858,Z2858⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4715 u117 117),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1105,(R (R Z5428 u27 27) u91 91),Z1105,Z1105⟩,⟨(R u121 Z2115 121),(R Z6228 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3116,(R Z7541 u104 104),Z3116,Z3116⟩⟩,⟨⟨Z548,Z4884,Z548,Z548⟩,⟨(R u57 Z1253 57),(R Z5568 u117 117),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2313,(R Z6494 u28 28),Z2313,Z2313⟩,⟨Z3417,(R Z7842 u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u7 Z720 7),Z5048,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1637,(R Z5775 u117 117),Z1637,Z1637⟩,⟨(R u121 Z2548 121),(R Z6686 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4098,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u80 Z797 80),(R (R (R Z5218 u27 27) u91 91) u117 117),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1717,Z5830,Z1717,Z1717⟩,⟨Z2623,Z6795,Z2623,Z2623⟩⟩,⟨⟨Z270,Z4546,Z270,Z270⟩,⟨(R u84 Z997 84),Z5363,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z6082 u104 104),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R Z2928 u104 104),(R Z7043 u28 28),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨Z440,Z4781,Z440,Z440⟩,⟨(R u7 Z1145 7),(R (R Z5466 u27 27) u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2185,Z6358,Z2185,Z2185⟩,⟨(R u63 Z3230 63),(R Z7641 u116 116),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z592,Z4942,Z592,Z592⟩,⟨(R Z1340 u94 94),(R Z5628 u117 117),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u126 Z2382 126),(R (R Z6542 u28 28) u99 99),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3501⟩⟩,⟨⟨⟨Z35,Z4286,Z35,Z35⟩,⟨(R u1 Z823 1),Z5269,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1746,(R Z5858 u117 117),Z1746,Z1746⟩,⟨Z2677,(R Z6894 u99 99),Z2677,Z2677⟩⟩,⟨⟨(R u7 Z303 7),Z4623,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1023,Z5391,Z1023,Z1023⟩,⟨(R u7 Z1984 7),Z6136,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2955 121),(R Z7133 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z472,(R (R Z4807 u27 27) u91 91),Z472,Z472⟩,⟨Z1196,(R (R Z5492 u27 27) u91 91),Z1196,Z1196⟩,⟨Z2255,Z6408,Z2255,Z2255⟩,⟨Z3321,Z7722,Z3321,Z3321⟩⟩,⟨⟨Z637,Z4972,Z637,Z637⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5725,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2429,(R Z6594 u116 116),Z2429,Z2429⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4330 u27 27) u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z873,Z5296,Z873,Z873⟩,⟨(R Z1791 u43 43),Z5986,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2825,Z6956,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z330 71),(R Z4678 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5410,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2046,Z6188,Z2046,Z2046⟩,⟨(R u57 Z3020 57),Z7508,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z491,Z4854,Z491,Z491⟩,⟨(R u84 Z1221 84),Z5540,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u107 (R u100 Z2277 100) 107),Z6452,(R u107 (R u100 Z2277 100) 107),(R u107 (R u100 Z2277 100) 107)⟩,⟨Z3376,(R (R Z7768 u28 28) u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u80 Z680 80),Z5019,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1581,(R Z5748 u117 117),Z1581,Z1581⟩,⟨(R u80 Z2493 80),(R Z6650 u99 99),(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3696⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4407 u117 117),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z905 84),(R (R Z5321 u27 27) u91 91),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1897,Z6028,Z1897,Z1897⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6992 u28 28),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4741,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1112,(R (R Z5435 u27 27) u91 91),Z1112,Z1112⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6248,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R Z3121 u116 116),(R Z7578 u28 28),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u140 140),(R Z4890 u117 117),(R (R (R Z572 u16 16) u28 28) u140 140),(R (R (R Z572 u16 16) u28 28) u140 140)⟩,⟨(R u121 Z1271 121),(R Z5577 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6502,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3424,(R Z7851 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z5054,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u80 Z1649 80),Z5780,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2576,(R Z6702 u116 116),Z2576,Z2576⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4215,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u80 Z801 80),Z5227,(R u80 Z801 80),(R u80 Z801 80)⟩,⟨Z1730,Z5838,Z1730,Z1730⟩,⟨(R Z2635 u179 179),(R (R Z6841 u28 28) u99 99),(R Z2635 u179 179),(R Z2635 u179 179)⟩⟩,⟨⟨Z288,Z4562,Z288,Z288⟩,⟨(R u84 Z1002 84),Z5368,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1959,Z6100,Z1959,Z1959⟩,⟨(R u57 Z2940 57),Z7087,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z450,Z4791,Z450,Z450⟩,⟨(R u71 Z1158 71),(R (R Z5470 u27 27) u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2221 107),Z6368,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R Z7650 u28 28) u116 116),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z609,Z4949,Z609,Z609⟩,⟨(R u84 Z1435 84),Z5641,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 Z2390 126),(R (R Z6552 u28 28) u104 104),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4299 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z840 65),(R Z5273 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1752 100),Z5866,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2738,Z6898,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z310 7),Z4639,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1032,Z5395,Z1032,Z1032⟩,⟨(R u7 Z1992 7),Z6148,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2959 121),Z7141,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z478,(R (R Z4811 u27 27) u91 91),Z478,Z478⟩,⟨(R Z1203 u20 20),(R (R Z5497 u27 27) u91 91),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2264 u36 36) u43 43),(R Z6422 u99 99),(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,⟨Z3326,Z7729,Z3326,Z3326⟩⟩,⟨⟨(R Z646 u69 69),Z4977,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1487,Z5732,Z1487,Z1487⟩,⟨(R u107 Z2438 107),(R Z6604 u99 99),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4346 u27 27) u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z887 u20 20),(R Z5303 u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R (R u100 (R Z1867 u99 99) 100) u104 104) u116 116),Z5996,(R (R (R u100 (R Z1867 u99 99) 100) u104 104) u116 116),(R (R (R u100 (R Z1867 u99 99) 100) u104 104) u116 116)⟩,⟨Z2832,(R Z6972 u28 28),Z2832,Z2832⟩⟩,⟨⟨Z334,Z4686,Z334,Z334⟩,⟨Z1079,(R (R Z5418 u27 27) u91 91),Z1079,Z1079⟩,⟨Z2054,(R Z6196 u28 28),Z2054,Z2054⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7522 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R Z515 u43 43),Z4863,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u84 Z1226 84),Z5548,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u100 Z2282 100),(R Z6468 u99 99),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3384,(R (R Z7780 u99 99) u116 116),Z3384,Z3384⟩⟩,⟨⟨Z687,Z5037,Z687,Z687⟩,⟨(R Z1603 u127 127),(R Z5764 u117 117),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u57 Z2509 57),Z6664,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3732⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4415,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z909,(R (R Z5325 u27 27) u91 91),Z909,Z909⟩,⟨Z1908,Z6040,Z1908,Z1908⟩,⟨Z2884,(R Z7000 u28 28),Z2884,Z2884⟩⟩,⟨⟨(R u1 Z398 1),(R Z4747 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1123 u94 94),(R (R (R Z5439 u27 27) u91 91) u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2136,Z6260,Z2136,Z2136⟩,⟨(R u126 Z3195 126),(R Z7591 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u80 Z577 80),Z4896,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1296,Z5584,Z1296,Z1296⟩,⟨Z2330,Z6512,Z2330,Z2330⟩,Z3430⟩,⟨⟨(R u71 Z742 71),Z5200,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1663 1),Z5786,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z6712 u116 116),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4030,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z751 71),(R (R Z5209 u27 27) u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1692 65),Z5821,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2610 u116 116),Z6720,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z247,Z4514,Z247,Z247⟩,⟨(R (R Z941 u20 20) u27 27),Z5338,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6056,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7016 u99 99),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z421 65),Z4773,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1129,(R (R Z5457 u27 27) u91 91),Z1129,Z1129⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6276 u104 104),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3202 126),(R Z7596 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u80 Z584 80),(R (R Z4922 u27 27) u91 91),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1316,Z5609,Z1316,Z1316⟩,⟨Z2342,Z6524,Z2342,Z2342⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4247,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u80 Z807 80),(R Z5243 u117 117),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R Z1736 u36 36),Z5844,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2662 u99 99) u116 116),Z6887,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩⟩,⟨⟨Z293,(R Z4574 u117 117),Z293,Z293⟩,⟨(R u84 Z1013 84),Z5375,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1972 u104 104),Z6120,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7107,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z457,Z4797,Z457,Z457⟩,⟨(R u71 Z1169 71),(R (R (R Z5484 u27 27) u91 91) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 (R Z2237 u99 99) 107),(R Z6384 u104 104),(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,⟨(R u126 Z3304 126),(R Z7679 u104 104),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z623,(R (R Z4956 u27 27) u91 91),Z623,Z623⟩,⟨(R u84 Z1440 84),Z5709,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u63 Z2404 63),(R Z6568 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4313 u27 27) u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z851 65),Z5287,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1757,Z5960,Z1757,Z1757⟩,⟨(R u126 Z2809 126),Z6923,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4654,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1049,Z5401,Z1049,Z1049⟩,⟨(R u71 Z2018 71),Z6160,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2964 121),(R Z7253 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z484,Z4833,Z484,Z484⟩,⟨(R u84 Z1209 84),(R (R (R Z5504 u27 27) u91 91) u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u107 (R u100 Z2270 100) 107),Z6434,(R u107 (R u100 Z2270 100) 107),(R u107 (R u100 Z2270 100) 107)⟩,⟨Z3353,(R (R Z7753 u28 28) u99 99),Z3353,Z3353⟩⟩,⟨⟨Z652,Z5007,Z652,Z652⟩,⟨(R Z1498 u94 94),Z5738,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z6632 u99 99),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4355 u27 27) u91 91) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z895,Z5310,Z895,Z895⟩,⟨Z1876,Z6008,Z1876,Z1876⟩,⟨(R u63 Z2842 63),Z6978,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4711 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R Z5425 u27 27) u91 91),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u57 Z2100 57),Z6218,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7532 u99 99),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u107 Z532 107),(R Z4879 u117 117),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u57 Z1242 57),Z5563,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u100 Z2288 100),(R Z6486 u116 116),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3412,(R (R Z7821 u99 99) u116 116),Z3412,Z3412⟩⟩,⟨⟨Z705,Z5044,Z705,Z705⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),Z5771,(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2541 121),(R Z6680 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4063 u27 27) u91 91),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u80 Z794 80),(R (R Z5215 u27 27) u91 91),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u65 Z1704 65),Z5826,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2619,(R Z6754 u28 28),Z2619,Z2619⟩⟩,⟨⟨Z267,Z4531,Z267,Z267⟩,⟨(R u84 Z947 84),(R Z5348 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1928,Z6068,Z1928,Z1928⟩,⟨(R (R Z2925 u104 104) u116 116),Z7026,(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z428 65),Z4778,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1139 7),(R (R Z5461 u27 27) u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2171,Z6292,Z2171,Z2171⟩,⟨(R u126 (R Z3210 u94 94) 126),(R Z7621 u116 116),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R u80 Z589 80),Z4935,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R Z1337 u94 94),Z5615,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2347,Z6532,Z2347,Z2347⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4263,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z811,Z5261,Z811,Z811⟩,⟨(R u100 Z1741 100),Z5850,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2667,(R Z6891 u28 28),Z2667,Z2667⟩⟩,⟨⟨(R Z297 u69 69),Z4582,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5379,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R Z1976 u104 104),(R Z6130 u28 28),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2952 121),(R (R Z7130 u28 28) u99 99),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z462,(R (R Z4803 u27 27) u91 91),Z462,Z462⟩,⟨(R u71 Z1175 71),(R (R Z5489 u27 27) u91 91),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 (R Z2241 u99 99) 107),Z6400,(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3317,(R Z7693 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z631,(R (R (R Z4962 u27 27) u91 91) u117 117),Z631,Z631⟩,⟨Z1459,(R Z5713 u117 117),Z1459,Z1459⟩,⟨(R u63 Z2417 63),(R Z6584 u104 104),(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4326 u27 27) u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z859,Z5293,Z859,Z859⟩,⟨(R Z1788 u36 36),Z5976,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u126 Z2816 126),Z6931,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4666,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1070 u69 69),Z5406,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2032,Z6168,Z2032,Z2032⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7491 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z488,Z4851,Z488,Z488⟩,⟨Z1217,Z5534,Z1217,Z1217⟩,⟨(R u107 Z2274 107),Z6446,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3372,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5016,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u63 Z1562 63),Z5744,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u80 Z2484 80),(R Z6644 u99 99),(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3690⟩⟩,⟨⟨⟨Z141,(R (R Z4362 u27 27) u91 91),Z141,Z141⟩,⟨(R u84 Z902 84),(R (R Z5317 u27 27) u91 91),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1888,Z6020,Z1888,Z1888⟩,⟨(R (R Z2872 u117 117) u127 127),Z6986,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z363 71),Z4723,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1106,(R (R Z5429 u27 27) u91 91),Z1106,Z1106⟩,⟨(R u121 Z2117 121),Z6232,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3118 u116 116),Z7545,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z550,(R Z4885 u117 117),Z550,Z550⟩,⟨(R u57 Z1254 57),(R Z5573 u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6496 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3418,(R (R Z7844 u104 104) u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u7 Z722 7),Z5049,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u80 Z1638 80),Z5776,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2556 u117 117),(R Z6688 u104 104),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4106 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u80 Z798 80),(R (R Z5219 u27 27) u91 91),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1718,(R Z5832 u117 117),Z1718,Z1718⟩,⟨Z2630,(R Z6808 u28 28),Z2630,Z2630⟩⟩,⟨⟨Z272,Z4547,Z272,Z272⟩,⟨(R u84 Z998 84),Z5365,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6084 u104 104),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R Z2929 u104 104) u116 116),Z7083,(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨Z443,Z4782,Z443,Z443⟩,⟨(R u7 Z1146 7),(R (R Z5467 u27 27) u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2186,Z6360,Z2186,Z2186⟩,⟨(R u63 Z3231 63),(R Z7643 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z596,Z4946,Z596,Z596⟩,⟨(R u84 Z1431 84),Z5630,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 Z2384 126),(R (R Z6544 u28 28) u99 99),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4290,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z828 1),Z5270,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1749 100),Z5860,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R Z2689 u20 20) u36 36),Z6895,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R u7 Z304 7),Z4627,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1025,Z5392,Z1025,Z1025⟩,⟨(R u7 Z1986 7),Z6138,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2956 121),(R Z7134 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z473,(R (R Z4808 u27 27) u91 91),Z473,Z473⟩,⟨Z1197,(R (R Z5494 u27 27) u91 91),Z1197,Z1197⟩,⟨Z2258,(R Z6410 u28 28),Z2258,Z2258⟩,⟨Z3322,(R Z7723 u104 104),Z3322,Z3322⟩⟩,⟨⟨Z638,Z4973,Z638,Z638⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5726,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2431,(R Z6596 u116 116),Z2431,Z2431⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4331 u27 27) u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z882,Z5298,Z882,Z882⟩,⟨(R u100 Z1859 100),Z5988,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2826,(R Z6957 u116 116),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z331 71),(R Z4679 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z5412 u117 117),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R Z2051 u36 36),Z6190,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7510 u116 116),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z492,Z4857,Z492,Z492⟩,⟨Z1223,Z5544,Z1223,Z1223⟩,⟨(R u107 Z2278 107),(R Z6456 u28 28),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3378,(R Z7769 u99 99),Z3378,Z3378⟩⟩,⟨⟨(R u80 Z682 80),Z5030,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1582,Z5750,Z1582,Z1582⟩,⟨(R u80 Z2499 80),(R Z6652 u99 99),(R u80 Z2499 80),(R u80 Z2499 80)⟩,Z3725⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4409,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z906 84),(R (R Z5322 u27 27) u91 91),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1898,Z6030,Z1898,Z1898⟩,⟨(R Z2876 u127 127),(R Z6995 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z387,Z4744,Z387,Z387⟩,⟨Z1114,(R (R Z5436 u27 27) u91 91),Z1114,Z1114⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6250,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R Z3123 u116 116),(R Z7588 u28 28),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u80 Z573 80),Z4891,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u121 Z1279 121),Z5578,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2323,(R Z6506 u99 99),Z2323,Z2323⟩,⟨Z3425,(R Z7852 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5193 u27 27) u91 91),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u80 Z1652 80),Z5781,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z6704 u116 116),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4223,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u80 Z803 80),Z5233,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1731,(R Z5839 u117 117),Z1731,Z1731⟩,⟨Z2652,(R (R Z6843 u28 28) u104 104),Z2652,Z2652⟩⟩,⟨⟨Z289,Z4565,Z289,Z289⟩,⟨(R u84 Z1004 84),(R Z5369 u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1960,Z6102,Z1960,Z1960⟩,⟨(R u57 Z2941 57),(R Z7088 u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z452,Z4792,Z452,Z452⟩,⟨(R u71 Z1161 71),(R (R Z5471 u27 27) u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2222 107),(R Z6374 u99 99),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R Z7651 u28 28),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z615,Z4950,Z615,Z615⟩,⟨Z1436,(R Z5643 u117 117),Z1436,Z1436⟩,⟨(R u126 Z2391 126),(R Z6554 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4302,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z843 65),Z5274,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1753 100),(R Z5869 u117 117),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z6899 u116 116),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z314 7),Z4642,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1038,Z5397,Z1038,Z1038⟩,⟨(R u7 Z1993 7),(R Z6150 u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2960 121),(R Z7217 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z479,Z4823,Z479,Z479⟩,⟨(R Z1205 u20 20),(R (R (R Z5499 u27 27) u91 91) u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2266 u36 36) u43 43),(R Z6424 u99 99),(R (R Z2266 u36 36) u43 43),(R (R Z2266 u36 36) u43 43)⟩,⟨Z3327,(R Z7735 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R Z647 u69 69),Z4985,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1490,Z5733,Z1490,Z1490⟩,⟨(R u107 Z2440 107),(R Z6612 u104 104),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3645⟩⟩,⟨⟨⟨Z88,(R (R Z4347 u27 27) u91 91),Z88,Z88⟩,⟨(R Z888 u20 20),Z5304,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R u100 (R Z1868 u99 99) 100) u116 116),Z5998,(R (R u100 (R Z1868 u99 99) 100) u116 116),(R (R u100 (R Z1868 u99 99) 100) u116 116)⟩,⟨(R u63 Z2834 63),Z6973,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u7 Z335 7),Z4687,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1082,(R (R Z5420 u27 27) u91 91),Z1082,Z1082⟩,⟨(R Z2055 u36 36),Z6200,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3071,(R Z7527 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R (R Z517 u27 27) u43 43),(R Z4864 u117 117),(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨(R u84 Z1227 84),Z5549,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u100 Z2283 100),Z6472,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3385,(R Z7781 u99 99),Z3385,Z3385⟩⟩,⟨⟨(R u80 Z689 80),(R Z5038 u117 117),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R (R Z1604 u91 91) u127 127),Z5765,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u57 Z2512 57),(R Z6666 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3752⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4439,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z910,Z5333,Z910,Z910⟩,⟨(R Z1918 u117 117),Z6046,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨Z2885,Z7001,Z2885,Z2885⟩⟩,⟨⟨(R u1 Z404 1),Z4748,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1124 u94 94),(R (R Z5440 u27 27) u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2138,Z6264,Z2138,Z2138⟩,⟨(R u126 Z3197 126),(R (R Z7592 u28 28) u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u80 Z578 80),(R Z4898 u117 117),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5600,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2332,(R Z6514 u104 104),Z2332,Z2332⟩,Z3441⟩,⟨⟨(R u71 Z745 71),Z5201,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1666 1),Z5817,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2596,Z6713,Z2596,Z2596⟩,(R (R Z3990 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4038,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u80 Z785 80),(R (R Z5211 u27 27) u91 91),(R u80 Z785 80),(R u80 Z785 80)⟩,⟨(R u65 Z1694 65),Z5823,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2611,(R Z6721 u28 28),Z2611,Z2611⟩⟩,⟨⟨Z259,Z4523,Z259,Z259⟩,⟨(R (R Z942 u20 20) u27 27),Z5342,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6058,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7022 u104 104),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z422 65),Z4774,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1132 7),(R (R Z5458 u27 27) u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6284,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3204 126),Z7597,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u80 Z585 80),Z4930,(R u80 Z585 80),(R u80 Z585 80)⟩,⟨Z1322,Z5611,Z1322,Z1322⟩,⟨Z2344,(R Z6526 u116 116),Z2344,Z2344⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4253 u27 27) u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u80 Z808 80),Z5244,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R Z1738 u36 36),Z5845,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R (R Z2663 u99 99) u116 116),Z6888,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩⟩,⟨⟨(R Z294 u69 69),(R Z4575 u117 117),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u84 Z1017 84),Z5376,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1973 u104 104),Z6124,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2949 121),(R Z7108 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z459,(R (R Z4799 u27 27) u91 91),Z459,Z459⟩,⟨(R u71 Z1171 71),(R (R Z5485 u27 27) u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2238 107),Z6392,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 Z3305 126),(R (R Z7680 u104 104) u116 116),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z625,(R (R Z4959 u27 27) u91 91),Z625,Z625⟩,⟨(R Z1443 u91 91),Z5710,(R Z1443 u91 91),(R Z1443 u91 91)⟩,⟨(R u63 Z2409 63),Z6572,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4315 u27 27) u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z853 65),(R Z5288 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1758,Z5964,Z1758,Z1758⟩,⟨(R u126 Z2812 126),(R Z6925 u99 99),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4658 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1051,Z5403,Z1051,Z1051⟩,⟨(R u71 Z2019 71),(R Z6162 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7322 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z485,(R Z4834 u117 117),Z485,Z485⟩,⟨Z1212,(R (R Z5506 u27 27) u91 91),Z1212,Z1212⟩,⟨(R u107 Z2271 107),Z6440,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3355,(R (R Z7754 u28 28) u104 104),Z3355,Z3355⟩⟩,⟨⟨Z657,(R Z5008 u117 117),Z657,Z657⟩,⟨Z1499,(R Z5739 u117 117),Z1499,Z1499⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R (R Z6634 u99 99) u104 104),(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176)⟩,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4357 u27 27) u91 91),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z897,(R (R Z5313 u27 27) u91 91),Z897,Z897⟩,⟨Z1877,(R Z6010 u104 104),Z1877,Z1877⟩,⟨Z2848,Z6979,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z344 7),(R Z4713 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R Z5426 u27 27) u91 91),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u57 Z2102 57),Z6224,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z7537 u116 116),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z540 u91 91),Z4880,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u57 Z1244 57),Z5564,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2295,(R Z6488 u116 116),Z2295,Z2295⟩,⟨Z3413,(R Z7822 u99 99),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z716 7),Z5045,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),Z5772,(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2542 121),(R (R Z6682 u104 104) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4082,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u80 Z795 80),(R (R Z5216 u27 27) u91 91),(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R Z1706 u99 99),(R Z5828 u117 117),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2620,Z6767,Z2620,Z2620⟩⟩,⟨⟨Z268,(R Z4539 u117 117),Z268,Z268⟩,⟨(R u84 Z950 84),Z5349,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1937,(R Z6076 u99 99),Z1937,Z1937⟩,⟨(R Z2926 u116 116),(R (R Z7029 u104 104) u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u65 Z430 65),Z4779,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1141 7),(R (R Z5462 u27 27) u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2177,Z6354,Z2177,Z2177⟩,⟨(R u63 Z3228 63),Z7622,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u80 Z590 80),(R (R Z4937 u27 27) u91 91),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨Z1338,Z5626,Z1338,Z1338⟩,⟨(R u126 Z2377 126),(R Z6534 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4269,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z814 1),(R Z5264 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1743,Z5854,Z1743,Z1743⟩,⟨Z2668,Z6892,Z2668,Z2668⟩⟩,⟨⟨(R Z298 u69 69),Z4583,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5380,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1977,(R Z6132 u28 28),Z1977,Z1977⟩,⟨(R u121 Z2953 121),(R Z7131 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z467,(R (R Z4805 u27 27) u91 91),Z467,Z467⟩,⟨Z1182,(R (R (R Z5490 u27 27) u91 91) u117 117),Z1182,Z1182⟩,⟨Z2242,Z6404,Z2242,Z2242⟩,⟨Z3318,(R (R Z7695 u28 28) u116 116),Z3318,Z3318⟩⟩,⟨⟨Z632,(R (R Z4963 u27 27) u91 91),Z632,Z632⟩,⟨Z1461,Z5714,Z1461,Z1461⟩,⟨(R Z2423 u43 43),Z6586,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4327 u27 27) u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z864,(R Z5294 u117 117),Z864,Z864⟩,⟨(R (R Z1789 u36 36) u43 43),Z5980,(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨(R u126 Z2818 126),Z6947,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4667,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z5408 u117 117),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z2044,Z6180,Z2044,Z2044⟩,⟨Z3018,Z7492,Z3018,Z3018⟩⟩,⟨⟨Z489,Z4852,Z489,Z489⟩,⟨(R u84 Z1219 84),Z5537,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u107 Z2275 107),Z6448,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3373,(R (R Z7762 u28 28) u104 104),Z3373,Z3373⟩⟩,⟨⟨(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R Z5017 u117 117),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R u63 Z1563 63),Z5745,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u80 Z2487 80),(R (R Z6646 u99 99) u116 116),(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3691⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4371,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z903 84),(R (R Z5319 u27 27) u91 91),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1893,(R Z6022 u116 116),Z1893,Z1893⟩,⟨(R (R Z2873 u117 117) u127 127),Z6988,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z4736 u27 27) u91 91),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1108,(R (R Z5432 u27 27) u91 91),Z1108,Z1108⟩,⟨(R u121 Z2119 121),Z6240,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3119 u116 116),(R Z7558 u104 104),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z555,Z4886,Z555,Z555⟩,⟨(R u121 Z1268 121),Z5574,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6498,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3420,(R Z7845 u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u7 Z723 7),(R Z5051 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u80 Z1640 80),Z5777,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2560,(R Z6694 u116 116),Z2560,Z2560⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4107 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u80 Z799 80),(R (R Z5220 u27 27) u91 91),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1720,(R Z5833 u117 117),Z1720,Z1720⟩,⟨Z2632,Z6818,Z2632,Z2632⟩⟩,⟨⟨Z286,Z4558,Z286,Z286⟩,⟨(R u84 Z999 84),Z5366,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6092,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R (R Z2930 u104 104) u116 116),Z7084,(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨Z444,(R (R Z4784 u27 27) u91 91),Z444,Z444⟩,⟨(R u7 Z1148 7),(R (R Z5468 u27 27) u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2187,(R Z6362 u28 28),Z2187,Z2187⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R Z7647 u28 28) u104 104),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z599,Z4947,Z599,Z599⟩,⟨Z1432,Z5636,Z1432,Z1432⟩,⟨(R u126 Z2386 126),(R Z6548 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4291,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z830 1),Z5271,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u100 Z1750 100),(R Z5863 u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z6896 u104 104),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4634 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1027,(R Z5393 u117 117),Z1027,Z1027⟩,⟨(R u7 Z1987 7),(R Z6142 u99 99),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2957 121),(R (R Z7135 u28 28) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z476,(R (R (R Z4809 u27 27) u91 91) u117 117),Z476,Z476⟩,⟨Z1198,(R (R (R Z5495 u27 27) u91 91) u117 117),Z1198,Z1198⟩,⟨Z2261,(R Z6412 u28 28),Z2261,Z2261⟩,⟨Z3323,(R (R Z7725 u104 104) u116 116),Z3323,Z3323⟩⟩,⟨⟨Z641,(R Z4975 u117 117),Z641,Z641⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5727,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u107 Z2432 107),Z6598,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4342 u27 27) u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z884,(R Z5299 u117 117),Z884,Z884⟩,⟨(R (R (R u100 (R Z1865 u99 99) 100) u104 104) u116 116),(R Z5990 u28 28),(R (R (R u100 (R Z1865 u99 99) 100) u104 104) u116 116),(R (R (R u100 (R Z1865 u99 99) 100) u104 104) u116 116)⟩,⟨(R u63 Z2827 63),(R Z6961 u28 28),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z332 71),Z4682,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1076,(R Z5413 u117 117),Z1076,Z1076⟩,⟨(R Z2052 u36 36),Z6192,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z3046 121),Z7518,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z493,Z4860,Z493,Z493⟩,⟨Z1224,Z5545,Z1224,Z1224⟩,⟨(R u100 Z2279 100),Z6460,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3380,Z7775,Z3380,Z3380⟩⟩,⟨⟨Z683,(R Z5032 u117 117),Z683,Z683⟩,⟨(R (R Z1601 u91 91) u127 127),Z5761,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R Z2501 u104 104),(R Z6654 u104 104),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3727⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4411,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z907,(R (R (R Z5323 u27 27) u91 91) u117 117),Z907,Z907⟩,⟨Z1899,Z6032,Z1899,Z1899⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z6996 u28 28) u104 104),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z389 1),Z4745,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1118,(R (R Z5437 u27 27) u91 91),Z1118,Z1118⟩,⟨(R u121 Z2126 121),Z6252,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7589 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z574,Z4892,Z574,Z574⟩,⟨(R u121 Z1280 121),(R Z5581 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2325,(R Z6508 u99 99),Z2325,Z2325⟩,Z3427⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z5197,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R Z1654 u94 94),(R Z5783 u117 117),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6708,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4239 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u80 Z804 80),Z5237,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1732,Z5840,Z1732,Z1732⟩,⟨Z2657,(R Z6844 u28 28),Z2657,Z2657⟩⟩,⟨⟨Z290,Z4566,Z290,Z290⟩,⟨(R u84 Z1007 84),Z5370,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1968,Z6104,Z1968,Z1968⟩,⟨(R u57 Z2945 57),(R Z7090 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z453,Z4793,Z453,Z453⟩,⟨(R u71 Z1163 71),(R (R Z5481 u27 27) u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2228 107),(R Z6376 u99 99),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3301 126),Z7652,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z618,(R (R Z4952 u27 27) u91 91),Z618,Z618⟩,⟨(R u84 Z1437 84),Z5644,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u126 Z2393 126),(R Z6560 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4303,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z845 65),Z5275,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1754 100),Z5954,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6900,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z315 7),Z4643,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1044,Z5398,Z1044,Z1044⟩,⟨(R u7 Z1995 7),(R Z6152 u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2961 121),(R Z7225 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z481,Z4824,Z481,Z481⟩,⟨Z1206,(R (R Z5500 u27 27) u91 91),Z1206,Z1206⟩,⟨(R (R Z2267 u36 36) u43 43),Z6428,(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,⟨Z3328,(R Z7737 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R Z649 u69 69),(R Z4987 u117 117),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R Z1495 u94 94),(R Z5734 u117 117),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2451 u127 127),Z6620,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3647⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4349 u27 27) u91 91),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z891 84),Z5305,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R (R u100 (R Z1869 u99 99) 100) u104 104) u116 116),(R Z6002 u99 99),(R (R (R u100 (R Z1869 u99 99) 100) u104 104) u116 116),(R (R (R u100 (R Z1869 u99 99) 100) u104 104) u116 116)⟩,⟨(R u63 Z2836 63),Z6974,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4694 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1088,(R (R Z5421 u27 27) u91 91),Z1088,Z1088⟩,⟨(R Z2056 u36 36),(R Z6208 u99 99),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z3079,(R (R Z7529 u28 28) u116 116),Z3079,Z3079⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z4865,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨Z1228,Z5560,Z1228,Z1228⟩,⟨Z2284,(R Z6474 u104 104),Z2284,Z2284⟩,⟨Z3386,Z7786,Z3386,Z3386⟩⟩,⟨⟨(R u80 Z691 80),Z5040,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R (R Z1605 u91 91) u127 127),Z5768,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u57 Z2516 57),(R Z6668 u116 116),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3753⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4443,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z915,Z5334,Z915,Z915⟩,⟨(R Z1919 u69 69),Z6048,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2888,(R Z7002 u99 99),Z2888,Z2888⟩⟩,⟨⟨(R u1 Z405 1),Z4749,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1126 u94 94),(R (R Z5441 u27 27) u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2140,(R Z6268 u99 99),Z2140,Z2140⟩,⟨(R u126 Z3198 126),(R Z7593 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z581,(R Z4899 u117 117),Z581,Z581⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5602,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2334,(R Z6516 u104 104),Z2334,Z2334⟩,Z3443⟩,⟨⟨(R u71 Z746 71),Z5202,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1668 1),Z5818,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2605,Z6717,Z2605,Z2605⟩,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4042,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u80 Z787 80),(R (R Z5212 u27 27) u91 91),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u65 Z1695 65),(R Z5824 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2612 u116 116),Z6725,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z263,Z4526,Z263,Z263⟩,⟨(R Z943 u27 27),Z5344,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1924,Z6060,Z1924,Z1924⟩,⟨Z2908,Z7024,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z424 65),Z4776,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1135 7),(R (R Z5459 u27 27) u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6286 u116 116),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3205 126),(R Z7603 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z586,Z4931,Z586,Z586⟩,⟨Z1328,Z5612,Z1328,Z1328⟩,⟨Z2345,(R Z6528 u116 116),Z2345,Z2345⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4254 u27 27) u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u80 Z809 80),Z5245,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u100 Z1739 100),(R Z5847 u117 117),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R Z2664 u99 99) u116 116),Z6889,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩⟩,⟨⟨(R Z295 u69 69),Z4577,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5377,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z1974 u104 104),Z6126,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2950 121),(R Z7118 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z460,(R (R Z4800 u27 27) u91 91),Z460,Z460⟩,⟨(R u71 Z1172 71),(R (R Z5486 u27 27) u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 (R Z2239 u99 99) 107),(R Z6394 u116 116),(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,⟨(R u126 Z3306 126),(R Z7687 u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z628,(R (R Z4960 u27 27) u91 91),Z628,Z628⟩,⟨Z1447,Z5711,Z1447,Z1447⟩,⟨(R u63 Z2411 63),(R Z6576 u99 99),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4319 u27 27) u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z854 65),Z5290,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1763,Z5968,Z1763,Z1763⟩,⟨(R u126 Z2813 126),Z6926,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4659 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1054,(R Z5404 u117 117),Z1054,Z1054⟩,⟨(R u71 Z2023 71),(R Z6164 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7336 u99 99),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z486,Z4835,Z486,Z486⟩,⟨(R u84 Z1213 84),(R Z5517 u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u107 Z2272 107),(R Z6442 u116 116),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3357,(R Z7755 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),Z5010,(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1553,Z5740,Z1553,Z1553⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R (R Z6636 u99 99) u104 104),(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176)⟩,Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4358 u27 27) u91 91),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z899,(R (R Z5314 u27 27) u91 91),Z899,Z899⟩,⟨Z1879,(R Z6012 u104 104),Z1879,Z1879⟩,⟨Z2857,(R Z6980 u116 116),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z361 71),(R Z4714 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1103,(R (R (R Z5427 u27 27) u91 91) u117 117),Z1103,Z1103⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6226 u116 116),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3104,(R Z7539 u99 99),Z3104,Z3104⟩⟩,⟨⟨Z546,Z4883,Z546,Z546⟩,⟨(R u57 Z1245 57),Z5566,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2310,Z6492,Z2310,Z2310⟩,⟨Z3415,(R (R Z7832 u99 99) u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z719 7),(R Z5047 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),Z5774,(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2547 121),(R (R Z6684 u104 104) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4094,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u80 Z796 80),(R (R Z5217 u27 27) u91 91),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨Z1712,Z5829,Z1712,Z1712⟩,⟨Z2621,Z6794,Z2621,Z2621⟩⟩,⟨⟨Z269,Z4543,Z269,Z269⟩,⟨(R Z969 u91 91),Z5350,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6080,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R (R Z2927 u104 104) u116 116),(R Z7036 u116 116),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4780 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1143 7),(R (R Z5465 u27 27) u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2183,Z6356,Z2183,Z2183⟩,⟨(R u63 Z3229 63),Z7639,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u80 Z591 80),Z4941,(R u80 Z591 80),(R u80 Z591 80)⟩,⟨(R Z1339 u94 94),Z5627,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u126 Z2380 126),(R Z6536 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3500⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4274,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u1 Z817 1),Z5266,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1744,Z5855,Z1744,Z1744⟩,⟨Z2671,Z6893,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z302 7),Z4622,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5390,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1981 7),Z6134,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2954 121),(R (R Z7132 u28 28) u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z470,(R (R Z4806 u27 27) u91 91),Z470,Z470⟩,⟨Z1184,(R (R Z5491 u27 27) u91 91),Z1184,Z1184⟩,⟨Z2254,Z6406,Z2254,Z2254⟩,⟨Z3319,(R Z7696 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z635,(R (R Z4964 u27 27) u91 91),Z635,Z635⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5715,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u107 Z2428 107),Z6592,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4329 u27 27) u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z869,Z5295,Z869,Z869⟩,⟨(R (R Z1790 u36 36) u43 43),Z5984,(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨(R Z2821 u117 117),Z6955,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 Z329 71),Z4674,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1073 u69 69) u117 117),Z5409,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨Z2045,Z6184,Z2045,Z2045⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7504,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z490,Z4853,Z490,Z490⟩,⟨(R u84 Z1220 84),(R Z5538 u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u107 (R u100 Z2276 100) 107),Z6450,(R u107 (R u100 Z2276 100) 107),(R u107 (R u100 Z2276 100) 107)⟩,⟨Z3375,(R Z7765 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u80 Z679 80),Z5018,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u63 Z1569 63),(R Z5747 u117 117),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u80 Z2490 80),(R (R Z6648 u99 99) u116 116),(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z3694⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4391,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z904 84),(R (R Z5320 u27 27) u91 91),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1894,(R Z6024 u116 116),Z1894,Z1894⟩,⟨(R Z2874 u117 117),(R Z6990 u116 116),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 Z366 71),Z4740,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1109,(R (R Z5433 u27 27) u91 91),Z1109,Z1109⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6244,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3120,(R Z7568 u28 28),Z3120,Z3120⟩⟩,⟨⟨Z561,Z4889,Z561,Z561⟩,⟨(R u121 Z1270 121),Z5575,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6500,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3422,(R (R Z7848 u104 104) u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z725 7),(R Z5052 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u80 Z1642 80),(R Z5779 u117 117),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2564,Z6698,Z2564,Z2564⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4115,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u80 Z800 80),Z5224,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1729,Z5835,Z1729,Z1729⟩,⟨(R Z2634 u179 179),(R Z6839 u28 28),(R Z2634 u179 179),(R Z2634 u179 179)⟩⟩,⟨⟨Z287,Z4559,Z287,Z287⟩,⟨(R u84 Z1001 84),Z5367,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1957,(R Z6094 u116 116),Z1957,Z1957⟩,⟨(R u57 Z2939 57),(R Z7085 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z446,Z4788,Z446,Z446⟩,⟨(R u7 Z1149 7),(R (R (R Z5469 u27 27) u91 91) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2188,(R Z6364 u28 28),Z2188,Z2188⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R Z7648 u28 28),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z606,(R Z4948 u117 117),Z606,Z606⟩,⟨(R u84 Z1434 84),(R Z5639 u117 117),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u126 Z2388 126),(R (R Z6550 u28 28) u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4298 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z833 u145 145),Z5272,(R Z833 u145 145),(R Z833 u145 145)⟩,⟨(R u100 Z1751 100),(R Z5864 u117 117),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2735,Z6897,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z309 7),(R Z4635 u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1030,Z5394,Z1030,Z1030⟩,⟨(R u7 Z1990 7),(R Z6144 u99 99),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2958 121),(R Z7136 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z477,(R (R Z4810 u27 27) u91 91),Z477,Z477⟩,⟨Z1202,(R (R Z5496 u27 27) u91 91),Z1202,Z1202⟩,⟨(R (R Z2263 u36 36) u43 43),Z6416,(R (R Z2263 u36 36) u43 43),(R (R Z2263 u36 36) u43 43)⟩,⟨Z3325,(R Z7728 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z644,Z4976,Z644,Z644⟩,⟨Z1484,Z5730,Z1484,Z1484⟩,⟨(R u107 Z2434 107),Z6600,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4345 u27 27) u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z885 u20 20),Z5301,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R u100 (R Z1866 u99 99) 100) u104 104),(R Z5992 u28 28),(R (R u100 (R Z1866 u99 99) 100) u104 104),(R (R u100 (R Z1866 u99 99) 100) u104 104)⟩,⟨(R u63 Z2830 63),Z6965,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4683,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1077,Z5415,Z1077,Z1077⟩,⟨(R Z2053 u36 36),(R Z6194 u28 28),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7520 u116 116),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R Z514 u27 27),Z4862,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u84 Z1225 84),(R Z5547 u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2281,Z6464,Z2281,Z2281⟩,⟨Z3382,(R Z7776 u99 99),Z3382,Z3382⟩⟩,⟨⟨Z685,Z5036,Z685,Z685⟩,⟨(R (R Z1602 u91 91) u127 127),Z5762,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2507,(R Z6656 u104 104),Z2507,Z2507⟩,Z3729⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4413,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z908,(R (R Z5324 u27 27) u91 91),Z908,Z908⟩,⟨Z1902,Z6036,Z1902,Z1902⟩,⟨Z2878,(R (R Z6999 u28 28) u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z392 1),Z4746,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1121,(R (R Z5438 u27 27) u91 91),Z1121,Z1121⟩,⟨(R u121 Z2128 121),(R Z6256 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z7590 u28 28) u99 99),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z575,Z4895,Z575,Z575⟩,⟨Z1288,(R Z5582 u117 117),Z1288,Z1288⟩,⟨Z2326,Z6510,Z2326,Z2326⟩,Z3428⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5198,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1659,(R Z5784 u117 117),Z1659,Z1659⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6710 u116 116),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4243,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u80 Z805 80),Z5239,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R Z1734 u36 36),Z5841,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2660 u99 99) u116 116),Z6884,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩⟩,⟨⟨Z291,Z4567,Z291,Z291⟩,⟨(R u84 Z1008 84),Z5371,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1969,Z6114,Z1969,Z1969⟩,⟨(R u57 Z2946 57),Z7092,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z454,Z4794,Z454,Z454⟩,⟨(R u71 Z1165 71),(R (R Z5482 u27 27) u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2234 107),Z6380,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3302 126),(R Z7653 u99 99),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z620,(R (R Z4953 u27 27) u91 91),Z620,Z620⟩,⟨(R u84 Z1438 84),(R Z5647 u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u126 Z2394 126),(R (R Z6562 u28 28) u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4306,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z847 65),Z5285,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1755,Z5956,Z1755,Z1755⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6919,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z316 7),Z4650,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1046,(R Z5399 u117 117),Z1046,Z1046⟩,⟨(R u7 Z1996 7),Z6154,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2962 121),(R Z7248 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z482,Z4830,Z482,Z482⟩,⟨(R Z1207 u20 20),(R (R Z5501 u27 27) u91 91),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2268 u36 36),(R Z6430 u104 104),(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3351,(R (R Z7739 u28 28) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R Z650 u69 69),Z4989,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1496 u94 94),Z5735,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2454,(R Z6622 u116 116),Z2454,Z2454⟩,Z3649⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4350 u27 27) u91 91),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z892 84),(R Z5307 u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R Z6004 u99 99),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R u63 Z2839 63),(R Z6975 u99 99),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u7 Z338 7),Z4698,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z5423 u27 27) u91 91),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2083,Z6212,Z2083,Z2083⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z7530 u28 28),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u107 Z523 107),Z4866,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1232,Z5561,Z1232,Z1232⟩,⟨(R u100 Z2285 100),(R Z6476 u104 104),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3388,(R Z7796 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u80 Z693 80),Z5042,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1606,Z5769,Z1606,Z1606⟩,⟨(R u57 Z2518 57),Z6672,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4455 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z938 u20 20) u27 27),(R Z5336 u117 117),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6052,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2897,Z7003,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z415 65),Z4768,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1127 u94 94),(R (R Z5454 u27 27) u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2145,Z6270,Z2145,Z2145⟩,⟨(R u126 Z3200 126),(R Z7594 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z582,Z4901,Z582,Z582⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5604 u117 117),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2336,Z6518,Z2336,Z2336⟩,Z3445⟩,⟨⟨(R u71 Z748 71),(R Z5204 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1672 1),(R Z5819 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2607 u116 116),Z6718,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z4022⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38966 ok38966)
