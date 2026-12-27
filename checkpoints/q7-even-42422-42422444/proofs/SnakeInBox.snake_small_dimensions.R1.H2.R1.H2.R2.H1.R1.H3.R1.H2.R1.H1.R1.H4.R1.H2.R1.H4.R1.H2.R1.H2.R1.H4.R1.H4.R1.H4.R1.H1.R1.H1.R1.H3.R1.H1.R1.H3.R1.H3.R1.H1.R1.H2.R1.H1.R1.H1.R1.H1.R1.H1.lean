import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s37912 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 85771235573788) (lf 111062486171696) (lf 57349)) (node (lf 10625612834976808796184) (lf 9150503880653881835548) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 117111747322053) (lf 8855419050058031251528) (lf 117111747322053) (lf 117111747322053)) (node (lf 1974501) (lf 2056262) (lf 1974501) (lf 1974501))) (node (node (lf 13490004101) (lf 1116992772206690358) (lf 13490004101) (lf 13490004101)) (node (lf 1351817) (lf 1035922479409578028) (lf 1351817) (lf 1351817)) (node (lf 43985633050636) (lf 1026943867457142880) (lf 43985633050636) (lf 43985633050636)) (node (lf 811059) (lf 8191029983444245594120) (lf 811059) (lf 811059))) (node (node (lf 5570256915) (lf 1035947767908483083) (lf 5570256915) (lf 5570256915)) (node (lf 1369129474381430828) (lf 8265006136212335362102) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1728595) (lf 134699570216972) (lf 1728595) (lf 1728595)) (node (lf 3195139) (lf 882782497476739084) (lf 3195139) (lf 3195139))) (node (node (lf 84122707067016) (lf 7379562404179991855128) (lf 84122707067016) (lf 84122707067016)) (node (lf 34088820293674) (lf 116555346772026) (lf 34088820293674) (lf 34088820293674)) (node (lf 15101321435) (lf 138001863180320) (lf 15101321435) (lf 15101321435)) (node (lf 3277119) (lf 130852219371546) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597573) (lf 810742494416699403) (lf 14898937926) (lf 1597573)) (node (lf 12013887651) (lf 9150620974244193681436) (lf 12013887651) (lf 12013887651)) (node (lf 12027736542807803314182) (lf 9150666034429723279432) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16175177933) (lf 1130514569895690302) (lf 16175177933) (lf 16175177933))) (node (node (lf 42334217805837) (lf 136348770959418) (lf 42334217805837) (lf 42334217805837)) (node (lf 95669055742090) (lf 9150449850652492824628) (lf 95669055742090) (lf 95669055742090)) (node (lf 5436465227) (lf 1117019159479009382) (lf 5436465227) (lf 5436465227)) (node (lf 1859763) (lf 9127526408) (lf 1859763) (lf 1859763))) (node (node (lf 46732801155093) (lf 1035953265466703883) (lf 46732801155093) (lf 46732801155093)) (node (lf 132503030833297) (lf 8265096208204882935862) (lf 132503030833297) (lf 132503030833297)) (node (lf 46734747664404) (lf 16845537300) (lf 46734747664404) (lf 46734747664404)) (node (lf 3244301) (lf 9932374036) (lf 3244301) (lf 3244301))) (node (node (lf 85232590957989897410068490) (lf 8412670144302153367576) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 96111964126363120197550110) (lf 1080990361923141690) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332220182560) (lf 1130507971080994852) (lf 53332220182560) (lf 53332220182560)) (node (lf 3211601) (lf 720928) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4630585349) (lf 1080958476085461003) (lf 8781560010671462629438) (lf 4630585349)) (node (lf 12148121765) (lf 94565114003500) (lf 12148121765) (lf 12148121765)) (node (lf 114912455598217) (lf 8486484175180238897236) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449960495) (lf 138002668585030) (lf 7449960495) (lf 7449960495))) (node (node (lf 385055) (lf 1080969472745799744) (lf 385055) (lf 385055)) (node (lf 130303739076749) (lf 8855392017465150701620) (lf 130303739076749) (lf 130303739076749)) (node (lf 1071978771065200842) (lf 1103478674856214536) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 16577781943) (lf 81373255860236) (lf 16577781943) (lf 16577781943))) (node (node (lf 99516339626117) (lf 7379400274593406222360) (lf 99516339626117) (lf 99516339626117)) (node (lf 12282388643) (lf 9150611981338590085174) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769429) (lf 1130507970141470742) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227927) (lf 999880487445659668) (lf 3227927) (lf 3227927))) (node (node (lf 15944663597068) (lf 774704901707366428) (lf 15944663597068) (lf 15944663597068)) (node (lf 12953567408) (lf 954868681233039424) (lf 12953567408) (lf 12953567408)) (node (lf 15504007331) (lf 1130514568285077542) (lf 15504007331) (lf 15504007331)) (node (lf 3252619) (lf 855774095059959844) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221798021) (lf 1116991671687872523) (lf 13221798021) (lf 13221798021)) (node (lf 88859811120685952352403462) (lf 9150503889449974857772) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410416439491) (lf 1117009263874359380) (lf 120410416439491) (lf 120410416439491)) (node (lf 7583957040) (lf 138004682096728) (lf 7583957040) (lf 7583957040))) (node (node (lf 1695903) (lf 1035940071326973963) (lf 1695903) (lf 1695903)) (node (lf 7449600047) (lf 1116991671688314932) (lf 7449600047) (lf 7449600047)) (node (lf 132506252353743) (lf 1130525561388253192) (lf 132506252353743) (lf 132506252353743)) (node (lf 7986864191) (lf 93467883945996) (lf 7986864191) (lf 7986864191))) (node (node (lf 12282175639) (lf 8264952076524132401176) (lf 12282175639) (lf 12282175639)) (node (lf 65425170161687) (lf 981894675969933370) (lf 65425170161687) (lf 65425170161687)) (node (lf 51683154083914) (lf 1130511268944838682) (lf 51683154083914) (lf 51683154083914)) (node (lf 3211559) (lf 765696601867157530) (lf 3211559) (lf 3211559))) (node (node (lf 4228112407) (lf 981870486714007580) (lf 4228112407) (lf 4228112407)) (node (lf 14161633475) (lf 8855473088855513284672) (lf 14161633475) (lf 14161633475)) (node (lf 531485236082262086) (lf 1130534359763107882) (lf 531485236082262086) (lf 531485236082262086)) (node (lf 900803497418096664) (lf 8781505954281794551846) (lf 900803497418096664) (lf 900803497418096664))))) (node (node (node (node (lf 155655) (lf 900805696709787676) (lf 107764890763326) (lf 155655)) (node (lf 1335331) (lf 8265123215508996046876) (lf 1335331) (lf 1335331)) (node (lf 125908377247941) (lf 1008916274808094792) (lf 125908377247941) (lf 125908377247941)) (node (lf 2040049) (lf 16846028880) (lf 2040049) (lf 2040049))) (node (node (lf 7379382255801213173892) (lf 105562444922938) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 25841543503907) (lf 1116987273641803820) (lf 25841543503907) (lf 25841543503907)) (node (lf 112713566560397) (lf 8855473106447699329120) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056437) (lf 8191047997842755108872) (lf 2056437) (lf 2056437))) (node (node (lf 14161191059) (lf 119856096428122) (lf 14161191059) (lf 14161191059)) (node (lf 1369155863667154988) (lf 8855301946572114755638) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 14698586323) (lf 134699570364428) (lf 14698586323) (lf 14698586323)) (node (lf 3260675) (lf 909804096448970764) (lf 3260675) (lf 3260675))) (node (node (lf 10268885128) (lf 7822320290746845429784) (lf 10268885128) (lf 10268885128)) (node (lf 1564735) (lf 1026940568519524410) (lf 1564735) (lf 1564735)) (node (lf 15101321375) (lf 138002265882656) (lf 15101321375) (lf 15101321375)) (node (lf 3227973) (lf 8781505947684724785178) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597575) (lf 94567328596012) (lf 13959364688) (lf 1597575)) (node (lf 29140078338083) (lf 8264952087519248678956) (lf 29140078338083) (lf 29140078338083)) (node (lf 44535120453701) (lf 9150539935839179931724) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906480301) (lf 1130525565012131902) (lf 15906480301) (lf 15906480301))) (node (node (lf 9887797121271134789642) (lf 954868679756480523) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 26941055131685) (lf 8412616116499787612212) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214727) (lf 1130480481410842632) (lf 5302214727) (lf 5302214727)) (node (lf 2007269) (lf 855758700689211400) (lf 2007269) (lf 2007269))) (node (node (lf 83418980732527781374738436) (lf 1117018060974129252) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8855301943827497320592) (lf 9150539923744552026166) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 134154714497172) (lf 137998641971220) (lf 134154714497172) (lf 134154714497172)) (node (lf 3162383) (lf 7453223277486374420500) (lf 3162383) (lf 3162383))) (node (node (lf 711654513434574986) (lf 9150566928849641881624) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 105565935550638) (lf 1117024657037197370) (lf 105565935550638) (lf 105565935550638)) (node (lf 17181712606) (lf 1130514568150859812) (lf 17181712606) (lf 17181712606)) (node (lf 3178841) (lf 104459510726688) (lf 3178841) (lf 3178841)))) (node (node (node (lf 2483200005) (lf 864790093561856052) (lf 999903577189843006) (lf 2483200005)) (node (lf 15369412773) (lf 8043645201829859950636) (lf 15369412773) (lf 15369412773)) (node (lf 1663051) (lf 8412724220483030745172) (lf 1663051) (lf 1663051)) (node (lf 132507192058031) (lf 134706147213382) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1187979) (lf 1116998270033264704) (lf 1187979) (lf 1187979)) (node (lf 1062944631225090188) (lf 9150566944242804670516) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750395977) (lf 1103486371437723656) (lf 53331750395977) (lf 53331750395977)) (node (lf 991350) (lf 6272586616372495335436) (lf 991350) (lf 991350))) (node (node (lf 6641530511650192507012) (lf 8855139800492854706200) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3557179428) (lf 1116992771199942710) (lf 3557179428) (lf 3557179428)) (node (lf 66526426865689) (lf 1130517865746268182) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162395) (lf 82469277925398) (lf 3162395) (lf 3162395))) (node (node (lf 10537353364) (lf 9150359765465805717532) (lf 10537353364) (lf 10537353364)) (node (lf 17181450416) (lf 8486484164185122619456) (lf 17181450416) (lf 17181450416)) (node (lf 6778798148) (lf 1130534359494672422) (lf 6778798148) (lf 6778798148)) (node (lf 85771235328007) (lf 93469628776486) (lf 85771235328007) (lf 85771235328007)))) (node (node (node (lf 319495) (lf 864791193073483830) (lf 319495) (lf 319495)) (node (lf 12282355879) (lf 8486457131592242069548) (lf 12282355879) (lf 12282355879)) (node (lf 981897982156300426) (lf 8855446081551400173658) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16175194289) (lf 5534689829625983565832) (lf 16175194289) (lf 16175194289))) (node (node (lf 11879456909) (lf 1117004865827602439) (lf 11879456909) (lf 11879456909)) (node (lf 16040468655) (lf 918834384642457654) (lf 16040468655) (lf 16040468655)) (node (lf 132506252353741) (lf 1130485979237498892) (lf 132506252353741) (lf 132506252353741)) (node (lf 7919747134) (lf 8191120057635816423436) (lf 7919747134) (lf 7919747134))) (node (node (lf 1253401) (lf 9150395792063801491480) (lf 1253401) (lf 1253401)) (node (lf 100617327796375) (lf 109958276907066) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245066907) (lf 137999044771866) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326247) (lf 91269800181786) (lf 3326247) (lf 3326247))) (node (node (lf 12819095707) (lf 7379562406379015110684) (lf 12819095707) (lf 12819095707)) (node (lf 55530505150531) (lf 9150666030031676768320) (lf 55530505150531) (lf 55530505150531)) (node (lf 16040911015) (lf 1130511270421233712) (lf 16040911015) (lf 16040911015)) (node (lf 1008889888743620632) (lf 114360618450986) (lf 1008889888743620632) (lf 1008889888743620632))))) (node (node (node (node (lf 286739) (lf 981870486713761803) (lf 12751405118) (lf 286739)) (node (lf 3422904355) (lf 9150566931048665137180) (lf 3422904355) (lf 3422904355)) (node (lf 8412670172896167502018) (lf 1026930673317609544) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61030076801099) (lf 16846143582) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 352267) (lf 125351036928011) (lf 352267) (lf 352267)) (node (lf 58827831877675) (lf 900818886352912436) (lf 58827831877675) (lf 58827831877675)) (node (lf 130306155323533) (lf 9150666047623862812768) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056439) (lf 91268592222216) (lf 2056439) (lf 2056439))) (node (node (lf 14161240211) (lf 1035951068658057312) (lf 14161240211) (lf 14161240211)) (node (lf 12953460911) (lf 8412616117599299239990) (lf 12953460911) (lf 12953460911)) (node (lf 1728707) (lf 1130485979774369812) (lf 1728707) (lf 1728707)) (node (lf 3178761) (lf 675621310113693716) (lf 3178761) (lf 3178761))) (node (node (lf 50029859676187) (lf 900803495471939608) (lf 50029859676187) (lf 50029859676187)) (node (lf 35738356211759) (lf 1117012562409111610) (lf 35738356211759) (lf 35738356211759)) (node (lf 1843297) (lf 138003608223776) (lf 1843297) (lf 1843297)) (node (lf 3227975) (lf 11140382752) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335443) (lf 954857688331354156) (lf 130856782774366) (lf 1335443)) (node (lf 10773132750418740527108) (lf 7379517379178834346028) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 44535120453641) (lf 8486511192379956658252) (lf 44535120453641) (lf 44535120453641)) (node (lf 7584211051) (lf 1130514570298343492) (lf 7584211051) (lf 7584211051))) (node (node (lf 95118293049477) (lf 1008911876090232839) (lf 95118293049477) (lf 95118293049477)) (node (lf 26391299309604) (lf 9150485879449511854132) (lf 26391299309604) (lf 26391299309604)) (node (lf 7449731143) (lf 1130488177992351752) (lf 7449731143) (lf 7449731143)) (node (lf 991351) (lf 8781505937789120135176) (lf 991351) (lf 991351))) (node (node (lf 117108525670547) (lf 1080990361923141643) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557187619) (lf 9150566945342316298294) (lf 3557187619) (lf 3557187619)) (node (lf 16577716375) (lf 1130488178931875862) (lf 16577716375) (lf 16577716375)) (node (lf 3293455) (lf 9932685332) (lf 3293455) (lf 3293455))) (node (node (lf 981871590588432522) (lf 9150593950447406153752) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 105015575691422) (lf 900825485704495168) (lf 105015575691422) (lf 105015575691422)) (node (lf 6913040483) (lf 1130496976098770982) (lf 6913040483) (lf 6913040483)) (node (lf 3342681) (lf 130849266401312) (lf 3342681) (lf 3342681)))) (node (node (node (lf 10000343173) (lf 981883684142137396) (lf 936856480538820676) (lf 10000343173)) (node (lf 125906229436549) (lf 7822320301741961707564) (lf 125906229436549) (lf 125906229436549)) (node (lf 58829979607107) (lf 8486529211176512684116) (lf 58829979607107) (lf 58829979607107)) (node (lf 131957436039342) (lf 138002265997386) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1695889) (lf 1035937874518523976) (lf 1695889) (lf 1695889)) (node (lf 3288719399) (lf 8855446060660679245876) (lf 3288719399) (lf 3288719399)) (node (lf 12396644407632502292552) (lf 134699301781512) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 2056411) (lf 693631314334793740) (lf 2056411) (lf 2056411))) (node (node (lf 7822230220957683957892) (lf 7822194189957278826520) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 99517816152213) (lf 954868679756480570) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426767385) (lf 137999044313114) (lf 66526426767385) (lf 66526426767385)) (node (lf 3178785) (lf 104463671476246) (lf 3178785) (lf 3178785))) (node (node (lf 1302559) (lf 819740897981153308) (lf 1302559) (lf 1302559)) (node (lf 5570601027) (lf 8486511185782886891584) (lf 5570601027) (lf 5570601027)) (node (lf 15906676933) (lf 1130507971483648042) (lf 15906676933) (lf 15906676933)) (node (lf 702645114081869848) (lf 11140644902) (lf 702645114081869848) (lf 702645114081869848)))) (node (node (node (lf 1368199) (lf 900819990360948790) (lf 1368199) (lf 1368199)) (node (lf 11879637157) (lf 8486484153190006341676) (lf 11879637157) (lf 11879637157)) (node (lf 44535388921925) (lf 9150612001129799385178) (lf 44535388921925) (lf 44535388921925)) (node (lf 17248952529) (lf 666607516339306504) (lf 17248952529) (lf 17248952529))) (node (node (lf 14027202705) (lf 116557561544788) (lf 14027202705) (lf 14027202705)) (node (lf 12819226791) (lf 1026920777309962294) (lf 12819226791) (lf 12819226791)) (node (lf 123709085524113) (lf 1130493675819008012) (lf 123709085524113) (lf 123709085524113)) (node (lf 17249018081) (lf 111060070252556) (lf 17249018081) (lf 17249018081))) (node (node (lf 18143619768329) (lf 864774695634288664) (lf 18143619768329) (lf 18143619768329)) (node (lf 1107989974220161174) (lf 1008918473160097850) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1126021967331868826) (lf 137999715434528) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3326251) (lf 765696604954247194) (lf 3326251) (lf 3326251))) (node (node (lf 14966841503) (lf 8855301932278463594524) (lf 14966841503) (lf 14966841503)) (node (lf 55531042086981) (lf 9150503904843137646664) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504023753) (lf 1130517867491098672) (lf 15504023753) (lf 15504023753)) (node (lf 1080947482513244184) (lf 7231979454286396899370) (lf 1080947482513244184) (lf 1080947482513244184))))) (node (node (node (node (lf 1106053) (lf 1026906486007955484) (lf 114362363281476) (lf 1106053)) (node (lf 15235063971) (lf 8486529180390187106332) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172895966150788) (lf 8855473093253559795784) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 60480320978986) (lf 1130511271360757822) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 1400971) (lf 131948912001035) (lf 1400971) (lf 1400971)) (node (lf 90068884478223274941366282) (lf 7379562419573154644020) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1062963875027697804) (lf 1080989262411546724) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2056419) (lf 104462731952136) (lf 2056419) (lf 2056419))) (node (node (lf 46731190509587) (lf 1080987063388209163) (lf 46731190509587) (lf 46731190509587)) (node (lf 11879686289) (lf 8412634131997808754742) (lf 11879686289) (lf 11879686289)) (node (lf 1744981) (lf 1130494775867523092) (lf 1744981) (lf 1744981)) (node (lf 3293449) (lf 84672327663636) (lf 3293449) (lf 3293449))) (node (node (lf 50031738707987) (lf 8855355973274968883224) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638576148527) (lf 1117015860944044090) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332287299617) (lf 1130500274499485732) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162443) (lf 13153894432) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1089541) (lf 1035922479140667403) (lf 8781532989073698357310) (lf 1089541)) (node (lf 15369281699) (lf 900814488306401324) (lf 15369281699) (lf 15369281699)) (node (lf 48933166948361) (lf 1035940071595622476) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584211023) (lf 1130525565414785092) (lf 7584211023) (lf 7584211023))) (node (node (lf 7526974222789667537028) (lf 1035933476472012864) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318390292621) (lf 9150503893848021368884) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040730831) (lf 1130493675550572552) (lf 16040730831) (lf 16040730831)) (node (lf 974903) (lf 8191264170624869285896) (lf 974903) (lf 974903))) (node (node (lf 117108525703317) (lf 136347495776267) (lf 117108525703317) (lf 117108525703317)) (node (lf 3959840787) (lf 9150593966940080570422) (lf 3959840787) (lf 3959840787)) (node (lf 16510501014) (lf 1130496975025029142) (lf 16510501014) (lf 16510501014)) (node (lf 3227925) (lf 936830091722801172) (lf 3227925) (lf 3227925))) (node (node (lf 15944730714125) (lf 8855473066865280729112) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362584096) (lf 9150503900445091135552) (lf 4362584096) (lf 4362584096)) (node (lf 15504023779) (lf 1130507971215212582) (lf 15504023779) (lf 15504023779)) (node (lf 3342687) (lf 114360215797796) (lf 3342687) (lf 3342687)))) (node (node (node (lf 11074117765) (lf 98963160465419) (lf 11074117765) (lf 11074117765)) (node (lf 10846928735012479320070) (lf 8855337969871575646252) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99740291233317385788735498) (lf 1035944469642133588) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856716849) (lf 138002668650576) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1302663) (lf 1080973870792310856) (lf 1302663) (lf 1302663)) (node (lf 4228243499) (lf 9150611980239078457396) (lf 4228243499) (lf 4228243499)) (node (lf 114912858317001) (lf 1103496267042521096) (lf 114912858317001) (lf 114912858317001)) (node (lf 2105581) (lf 855760899175350284) (lf 2105581) (lf 2105581))) (node (node (lf 10256524826167014998022) (lf 7084360455804573614104) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 134152566636692) (lf 1035933474257109050) (lf 134152566636692) (lf 134152566636692)) (node (lf 1794139) (lf 1130500273828397082) (lf 1794139) (lf 1794139)) (node (lf 3326241) (lf 936831191234428950) (lf 3326241) (lf 3326241))) (node (node (lf 6375612447) (lf 8486322014807327686684) (lf 6375612447) (lf 6375612447)) (node (lf 6644392003) (lf 1026926275271098432) (lf 6644392003) (lf 6644392003)) (node (lf 61029808365607) (lf 1130517867088445482) (lf 61029808365607) (lf 61029808365607)) (node (lf 819738704125280280) (lf 122056931524646) (lf 819738704125280280) (lf 819738704125280280)))) (node (node (node (lf 1188989884648439812) (lf 1008906381418037302) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1450151) (lf 8855446056262632734764) (lf 1450151) (lf 1450151)) (node (lf 43985633099844) (lf 1080983764853407834) (lf 43985633099844) (lf 43985633099844)) (node (lf 974947) (lf 675614713043927048) (lf 974947) (lf 974947))) (node (node (lf 1812111379) (lf 1117009265149542484) (lf 1812111379) (lf 1812111379)) (node (lf 1450033) (lf 1116992771199549494) (lf 1450033) (lf 1450033)) (node (lf 8855378520966094717072) (lf 16845471756) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 17248821441) (lf 7453340366678639755276) (lf 17248821441) (lf 17248821441))) (node (node (lf 48930482233365) (lf 1008889885857628184) (lf 48930482233365) (lf 48930482233365)) (node (lf 34638576115755) (lf 1117004865827602490) (lf 34638576115755) (lf 34638576115755)) (node (lf 1826911) (lf 2007072) (lf 1826911) (lf 1826911)) (node (lf 3260721) (lf 10335338522) (lf 3260721) (lf 3260721))) (node (node (lf 35736342732825) (lf 900805694495195164) (lf 35736342732825) (lf 35736342732825)) (node (lf 117111478853827) (lf 8486457146985404858440) (lf 117111478853827) (lf 117111478853827)) (node (lf 1974503) (lf 16443228222) (lf 1974503) (lf 1974503)) (node (lf 810733703893778460) (lf 8781505956480817807402) (lf 810733703893778460) (lf 810733703893778460)))))) (node (node (node (node (node (lf 155653) (lf 864776894657298439) (lf 114361021104176) (lf 155653)) (node (lf 10625756950164884652056) (lf 8043735265026314502172) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 125907840344261) (lf 9150566955237920948296) (lf 125907840344261) (lf 125907840344261)) (node (lf 2040037) (lf 16443326538) (lf 2040037) (lf 2040037))) (node (node (lf 10268844169) (lf 1116992772475125814) (lf 10268844169) (lf 10268844169)) (node (lf 1450121) (lf 8855473077860397006892) (lf 1450121) (lf 1450121)) (node (lf 114912724082885) (lf 8855464099248444571744) (lf 114912724082885) (lf 114912724082885)) (node (lf 679987) (lf 8781325793804024987656) (lf 679987) (lf 679987))) (node (node (lf 10134659219) (lf 1035947770391609434) (lf 10134659219) (lf 10134659219)) (node (lf 1369155862660497452) (lf 8412580088802280210486) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 6107603027) (lf 137998105100300) (lf 6107603027) (lf 6107603027)) (node (lf 3219847) (lf 882782498684698636) (lf 3219847) (lf 3219847))) (node (node (lf 84122707067016) (lf 8855301930079440338968) (lf 84122707067016) (lf 84122707067016)) (node (lf 34088820293658) (lf 1080980466318344250) (lf 34088820293658) (lf 34088820293658)) (node (lf 123710025195727) (lf 16442245152) (lf 123710025195727) (lf 123710025195727)) (node (lf 3350935) (lf 7453340374375221149722) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1138823) (lf 819749693805658123) (lf 15972810822) (lf 1138823)) (node (lf 15235113123) (lf 1116978477548781596) (lf 15235113123) (lf 15235113123)) (node (lf 12027736546106405347334) (lf 8043735291414593568844) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16175177901) (lf 1130517868430622782) (lf 16175177901) (lf 16175177901))) (node (node (lf 9887652997285959254020) (lf 900825483422728199) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 94569476931722) (lf 7527172400960118521908) (lf 94569476931722) (lf 94569476931722)) (node (lf 5436465223) (lf 9150666050922397696102) (lf 5436465223) (lf 5436465223)) (node (lf 1728691) (lf 122054918258696) (lf 1728691) (lf 1728691))) (node (node (lf 46731190509573) (lf 125351439925259) (lf 46731190509573) (lf 46731190509573)) (node (lf 12953460881) (lf 8412670160794827784246) (lf 12953460881) (lf 12953460881)) (node (lf 48384216432660) (lf 1130507970007253012) (lf 48384216432660) (lf 48384216432660)) (node (lf 3260685) (lf 855765297221861396) (lf 3260685) (lf 3260685))) (node (node (lf 120407194837147) (lf 8486457120597125791768) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691372719) (lf 1117019159478976570) (lf 106115691372719) (lf 106115691372719)) (node (lf 141302345490641) (lf 1103489671851704356) (lf 141302345490641) (lf 141302345490641)) (node (lf 3244369) (lf 14898937888) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1409392645) (lf 1116987274916986924) (lf 936853182003937342) (lf 1409392645)) (node (lf 11611185285) (lf 1116987273641410604) (lf 11611185285) (lf 11611185285)) (node (lf 13490495625) (lf 981901274113589332) (lf 13490495625) (lf 13490495625)) (node (lf 7449927759) (lf 16442392646) (lf 7449927759) (lf 7449927759))) (node (node (lf 647199) (lf 1080969471201902603) (lf 647199) (lf 647199)) (node (lf 792728653582860428) (lf 9150539922645040398388) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1712209) (lf 1130500272620437512) (lf 1712209) (lf 1712209)) (node (lf 2023607) (lf 7010429357724455305228) (lf 2023607) (lf 2023607))) (node (node (lf 117108525670533) (lf 7822122132363240767512) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282388627) (lf 1035927976967716918) (lf 12282388627) (lf 12282388627)) (node (lf 53332287332377) (lf 134700241305622) (lf 53332287332377) (lf 53332287332377)) (node (lf 3277079) (lf 6272586621870053474326) (lf 3277079) (lf 3277079))) (node (node (lf 17594132365324) (lf 7379472334386467536924) (lf 17594132365324) (lf 17594132365324)) (node (lf 140750441922736) (lf 8855392024062220468288) (lf 140750441922736) (lf 140750441922736)) (node (lf 1035953273856082082) (lf 1130517866820010022) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3187075) (lf 8781505953182282924068) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1105927) (lf 1116991672963498036) (lf 1105927) (lf 1105927)) (node (lf 11745419427) (lf 8043735273822407524396) (lf 11745419427) (lf 11745419427)) (node (lf 981897982156300482) (lf 9150666041026793046100) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16175194349) (lf 1130534363252768862) (lf 16175194349) (lf 16175194349))) (node (node (lf 1695919) (lf 112157300195339) (lf 1695919) (lf 1695919)) (node (lf 11879702699) (lf 9150666023434607001652) (lf 11879702699) (lf 11879702699)) (node (lf 123709085556937) (lf 1103512759717183496) (lf 123709085556937) (lf 123709085556937)) (node (lf 7986733119) (lf 7010528436916257636364) (lf 7986733119) (lf 7986733119))) (node (node (lf 12282159251) (lf 8486313005409049673752) (lf 12282159251) (lf 12282159251)) (node (lf 531458844581576742) (lf 1008916274136809530) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 51683154083866) (lf 137999044624410) (lf 51683154083866) (lf 51683154083866)) (node (lf 3227943) (lf 10335027226) (lf 3227943) (lf 3227943))) (node (node (lf 6375596055) (lf 85769020981276) (lf 6375596055) (lf 6375596055)) (node (lf 15235375299) (lf 9150620994035402981440) (lf 15235375299) (lf 15235375299)) (node (lf 531485236082262054) (lf 16443113520) (lf 531485236082262054) (lf 531485236082262054)) (node (lf 954846692946640920) (lf 936839987327451174) (lf 954846692946640920) (lf 954846692946640920))))) (node (node (node (node (lf 155659) (lf 954848891969896476) (lf 12751257662) (lf 155659)) (node (lf 2617548835) (lf 8486484144393913319452) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289221) (lf 8855446071655795523656) (lf 117111747289221) (lf 117111747289221)) (node (lf 1974473) (lf 2007128) (lf 1974473) (lf 1974473))) (node (node (lf 1138699) (lf 119855827861562) (lf 1138699) (lf 1138699)) (node (lf 32438747504683) (lf 9150666019036560490540) (lf 32438747504683) (lf 32438747504683)) (node (lf 130305886871693) (lf 9150621011627589025888) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007267) (lf 9127067656) (lf 2007267) (lf 2007267))) (node (node (lf 10403111059) (lf 1080983766665396314) (lf 10403111059) (lf 10403111059)) (node (lf 11879702701) (lf 9150449851752004452406) (lf 11879702701) (lf 11879702701)) (node (lf 14295916739) (lf 137998105247756) (lf 14295916739) (lf 14295916739)) (node (lf 3293443) (lf 8781559983183671934988) (lf 3293443) (lf 3293443))) (node (node (lf 10268868744) (lf 8265042148516679974936) (lf 10268868744) (lf 10268868744)) (node (lf 35738356244535) (lf 1035947767908483130) (lf 35738356244535) (lf 35738356244535)) (node (lf 14967070927) (lf 138002668584992) (lf 14967070927) (lf 14967070927)) (node (lf 3342661) (lf 882790194058133530) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1204363) (lf 900814488306286599) (lf 130855843250256) (lf 1204363)) (node (lf 55528894275619) (lf 810742498040643628) (lf 55528894275619) (lf 55528894275619)) (node (lf 48933166964805) (lf 8265123241897275113548) (lf 48933166964805) (lf 48933166964805)) (node (lf 1080994217999302828) (lf 1130534361105285182) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 95118293082253) (lf 954868683447631936) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055131661) (lf 8486403092794760036404) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989323) (lf 1103463281693196296) (lf 6375989323) (lf 6375989323)) (node (lf 2007253) (lf 7674701293364533772296) (lf 2007253) (lf 2007253))) (node (node (lf 99516071190675) (lf 1117018059967332363) (lf 99516071190675) (lf 99516071190675)) (node (lf 1466419) (lf 8265123229802647207990) (lf 1466419) (lf 1466419)) (node (lf 1098995421161226388) (lf 1130514567077117972) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3211535) (lf 91269397528596) (lf 3211535) (lf 3211535))) (node (node (lf 8043492070650799079562) (lf 8412724187497681911832) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105565935550622) (lf 7822320312737077985344) (lf 105565935550622) (lf 105565935550622)) (node (lf 140752589668560) (lf 1130517866685792292) (lf 140752589668560) (lf 140752589668560)) (node (lf 3211609) (lf 999903577189629984) (lf 3211609) (lf 3211609)))) (node (node (node (lf 4630683653) (lf 864790088797028363) (lf 1071961172301512766) (lf 4630683653)) (node (lf 99517413499013) (lf 864785693569187884) (lf 99517413499013) (lf 99517413499013)) (node (lf 50032947060803) (lf 8486511196778003169364) (lf 50032947060803) (lf 50032947060803)) (node (lf 131957436235982) (lf 138004682096710) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1187975) (lf 954873081225707592) (lf 1187975) (lf 1187975)) (node (lf 1062946280693858444) (lf 8412724202890844700724) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 62127843418185) (lf 1130507969201946632) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121139288) (lf 84671790792716) (lf 8121139288) (lf 8121139288))) (node (node (lf 7822122132367603810436) (lf 9150287705672744402968) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3557179412) (lf 9150666024534118629430) (lf 3557179412) (lf 3557179412)) (node (lf 66526963769417) (lf 137998776336406) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195163) (lf 1071939182068498454) (lf 3195163) (lf 3195163))) (node (node (lf 10537353356) (lf 8043591149838238384156) (lf 10537353356) (lf 10537353356)) (node (lf 1597507) (lf 8855419045659984740416) (lf 1597507) (lf 1597507)) (node (lf 6778798116) (lf 1130500274902138922) (lf 6778798116) (lf 6778798116)) (node (lf 100064886702087) (lf 96768163708966) (lf 100064886702087) (lf 100064886702087)))) (node (node (node (lf 581639) (lf 864791188308672523) (lf 581639) (lf 581639)) (node (lf 15503581351) (lf 8855392013067104190508) (lf 15503581351) (lf 15503581351)) (node (lf 981896882577490058) (lf 9150593986731289870426) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 132507191877809) (lf 666607513789169672) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14026940557) (lf 981901276328181844) (lf 14026940557) (lf 14026940557)) (node (lf 11745452199) (lf 954863182198292534) (lf 11745452199) (lf 11745452199)) (node (lf 123709085556881) (lf 1130488178260787212) (lf 123709085556881) (lf 123709085556881)) (node (lf 7919616062) (lf 8781415867995595816972) (lf 7919616062) (lf 7919616062))) (node (node (lf 18143619768341) (lf 819738698957897752) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015642742935) (lf 1080973869248479290) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245001371) (lf 1130525562596212762) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162411) (lf 93468823470106) (lf 3162411) (lf 3162411))) (node (node (lf 14966579355) (lf 8043645193033766928412) (lf 14966579355) (lf 14966579355)) (node (lf 46734412161093) (lf 8265060189303468556360) (lf 46734412161093) (lf 46734412161093)) (node (lf 1108016365720846502) (lf 134701986136112) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 1026904286984699928) (lf 11409227818) (lf 1026904286984699928) (lf 1026904286984699928))))) (node (node (node (node (lf 548883) (lf 981870490002604060) (lf 122058542137406) (lf 548883)) (node (lf 6644129827) (lf 8486511165991677591580) (lf 6644129827) (lf 6644129827)) (node (lf 7822338331541218279556) (lf 8855464086054305038408) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61030076604459) (lf 16443621486) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 614411) (lf 7114014727) (lf 614411) (lf 614411)) (node (lf 58827831894059) (lf 981883680853540916) (lf 58827831894059) (lf 58827831894059)) (node (lf 130305886822541) (lf 1035953265735155812) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023651) (lf 7674593206973476683784) (lf 2023651) (lf 2023651))) (node (node (lf 1220629) (lf 1035951066443415563) (lf 1220629) (lf 1220629)) (node (lf 16174686383) (lf 8855337975369133785142) (lf 16174686383) (lf 16174686383)) (node (lf 1728659) (lf 1130488178797658132) (lf 1728659) (lf 1728659)) (node (lf 3211529) (lf 82473304375316) (lf 3211529) (lf 3211529))) (node (node (lf 50029725442067) (lf 8855337958876459368472) (lf 50029725442067) (lf 50029725442067)) (node (lf 4362592311) (lf 1026943867054456890) (lf 4362592311) (lf 4362592311)) (node (lf 53332690018385) (lf 138004682096672) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260743) (lf 11408850976) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597587) (lf 981879286095626284) (lf 882809985267433534) (lf 1597587)) (node (lf 10773348923200854310916) (lf 819749697295401004) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933166964745) (lf 9150593979034708475980) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129856929839) (lf 1130517868833275972) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 112710479093893) (lf 1008911876090232843) (lf 112710479093893) (lf 112710479093893)) (node (lf 26391299309580) (lf 8265060178308352278580) (lf 26391299309580) (lf 26391299309580)) (node (lf 7449862223) (lf 134699301470216) (lf 7449862223) (lf 7449862223)) (node (lf 8121147495) (lf 7674728314962298044424) (lf 8121147495) (lf 8121147495))) (node (node (lf 117110136283283) (lf 1117019160485757030) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557187603) (lf 8412724203990356328502) (lf 3557187603) (lf 3557187603)) (node (lf 16510599378) (lf 137998775877654) (lf 16510599378) (lf 16510599378)) (node (lf 3326223) (lf 9932832788) (lf 3326223) (lf 3326223))) (node (node (lf 1286173) (lf 8486529178191163850776) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 8855337980866691924032) (lf 1581121) (lf 1581121)) (node (lf 7181475939) (lf 1130500274633703462) (lf 7181475939) (lf 7181475939)) (node (lf 3211615) (lf 91270471270436) (lf 3211615) (lf 3211615)))) (node (node (node (lf 11074084997) (lf 1026919677798285323) (lf 999906875724726340) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 8265042159511796252716) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99739700883462732043010058) (lf 1026937270387376212) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1080995317645164718) (lf 1130525565817438282) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1302667) (lf 1035937872303685643) (lf 1302667) (lf 1302667)) (node (lf 4228259887) (lf 9150593965840568942644) (lf 4228259887) (lf 4228259887)) (node (lf 12396716465226540220488) (lf 137997836664840) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 2105595) (lf 8191048000041778364428) (lf 2105595) (lf 2105595))) (node (node (lf 7822230220957885309060) (lf 8043555118842196099096) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 134152566751396) (lf 981890277923356730) (lf 134152566751396) (lf 134152566751396)) (node (lf 12691900407449987481672) (lf 1130493676758532122) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3211553) (lf 114359276273686) (lf 3211553) (lf 3211553))) (node (node (lf 2214846491) (lf 7084369465202851627036) (lf 2214846491) (lf 2214846491)) (node (lf 5033746499) (lf 8855446067257749012544) (lf 5033746499) (lf 5033746499)) (node (lf 15369543845) (lf 1130511270018580522) (lf 15369543845) (lf 15369543845)) (node (lf 774702707851493400) (lf 111061815083046) (lf 774702707851493400) (lf 774702707851493400)))) (node (node (node (lf 1122313) (lf 918834388870463542) (lf 1122313) (lf 1122313)) (node (lf 11208532105) (lf 9150566939844758159404) (lf 11208532105) (lf 11208532105)) (node (lf 44535388921869) (lf 1035947768177016922) (lf 44535388921869) (lf 44535388921869)) (node (lf 16174948529) (lf 7674512142180183867400) (lf 16174948529) (lf 16174948529))) (node (node (lf 936845489248239752) (lf 1117009263874179079) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 16040452263) (lf 1035927976698921014) (lf 16040452263) (lf 16040452263)) (node (lf 132506252353681) (lf 1130494775330652172) (lf 132506252353681) (lf 132506252353681)) (node (lf 17249018049) (lf 114358605185036) (lf 17249018049) (lf 17249018049))) (node (node (lf 48930482233367) (lf 900803493190123544) (lf 48930482233367) (lf 48930482233367)) (node (lf 1107986125593821334) (lf 1026932871938015290) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1126021967331803290) (lf 137999849668640) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3178801) (lf 8191120065332397817882) (lf 3178801) (lf 3178801))) (node (node (lf 35736342749213) (lf 9150449837458353291292) (lf 35736342749213) (lf 35736342749213)) (node (lf 97926090784102505085681668) (lf 8043735289215570313288) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892581) (lf 138000521166896) (lf 1892581) (lf 1892581)) (node (lf 1116976279532273688) (lf 7453340383171314171946) (lf 1116976279532273688) (lf 1116976279532273688))))) (node (node (node (node (lf 1138821) (lf 85771235967004) (lf 13154058308) (lf 1138821)) (node (lf 11476983971) (lf 9150611967044938924060) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172896167501956) (lf 9150620998433449492552) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 60480320782378) (lf 134702925660222) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 1663115) (lf 131950724382778) (lf 1663115) (lf 1663115)) (node (lf 90068884532267570048622602) (lf 8043645206227906461748) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1062962225558880396) (lf 1117018059967381604) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056403) (lf 107761266884616) (lf 2056403) (lf 2056403))) (node (node (lf 29139004497941) (lf 1080987065200279648) (lf 29139004497941) (lf 29139004497941)) (node (lf 16174686381) (lf 8486421108292781178934) (lf 16174686381) (lf 16174686381)) (node (lf 48933972254741) (lf 1130496974890811412) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326217) (lf 7010456383720266088468) (lf 3326217) (lf 3326217))) (node (node (lf 85231410240267290920763402) (lf 9150503878454858579992) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576148511) (lf 1080989262411497530) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332622901328) (lf 16443015204) (lf 53332622901328) (lf 53332622901328)) (node (lf 3195211) (lf 573472) (lf 3195211) (lf 3195211)))) (node (node (node (lf 872488965) (lf 1035922481624170540) (lf 936853181466984510) (lf 872488965)) (node (lf 99517413499043) (lf 981879282807029804) (lf 99517413499043) (lf 99517413499043)) (node (lf 48933703852041) (lf 9150621000632472748108) (lf 48933703852041) (lf 48933703852041)) (node (lf 7584210991) (lf 1130534361507938372) (lf 7584210991) (lf 7584210991))) (node (node (lf 7527046280383705464964) (lf 1035933474257109003) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 95119232770189) (lf 8043735278220454035508) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972619) (lf 1103473177297993736) (lf 14966972619) (lf 14966972619)) (node (lf 2040055) (lf 936823495189987336) (lf 2040055) (lf 2040055))) (node (node (lf 99516071190661) (lf 136348770959466) (lf 99516071190661) (lf 99516071190661)) (node (lf 12282405043) (lf 8486529194683838267446) (lf 12282405043) (lf 12282405043)) (node (lf 16510599318) (lf 1130500273559961622) (lf 16510599318) (lf 16510599318)) (node (lf 3326229) (lf 81369766608916) (lf 3326229) (lf 3326229))) (node (node (lf 18143888187405) (lf 9150620972045170425880) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738289045536) (lf 8265096213702441074752) (lf 35738289045536) (lf 35738289045536)) (node (lf 15369789635) (lf 1130511269750145062) (lf 15369789635) (lf 15369789635)) (node (lf 3211631) (lf 11006574628) (lf 3211631) (lf 3211631)))) (node (node (node (lf 13221601413) (lf 1080962874132037643) (lf 13221601413) (lf 13221601413)) (node (lf 10847144907794593103878) (lf 9150485875051465343020) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 113813212455107) (lf 8855473099850629562452) (lf 113813212455107) (lf 113813212455107)) (node (lf 7584202832) (lf 1130525566220091472) (lf 7584202832) (lf 7584202832))) (node (node (lf 1433735) (lf 1117002667811340360) (lf 1433735) (lf 1433735)) (node (lf 7449468971) (lf 1035926877456089140) (lf 7449468971) (lf 7449468971)) (node (lf 123709085573325) (lf 1130517864806744072) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007277) (lf 738667310608580620) (lf 2007277) (lf 2007277))) (node (node (lf 10256632915856673923078) (lf 7379508360984463310872) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1499191) (lf 105560230330426) (lf 1499191) (lf 1499191)) (node (lf 52232909905995) (lf 16442933274) (lf 52232909905995) (lf 52232909905995)) (node (lf 3178789) (lf 82469278236694) (lf 3178789) (lf 3178789))) (node (node (lf 2080595991) (lf 819740901202378780) (lf 2080595991) (lf 2080595991)) (node (lf 13624713411) (lf 8855464081656258527296) (lf 13624713411) (lf 13624713411)) (node (lf 65428391780423) (lf 134701583630378) (lf 65428391780423) (lf 65428391780423)) (node (lf 819738704393715736) (lf 130853024677926) (lf 819738704393715736) (lf 819738704393715736)))) (node (node (node (lf 1188989885655097350) (lf 1035927978913873974) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 1368201) (lf 9150593961442522431532) (lf 1368201) (lf 1368201)) (node (lf 360330306353922060) (lf 1117012562409242714) (lf 360330306353922060) (lf 360330306353922060)) (node (lf 974931) (lf 82472499068936) (lf 974931) (lf 974931))) (node (node (lf 5570207763) (lf 1008926169741606923) (lf 5570207763) (lf 5570207763)) (node (lf 35737416622125) (lf 7379562420672666271798) (lf 35737416622125) (lf 35737416622125)) (node (lf 8855446076609906966672) (lf 1103486371706159116) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1157561459784024256) (lf 7674701295563557027852) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 48929945329673) (lf 1035911484024504344) (lf 48929945329673) (lf 48929945329673)) (node (lf 34638576115739) (lf 1008922871206674490) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510338139) (lf 2056224) (lf 6510338139) (lf 6510338139)) (node (lf 3309873) (lf 111061009776666) (lf 3309873) (lf 3309873))) (node (node (lf 53328528777241) (lf 9150485866255372320796) (lf 53328528777241) (lf 53328528777241)) (node (lf 117111747289283) (lf 954873079279550536) (lf 117111747289283) (lf 117111747289283)) (node (lf 2040039) (lf 16845881406) (lf 2040039) (lf 2040039)) (node (lf 810733704162213916) (lf 882798991359115306) (lf 810733704162213916) (lf 810733704162213916)))))) (node (node (node (node (node (lf 286725) (lf 864776894657298443) (lf 11811881008) (lf 286725)) (node (lf 10625756967207516225564) (lf 8855392004271011168284) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 125908377215173) (lf 8412724213885960978504) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876169) (lf 16845979722) (lf 1876169) (lf 1876169))) (node (node (lf 110511187435657) (lf 105557411708935) (lf 110511187435657) (lf 110511187435657)) (node (lf 96768164659336) (lf 9150620983040286703660) (lf 96768164659336) (lf 96768164659336)) (node (lf 114912724082829) (lf 9150612004428334268512) (lf 114912724082829) (lf 114912724082829)) (node (lf 64877763379250) (lf 84671522357256) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 10403094675) (lf 119853881704455) (lf 10403094675) (lf 10403094675)) (node (lf 11216124835161333678124) (lf 8486367065097252634678) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 6107586579) (lf 1130514566540247052) (lf 6107586579) (lf 6107586579)) (node (lf 3227907) (lf 909804095509413900) (lf 3227907) (lf 3227907))) (node (node (lf 10268885140) (lf 9150449835259330035736) (lf 10268885140) (lf 10268885140)) (node (lf 34088820228122) (lf 1117009263874179130) (lf 34088820228122) (lf 34088820228122)) (node (lf 123710025195679) (lf 16844898336) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178821) (lf 855768597501820954) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1204359) (lf 819749699509993516) (lf 114362765934666) (lf 1204359)) (node (lf 8338730055520019054755) (lf 9150666010240467468316) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027736546106338197510) (lf 8265096220299510841420) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906676941) (lf 134702925807678) (lf 15906676941) (lf 15906676941))) (node (node (lf 9887797112474035109892) (lf 900825487650652224) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 95668988559498) (lf 7822320306140008218676) (lf 95668988559498) (lf 95668988559498)) (node (lf 6376005711) (lf 1117024657037197418) (lf 6376005711) (lf 6376005711)) (node (lf 9224480056518695862450) (lf 130851011411976) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 46732801187861) (lf 1080989262411497483) (lf 46732801187861) (lf 46732801187861)) (node (lf 16174817457) (lf 8486457137089800208438) (lf 16174817457) (lf 16174817457)) (node (lf 117112149942421) (lf 1103489670777962516) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293453) (lf 81368558338068) (lf 3293453) (lf 3293453))) (node (node (lf 120407060603027) (lf 8855392002071987912728) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691372703) (lf 131948912394298) (lf 106115691372703) (lf 106115691372703)) (node (lf 140752589668560) (lf 134701180829732) (lf 140752589668560) (lf 140752589668560)) (node (lf 3260753) (lf 15972810784) (lf 3260753) (lf 3260753)))) (node (node (node (lf 2483134469) (lf 819754097556504628) (lf 8191291221909447508030) (lf 2483134469)) (node (lf 15369347237) (lf 7379562415175108132908) (lf 15369347237) (lf 15369347237)) (node (lf 14027399305) (lf 8855419056655101018196) (lf 14027399305) (lf 14027399305)) (node (lf 7449927727) (lf 16845045830) (lf 7449927727) (lf 7449927727))) (node (node (lf 647215) (lf 1080969473014235200) (lf 647215) (lf 647215)) (node (lf 1062946280693907620) (lf 8486484157588052852788) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 53331750412361) (lf 16442785800) (lf 53331750412361) (lf 53331750412361)) (node (lf 2039929) (lf 666609715362562060) (lf 2039929) (lf 2039929))) (node (node (lf 117110136348821) (lf 8264843990133075312664) (lf 117110136348821) (lf 117110136348821)) (node (lf 819754100241744018) (lf 8855473083357955145782) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 66526426865737) (lf 137998776188950) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293463) (lf 84672461881366) (lf 3293463) (lf 3293463))) (node (node (lf 86322065875085) (lf 8486276978811053899804) (lf 86322065875085) (lf 86322065875085)) (node (lf 17181450430) (lf 9150539929242110165056) (lf 17181450430) (lf 17181450430)) (node (lf 1876069) (lf 137999850078246) (lf 1876069) (lf 1876069)) (node (lf 3219847) (lf 909817290588504100) (lf 3219847) (lf 3219847)))) (node (node (node (lf 73735) (lf 100059450884107) (lf 73735) (lf 73735)) (node (lf 12282290339) (lf 8265096202707324796972) (lf 12282290339) (lf 12282290339)) (node (lf 8043708269824413548682) (lf 8486511200076538052698) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17248952559) (lf 76974940848136) (lf 17248952559) (lf 17248952559))) (node (node (lf 7600842271574581133446) (lf 112159515033676) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702695) (lf 864791188308705334) (lf 11879702695) (lf 11879702695)) (node (lf 132505178579145) (lf 1130534357481406472) (lf 132505178579145) (lf 132505178579145)) (node (lf 7449862207) (lf 7453250294686092181516) (lf 7449862207) (lf 7449862207))) (node (node (lf 12282224791) (lf 810731502924365848) (lf 12282224791) (lf 12282224791)) (node (lf 531458844581576726) (lf 1026930672914726970) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 51683154018330) (lf 1130514567479771162) (lf 51683154018330) (lf 51683154018330)) (node (lf 3260711) (lf 855768595756744730) (lf 3260711) (lf 3260711))) (node (node (lf 6375858207) (lf 1080949679992553500) (lf 6375858207) (lf 6375858207)) (node (lf 1017928978064244931) (lf 1080969471202246720) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 16040911075) (lf 16845766704) (lf 16040911075) (lf 16040911075)) (node (lf 981868290979348504) (lf 792726998811541546) (lf 981868290979348504) (lf 981868290979348504))))) (node (node (node (node (lf 286731) (lf 954848888546885643) (lf 111063425695806) (lf 286731)) (node (lf 2885984291) (lf 981870487788011548) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311429) (lf 9150593976835685220424) (lf 125907840311429) (lf 125907840311429)) (node (lf 2040009) (lf 2056280) (lf 2040009) (lf 2040009))) (node (node (lf 106507) (lf 119856096297018) (lf 106507) (lf 106507)) (node (lf 58827026571307) (lf 8043600170231632674868) (lf 58827026571307) (lf 58827026571307)) (node (lf 130306155323589) (lf 1080987063388291168) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007251) (lf 74772696530952) (lf 2007251) (lf 2007251))) (node (node (lf 12013723795) (lf 1117012562409111563) (lf 12013723795) (lf 12013723795)) (node (lf 106114751783085) (lf 7822320307239519846454) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916691) (lf 1130525561656688652) (lf 14295916691) (lf 14295916691)) (node (lf 3318163) (lf 936825694213242892) (lf 3318163) (lf 3318163))) (node (node (lf 1269787) (lf 8412616101106624823320) (lf 1269787) (lf 1269787)) (node (lf 35738356244527) (lf 119853881704506) (lf 35738356244527) (lf 35738356244527)) (node (lf 14967070879) (lf 16442392608) (lf 14967070879) (lf 14967070879)) (node (lf 3162439) (lf 882790195266093082) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335435) (lf 900814492802809900) (lf 14898937944) (lf 1335435)) (node (lf 55528894341157) (lf 9150395803058917769260) (lf 55528894341157) (lf 55528894341157)) (node (lf 40136939708425) (lf 9150566957436944203852) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 134703328313412) (lf 1957999) (lf 1957999))) (node (node (lf 112710479126669) (lf 981890277923356683) (lf 112710479126669) (lf 112710479126669)) (node (lf 24741897609229) (lf 900818888634728500) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731147) (lf 1130484879457419272) (lf 7449731147) (lf 7449731147)) (node (lf 2007221) (lf 855758701897170952) (lf 2007221) (lf 2007221))) (node (node (lf 117108257235091) (lf 1117018061242564708) (lf 117108257235091) (lf 117108257235091)) (node (lf 3691421747) (lf 8486484158687564480566) (lf 3691421747) (lf 3691421747)) (node (lf 134154714382484) (lf 1130517865612050452) (lf 134154714382484) (lf 134154714382484)) (node (lf 3244303) (lf 7453250299084138692628) (lf 3244303) (lf 3244303))) (node (node (lf 981871590655615114) (lf 8486511163792654336024) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 105565935485086) (lf 8265042170506912530496) (lf 105565935485086) (lf 105565935485086)) (node (lf 17181712592) (lf 134701180977188) (lf 17181712592) (lf 17181712592)) (node (lf 3227993) (lf 1071961172301299744) (lf 3227993) (lf 3227993)))) (node (node (node (lf 4630814725) (lf 864790093830291508) (lf 8781650082664010203198) (lf 4630814725)) (node (lf 125906229502117) (lf 8855301941074556616748) (lf 125906229502117) (lf 125906229502117)) (node (lf 58829979623499) (lf 8855446078252865290324) (lf 58829979623499) (lf 58829979623499)) (node (lf 131957436235950) (lf 1130517869235929162) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1302673) (lf 1026930675263766600) (lf 1302673) (lf 1302673)) (node (lf 1433647) (lf 8486511179185817124916) (lf 1433647) (lf 1433647)) (node (lf 62128917192781) (lf 1103489669972656136) (lf 62128917192781) (lf 62128917192781)) (node (lf 991320) (lf 7010456379322219577356) (lf 991320) (lf 991320))) (node (node (lf 7822230220957885309074) (lf 774702702684110872) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 29140413874196) (lf 900825483422728250) (lf 29140413874196) (lf 29140413874196)) (node (lf 53332287234073) (lf 1130525562327777302) (lf 53332287234073) (lf 53332287234073)) (node (lf 3244315) (lf 91269531746326) (lf 3244315) (lf 3244315))) (node (node (lf 86321998758028) (lf 810733701947621404) (lf 86321998758028) (lf 86321998758028)) (node (lf 4765294659) (lf 9150566950839874437184) (lf 4765294659) (lf 4765294659)) (node (lf 55531914428452) (lf 16443064362) (lf 55531914428452) (lf 55531914428452)) (node (lf 126452897726475) (lf 104464745218086) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 1122439) (lf 864791193341919286) (lf 1122439) (lf 1122439)) (node (lf 15503646887) (lf 9150539918246993887276) (lf 15503646887) (lf 15503646887)) (node (lf 981897982089117834) (lf 8486529214475047567450) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175177937) (lf 81372987424776) (lf 16175177937) (lf 16175177937))) (node (node (lf 11879456905) (lf 1008922873824018516) (lf 11879456905) (lf 11879456905)) (node (lf 12819226795) (lf 981884780365168694) (lf 12819226795) (lf 12819226795)) (node (lf 132505178579089) (lf 134699569905676) (lf 132505178579089) (lf 132505178579089)) (node (lf 7382745150) (lf 792710506137124876) (lf 7382745150) (lf 7382745150))) (node (node (lf 13745439023113) (lf 7084369463003828371480) (lf 13745439023113) (lf 13745439023113)) (node (lf 855784546461073558) (lf 1117002666804314170) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 120410684874907) (lf 1130534358689366042) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195179) (lf 7010528444612839030810) (lf 3195179) (lf 3195179))) (node (node (lf 12819095703) (lf 8265006121918684200988) (lf 12819095703) (lf 12819095703)) (node (lf 55530505183301) (lf 8486421118188385828936) (lf 55530505183301) (lf 55530505183301)) (node (lf 16175128805) (lf 138000521019440) (lf 16175128805) (lf 16175128805)) (node (lf 1035911486239457304) (lf 122057199960106) (lf 1035911486239457304) (lf 1035911486239457304))))) (node (node (node (node (lf 548899) (lf 1008892084880637963) (lf 130854635290686) (lf 548899)) (node (lf 11476967587) (lf 8855446047466539712540) (lf 11476967587) (lf 11476967587)) (node (lf 8412634141899923931268) (lf 9150611991234194735176) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 58830516477995) (lf 16846274670) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1155211) (lf 7114014731) (lf 1155211) (lf 1155211)) (node (lf 58827831861283) (lf 1008905279020417076) (lf 58827831861283) (lf 58827831861283)) (node (lf 1062963875027697860) (lf 8855473108646722584676) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2023635) (lf 747672310840082440) (lf 2023635) (lf 2023635))) (node (node (lf 29138736029715) (lf 123152416636939) (lf 29138736029715) (lf 29138736029715)) (node (lf 132504104607919) (lf 9150485880549023481910) (lf 132504104607919) (lf 132504104607919)) (node (lf 14698569923) (lf 137998641659924) (lf 14698569923) (lf 14698569923)) (node (lf 3227913) (lf 675621312663830548) (lf 3227913) (lf 3227913))) (node (node (lf 50031738724379) (lf 9150485864056349065240) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362592303) (lf 1035951066443415610) (lf 4362592303) (lf 4362592303)) (node (lf 53332690018337) (lf 1130494776941264932) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293511) (lf 855777391849848864) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597603) (lf 1008900880973791243) (lf 7674728344649111994430) (lf 1597603)) (node (lf 11611185315) (lf 9150404810258172526636) (lf 11611185315) (lf 11611185315)) (node (lf 48933703852101) (lf 1026932872340865100) (lf 48933703852101) (lf 48933703852101)) (node (lf 7584211047) (lf 134703328460868) (lf 7584211047) (lf 7584211047))) (node (node (lf 112711552966797) (lf 1008911878976176192) (lf 112711552966797) (lf 112711552966797)) (node (lf 24741830492172) (lf 918833287144243252) (lf 24741830492172) (lf 24741830492172)) (node (lf 14027448523) (lf 137997836353544) (lf 14027448523) (lf 14027448523)) (node (lf 8121147447) (lf 882780299661443080) (lf 8121147447) (lf 8121147447))) (node (node (lf 86321931657349) (lf 1117019159478976523) (lf 86321931657349) (lf 86321931657349)) (node (lf 3959873587) (lf 8486511180285328752694) (lf 3959873587) (lf 3959873587)) (node (lf 14899888278) (lf 1130493676490096662) (lf 14899888278) (lf 14899888278)) (node (lf 3178773) (lf 882786895523250196) (lf 3178773) (lf 3178773))) (node (node (lf 18143888236565) (lf 8855464059666025971736) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356162593) (lf 9150485886046581620800) (lf 35738356162593) (lf 35738356162593)) (node (lf 6778806339) (lf 16443031590) (lf 6778806339) (lf 6778806339)) (node (lf 3244383) (lf 765702102512386084) (lf 3244383) (lf 3244383)))) (node (node (node (lf 13221568645) (lf 1035926879402246196) (lf 936859779073704010) (lf 13221568645)) (node (lf 1368103) (lf 8412616112101741101100) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 8855464092651374805076) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407076245678) (lf 1130534361910591562) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433739) (lf 109960223342664) (lf 1433739) (lf 1433739)) (node (lf 7449485359) (lf 1026919678201331764) (lf 7449485359) (lf 7449485359)) (node (lf 12396716473473078771788) (lf 1103492968507588616) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 2056429) (lf 8781343810401557757964) (lf 2056429) (lf 2056429))) (node (node (lf 1237015) (lf 9150359763266782461976) (lf 1237015) (lf 1237015)) (node (lf 134152566751380) (lf 1008911876090232890) (lf 134152566751380) (lf 134152566751380)) (node (lf 12691792317210304249880) (lf 1130494776270176282) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3244321) (lf 10067050518) (lf 3244321) (lf 3244321))) (node (node (lf 2214846487) (lf 7822239228152575868956) (lf 2214846487) (lf 2214846487)) (node (lf 5570617411) (lf 9150593972437638709312) (lf 5570617411) (lf 5570617411)) (node (lf 9003074083391570215076) (lf 138000118366250) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 774702708119928856) (lf 114360350015526) (lf 774702708119928856) (lf 774702708119928856)))) (node (node (node (lf 1188963496369373188) (lf 954863185889493046) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1368229) (lf 8412724198492798189612) (lf 1368229) (lf 1368229)) (node (lf 42336231399437) (lf 8855473103149164445786) (lf 42336231399437) (lf 42336231399437)) (node (lf 141303419117745) (lf 666607517547266056) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1204243) (lf 1117009264881107028) (lf 1204243) (lf 1204243)) (node (lf 16040583343) (lf 100062672142390) (lf 16040583343) (lf 16040583343)) (node (lf 8855446076609906966728) (lf 1130496974353940492) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 17248952545) (lf 9395961868) (lf 17248952545) (lf 17248952545))) (node (node (lf 48929945346057) (lf 918817891968040984) (lf 48929945346057) (lf 48929945346057)) (node (lf 1107989974220062870) (lf 1035940071326974010) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1126020317460381850) (lf 138000118136864) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3211569) (lf 96767358402586) (lf 3211569) (lf 3211569))) (node (node (lf 53328528793629) (lf 8043681221830785957916) (lf 53328528793629) (lf 53328528793629)) (node (lf 97926681079912863791333380) (lf 8265096218100487585864) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16712081639) (lf 1130525564072607792) (lf 16712081639) (lf 16712081639)) (node (lf 1116976279800709144) (lf 7674701312056231444522) (lf 1116976279800709144) (lf 1116976279800709144))))) (node (node (node (node (lf 1204357) (lf 1080949681804935196) (lf 13959299142) (lf 1204357)) (node (lf 12013854883) (lf 1035913683316555804) (lf 12013854883) (lf 12013854883)) (node (lf 12027628456416746422278) (lf 1080973869248757832) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 58830449360938) (lf 138001460543550) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 1155085) (lf 136347495383047) (lf 1155085) (lf 1155085)) (node (lf 90068884532267569981440010) (lf 864790091615698996) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1062963875027648652) (lf 9150666049822886068324) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2056371) (lf 9127378952) (lf 2056371) (lf 2056371))) (node (node (lf 46731190542357) (lf 1117015861950873696) (lf 46731190542357) (lf 46731190542357)) (node (lf 106114751766673) (lf 918834386655871030) (lf 106114751766673) (lf 106114751766673)) (node (lf 48384216547396) (lf 1130500273425743892) (lf 48384216547396) (lf 48384216547396)) (node (lf 3178765) (lf 693635711173345300) (lf 3178765) (lf 3178765))) (node (node (lf 85232590831888008332066826) (lf 8043735262827291246616) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4228341815) (lf 1117018059967332410) (lf 4228341815) (lf 4228341815)) (node (lf 53332622901280) (lf 16845668388) (lf 53332622901280) (lf 53332622901280)) (node (lf 3342667) (lf 13556596768) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1409359877) (lf 94565113888779) (lf 104459510792254) (lf 1409359877)) (node (lf 125905692565667) (lf 1008900880973905964) (lf 125905692565667) (lf 125905692565667)) (node (lf 396360752573235268) (lf 1117004865827848268) (lf 396360752573235268) (lf 396360752573235268)) (node (lf 7449960551) (lf 134703730999366) (lf 7449960551) (lf 7449960551))) (node (node (lf 7527046286980976582794) (lf 105560230330379) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 130303739125901) (lf 8265096207105371308084) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040714443) (lf 1130494775062216712) (lf 16040714443) (lf 16040714443)) (node (lf 16712130743) (lf 1071931485487562760) (lf 16712130743) (lf 16712130743))) (node (node (lf 117108257235077) (lf 1117024658043895920) (lf 117108257235077) (lf 117108257235077)) (node (lf 12148170915) (lf 1026920777712959542) (lf 12148170915) (lf 12148170915)) (node (lf 135254830104726) (lf 16442900502) (lf 135254830104726) (lf 135254830104726)) (node (lf 3162391) (lf 999880487445512212) (lf 3162391) (lf 3162391))) (node (node (lf 17594132414484) (lf 1116976278525526040) (lf 17594132414484) (lf 17594132414484)) (node (lf 4362469408) (lf 8412670166292385923136) (lf 4362469408) (lf 4362469408)) (node (lf 15369789603) (lf 134701315047462) (lf 15369789603) (lf 15369789603)) (node (lf 3244399) (lf 7231979450987862016036) (lf 3244399) (lf 3244399)))) (node (node (node (lf 11074183301) (lf 1116991671687872519) (lf 11074183301) (lf 11074183301)) (node (lf 10847144912192639614982) (lf 7822338316140471222316) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 120410416455883) (lf 9150621005030519259220) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584202800) (lf 1130534362313244752) (lf 7584202800) (lf 7584202800))) (node (node (lf 1695879) (lf 1117002668079775816) (lf 1695879) (lf 1695879)) (node (lf 4228243495) (lf 9150620987438333214772) (lf 4228243495) (lf 4228243495)) (node (lf 132505178595533) (lf 134699301928968) (lf 132505178595533) (lf 132505178595533)) (node (lf 140754267570412) (lf 91268860657676) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 10256632915856606773254) (lf 7822230218754297856024) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638307680279) (lf 1080969471201902650) (lf 34638307680279) (lf 34638307680279)) (node (lf 52232909840411) (lf 16845586458) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195173) (lf 999881586957139990) (lf 3195173) (lf 3195173))) (node (node (lf 4228112411) (lf 864776894657544220) (lf 4228112411) (lf 4228112411)) (node (lf 14161584323) (lf 9150611986836148224064) (lf 14161584323) (lf 14161584323)) (node (lf 65428391780391) (lf 138000118513706) (lf 65428391780391) (lf 65428391780391)) (node (lf 83572212318232) (lf 7231979452087373643814) (lf 83572212318232) (lf 83572212318232)))) (node (node (node (lf 9731907717) (lf 100064887128118) (lf 9731907717) (lf 9731907717)) (node (lf 11879620745) (lf 8855464070661142249516) (lf 11879620745) (lf 11879620745)) (node (lf 43985633099788) (lf 9150666044325327929434) (lf 43985633099788) (lf 43985633099788)) (node (lf 974899) (lf 7674521149379438624776) (lf 974899) (lf 974899))) (node (node (lf 1812127763) (lf 1008926172627337306) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446959) (lf 7822284278442500816950) (lf 62126769446959) (lf 62126769446959)) (node (lf 8855446076609906933904) (lf 1130507969470382092) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3162371) (lf 855760900920426508) (lf 3162371) (lf 3162371))) (node (node (lf 48930482233353) (lf 1080947480969297944) (lf 48930482233353) (lf 48930482233353)) (node (lf 34638576050203) (lf 1026937269984591930) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510338127) (lf 138001460477984) (lf 6510338127) (lf 6510338127)) (node (lf 3326257) (lf 114359544709146) (lf 3326257) (lf 3326257))) (node (node (lf 53330676293661) (lf 8265060165114212745244) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907840311491) (lf 8855392028460266979400) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892553) (lf 16443277380) (lf 1892553) (lf 1892553)) (node (lf 819740903416971292) (lf 107763951239216) (lf 819740903416971292) (lf 819740903416971292)))))) (node (node (node (node (node (lf 548869) (lf 864776899690758172) (lf 7453340386469849055280) (lf 548869)) (node (lf 10625756967207516225560) (lf 9150539909450900865052) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 117111478853765) (lf 8486511190180933402696) (lf 117111478853765) (lf 117111478853765)) (node (lf 16712081609) (lf 16443375696) (lf 16712081609) (lf 16712081609))) (node (node (lf 13490135177) (lf 105557411708939) (lf 13490135177) (lf 13490135177)) (node (lf 1400875) (lf 1080958476085968940) (lf 1400875) (lf 1400875)) (node (lf 130305886871749) (lf 1035951066711900256) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023669) (lf 693629115311538184) (lf 2023669) (lf 2023669))) (node (node (lf 12013707411) (lf 119853881704459) (lf 12013707411) (lf 12013707411)) (node (lf 1369155863667154990) (lf 864791191127326774) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1745107) (lf 1130517865075179532) (lf 1745107) (lf 1745107)) (node (lf 3252619) (lf 76971720097804) (lf 3252619) (lf 3252619))) (node (node (lf 84122707067016) (lf 7527172385566955733016) (lf 84122707067016) (lf 84122707067016)) (node (lf 32438948806682) (lf 1008926169741606970) (lf 32438948806682) (lf 32438948806682)) (node (lf 15101321423) (lf 134703730999328) (lf 15101321423) (lf 15101321423)) (node (lf 3195205) (lf 8191210137324945391642) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335431) (lf 94561892663307) (lf 13556711498) (lf 1335431)) (node (lf 1351717) (lf 7379508371979579588652) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 954875278302806092) (lf 1646665) (lf 1646665)) (node (lf 15906676909) (lf 138001460691006) (lf 15906676909) (lf 15906676909))) (node (node (lf 9887797121270128132100) (lf 954868683179196480) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1417261) (lf 8265042163909842763828) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 1103458883646619656) (lf 7449747535) (lf 7449747535)) (node (lf 2040053) (lf 7231979435594699227144) (lf 2040053) (lf 2040053))) (node (node (lf 83417800140907063963435012) (lf 1080989264223535204) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 132504104607889) (lf 8855392018564662329398) (lf 132504104607889) (lf 132504104607889)) (node (lf 134154714497220) (lf 134700107087892) (lf 134154714497220) (lf 134154714497220)) (node (lf 3326221) (lf 81369766297620) (lf 3326221) (lf 3326221))) (node (node (lf 120407194820755) (lf 9150539907251877609496) (lf 120407194820755) (lf 120407194820755)) (node (lf 864796144030826654) (lf 136347495776314) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101313232) (lf 137999715713060) (lf 15101313232) (lf 15101313232)) (node (lf 3342673) (lf 936853181466918944) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630618117) (lf 98959939239947) (lf 8781587032269226901566) (lf 4630618117)) (node (lf 12148056197) (lf 7822284272944942678060) (lf 12148056197) (lf 12148056197)) (node (lf 114362699776136) (lf 9150566961834990714964) (lf 114362699776136) (lf 114362699776136)) (node (lf 110620845065368920025317422) (lf 138003608223814) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9961593105864873558022) (lf 1116998269764829248) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 1062946280693907596) (lf 8855419039062914973748) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62127843434569) (lf 16845438984) (lf 62127843434569) (lf 62127843434569)) (node (lf 8121139288) (lf 5682272791614206427148) (lf 8121139288) (lf 8121139288))) (node (node (lf 117110136283269) (lf 8486204919017992585240) (lf 117110136283269) (lf 117110136283269)) (node (lf 1482805) (lf 9150620988537844842550) (lf 1482805) (lf 1482805)) (node (lf 48933972287513) (lf 1130514567211335702) (lf 48933972287513) (lf 48933972287513)) (node (lf 3326231) (lf 10066591766) (lf 3326231) (lf 3326231))) (node (node (lf 86321998758028) (lf 8855211860285916020764) (lf 86321998758028) (lf 86321998758028)) (node (lf 140750441922736) (lf 8265123235300205346880) (lf 140750441922736) (lf 140750441922736)) (node (lf 55531981545509) (lf 1130525563401519142) (lf 55531981545509) (lf 55531981545509)) (node (lf 83571943604235) (lf 8781587017975575740452) (lf 83571943604235) (lf 83571943604235)))) (node (node (node (lf 188423) (lf 100064886734902) (lf 188423) (lf 188423)) (node (lf 15503515811) (lf 8412670155297269645356) (lf 15503515811) (lf 15503515811)) (node (lf 927853687049044106) (lf 1008926170412744794) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16175194321) (lf 7453115184498247565320) (lf 16175194321) (lf 16175194321))) (node (node (lf 9731940489) (lf 1080976068271767563) (lf 9731940489) (lf 9731940489)) (node (lf 12819243183) (lf 900819985864540214) (lf 12819243183) (lf 12819243183)) (node (lf 114912724066449) (lf 1130484879725854732) (lf 114912724066449) (lf 114912724066449)) (node (lf 7919747166) (lf 765688908372852748) (lf 7919747166) (lf 7919747166))) (node (node (lf 6715326495144419672198) (lf 8855247886883911794712) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015642841239) (lf 1035937872303685690) (lf 105015642841239) (lf 105015642841239)) (node (lf 50033282596890) (lf 1130517866014703642) (lf 50033282596890) (lf 50033282596890)) (node (lf 3309863) (lf 84668301180954) (lf 3309863) (lf 3309863))) (node (node (lf 10671579287) (lf 1116978477548388380) (lf 10671579287) (lf 10671579287)) (node (lf 1613893) (lf 1116998268758081600) (lf 1613893) (lf 1613893)) (node (lf 16577847527) (lf 1130507971886301232) (lf 16577847527) (lf 16577847527)) (node (lf 1008889888475185176) (lf 111062083518506) (lf 1008889888475185176) (lf 1008889888475185176))))) (node (node (node (node (lf 548875) (lf 954848892238331932) (lf 114361960628286) (lf 548875)) (node (lf 2886000675) (lf 8855419025868775440412) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182341) (lf 8486529204579442917448) (lf 125908377182341) (lf 125908377182341)) (node (lf 1117024664420122824) (lf 16443490398) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 221195) (lf 123154631229498) (lf 221195) (lf 221195)) (node (lf 32438613270563) (lf 9150404814656219037748) (lf 32438613270563) (lf 32438613270563)) (node (lf 114912724033677) (lf 1117015860944126048) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007219) (lf 1071931485487104008) (lf 2007219) (lf 2007219))) (node (node (lf 12013756563) (lf 1117012563684425818) (lf 12013756563) (lf 12013756563)) (node (lf 132503030849709) (lf 8265042165009354391606) (lf 132503030849709) (lf 132503030849709)) (node (lf 1794259) (lf 1130534357749841932) (lf 1794259) (lf 1794259)) (node (lf 3350935) (lf 8781587004781436207116) (lf 3350935) (lf 3350935))) (node (node (lf 32437673631771) (lf 8486403077401597247512) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362592315) (lf 1080983764853276730) (lf 4362592315) (lf 4362592315)) (node (lf 1008928926708908190) (lf 16845045792) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211591) (lf 84668301492250) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597579) (lf 918828891312324652) (lf 15972810840) (lf 1597579)) (node (lf 55528894275589) (lf 7084369473998944649260) (lf 55528894275589) (lf 55528894275589)) (node (lf 48933703852103) (lf 8412724216084984234060) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129856929895) (lf 138001863196740) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 112711552868493) (lf 981890281211904064) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055082509) (lf 8855337974269622157364) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 1130485978969063432) (lf 6375989319) (lf 6375989319)) (node (lf 2023543) (lf 8191210127429340741640) (lf 2023543) (lf 2023543))) (node (node (lf 99516339626131) (lf 126450951569419) (lf 99516339626131) (lf 99516339626131)) (node (lf 3959857203) (lf 8855419040162426601526) (lf 3959857203) (lf 3959857203)) (node (lf 14967005335) (lf 1130534358286712852) (lf 14967005335) (lf 14967005335)) (node (lf 3260687) (lf 7453277320681902964756) (lf 3260687) (lf 3260687))) (node (node (lf 981870491076804746) (lf 8855446045267516456984) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 864796144030826654) (lf 8412616123096857378880) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1859683) (lf 1130534359360454692) (lf 1859683) (lf 1859683)) (node (lf 3277145) (lf 1071971067906097184) (lf 3277145) (lf 3277145)))) (node (node (node (lf 9463472261) (lf 954862086109429812) (lf 909834882774548548) (lf 9463472261)) (node (lf 125905692565637) (lf 9150449846254446313516) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979639883) (lf 9150593983432754987092) (lf 58829979639883) (lf 58829979639883)) (node (lf 1080995317645164718) (lf 134703731114058) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1433745) (lf 1026930675532202056) (lf 1433745) (lf 1433745)) (node (lf 3288719403) (lf 1008905279691817012) (lf 3288719403) (lf 3288719403)) (node (lf 62128917192777) (lf 1130511267736879112) (lf 62128917192777) (lf 62128917192777)) (node (lf 140754200477940) (lf 7453178237092054122508) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 7822230218758660702340) (lf 7379472332187444281368) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3557064724) (lf 918839882200645690) (lf 3557064724) (lf 3557064724)) (node (lf 66526963769369) (lf 1130534358420930582) (lf 66526963769369) (lf 66526963769369)) (node (lf 3277083) (lf 93468555034646) (lf 3277083) (lf 3277083))) (node (node (lf 10537304204) (lf 9150395794262824747036) (lf 10537304204) (lf 10537304204)) (node (lf 5033730115) (lf 8412724209487914467392) (lf 5033730115) (lf 5033730115)) (node (lf 6778552356) (lf 16845717546) (lf 6778552356) (lf 6778552356)) (node (lf 702645113813434392) (lf 107763280150566) (lf 702645113813434392) (lf 702645113813434392)))) (node (node (node (lf 1237127) (lf 900819990092513334) (lf 1237127) (lf 1237127)) (node (lf 8486322024707295297670) (lf 8265123224305089069100) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1679437) (lf 1026940568922259546) (lf 1679437) (lf 1679437)) (node (lf 132507057660081) (lf 7231790284410349322248) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14026940553) (lf 1035944469373550603) (lf 14026940553) (lf 14026940553)) (node (lf 16040452267) (lf 1008906378532044854) (lf 16040452267) (lf 16040452267)) (node (lf 132506252353737) (lf 137998104789004) (lf 132506252353737) (lf 132506252353737)) (node (lf 17249018097) (lf 104463000387596) (lf 17249018097) (lf 17249018097))) (node (node (lf 48929945346069) (lf 9150404799263056248856) (lf 48929945346069) (lf 48929945346069)) (node (lf 1107989974220161190) (lf 954875276826345530) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1126021967331868874) (lf 134701180551200) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3309867) (lf 7674611231267590848538) (lf 3309867) (lf 3309867))) (node (node (lf 14966579351) (lf 864776897476165660) (lf 14966579351) (lf 14966579351)) (node (lf 55531042054213) (lf 918844282260521032) (lf 55531042054213) (lf 55531042054213)) (node (lf 16711999717) (lf 1130514568956166192) (lf 16711999717) (lf 16711999717)) (node (lf 83572212711448) (lf 130853293113386) (lf 83572212711448) (lf 83572212711448))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008892087766876188) (lf 13153910852) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 9150593952646429409308) (lf 12013838499) (lf 12013838499)) (node (lf 8412670170696942895236) (lf 1035937872572366920) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 60480320979018) (lf 1103489673596534846) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 1269899) (lf 9329000506) (lf 1269899) (lf 1269899)) (node (lf 90067113590792198824411146) (lf 1116991671687921716) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 936861435992506508) (lf 9150621013826612281444) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023603) (lf 8191102041038283653128) (lf 2023603) (lf 2023603))) (node (node (lf 29139004465171) (lf 123154631311456) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953460909) (lf 7822338321638029361206) (lf 12953460909) (lf 12953460909)) (node (lf 14698569875) (lf 1130493676355878932) (lf 14698569875) (lf 14698569875)) (node (lf 3260681) (lf 675621313871790100) (lf 3260681) (lf 3260681))) (node (node (lf 50031738740763) (lf 8265060162915189489688) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362592287) (lf 1080987063388209210) (lf 4362592287) (lf 4362592287)) (node (lf 53332689952801) (lf 1130496975964553252) (lf 53332689952801) (lf 53332689952801)) (node (lf 3342663) (lf 12751192096) (lf 3342663) (lf 3342663)))) (node (node (node (lf 7158066364012550996100) (lf 1008900883859898412) (lf 882809986475393086) (lf 7158066364012550996100)) (node (lf 12148056227) (lf 864785690750566444) (lf 12148056227) (lf 12148056227)) (node (lf 44535120437257) (lf 9150611993433217990732) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856897071) (lf 138001863344196) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 6346382602072256233604) (lf 1026926274868150283) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318390292645) (lf 8855355988668131672116) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966989007) (lf 1103472077786349576) (lf 14966989007) (lf 14966989007)) (node (lf 974951) (lf 909801897425715208) (lf 974951) (lf 974951))) (node (node (lf 99516339658901) (lf 131948912394251) (lf 99516339658901) (lf 99516339658901)) (node (lf 3959840803) (lf 8855446061760190873654) (lf 3959840803) (lf 3959840803)) (node (lf 135254830104726) (lf 1130494776001740822) (lf 135254830104726) (lf 135254830104726)) (node (lf 3195157) (lf 882786896731209748) (lf 3195157) (lf 3195157))) (node (node (lf 18143888236557) (lf 9150611964845915668504) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362584112) (lf 7822338327135587500096) (lf 4362584112) (lf 4362584112)) (node (lf 7181492323) (lf 16845684774) (lf 7181492323) (lf 7181492323)) (node (lf 3318163) (lf 792723700276658212) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000375941) (lf 1035926877187244043) (lf 1071971067906162768) (lf 10000375941)) (node (lf 30239724199971) (lf 8486403088396713525292) (lf 30239724199971) (lf 30239724199971)) (node (lf 99740291233317385855918090) (lf 9150611997831264501844) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1974385) (lf 134704133767248) (lf 1974385) (lf 1974385))) (node (node (lf 1695883) (lf 109960491778120) (lf 1695883) (lf 1695883)) (node (lf 3154468903) (lf 8855464075059188760628) (lf 3154468903) (lf 3154468903)) (node (lf 12396716473473078771784) (lf 1130514566271811592) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 2105589) (lf 9395503116) (lf 2105589) (lf 2105589))) (node (node (lf 84022336846697872777953286) (lf 6715425574329711493144) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1098977826827436180) (lf 1026926274868150330) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12691900407449987383320) (lf 1130496975293464602) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3277089) (lf 122055857782806) (lf 3277089) (lf 3277089))) (node (node (lf 4228128799) (lf 8043600157037493141532) (lf 4228128799) (lf 4228128799)) (node (lf 5570650179) (lf 8486529200181396406336) (lf 5570650179) (lf 5570650179)) (node (lf 1892455) (lf 1130514568553513002) (lf 1892455) (lf 1892455)) (node (lf 810731504870522904) (lf 11140792358) (lf 810731504870522904) (lf 810731504870522904)))) (node (node (node (lf 9740205143286557491204) (lf 981884783653765174) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11879637129) (lf 8486511174787770613804) (lf 11879637129) (lf 11879637129)) (node (lf 44535388872717) (lf 9150621008329054142554) (lf 44535388872717) (lf 44535388872717)) (node (lf 9445818464107209818288) (lf 8191020976244990836744) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1543675923) (lf 1117009263874179083) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959783715651750) (lf 1080963973643714614) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8265082710607389065360) (lf 1130500272888872972) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17248952513) (lf 7231979437793722482700) (lf 17248952513) (lf 17248952513))) (node (node (lf 18143619751945) (lf 981868287690752024) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653868811560468630) (lf 112157300195386) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956382669815962) (lf 138000520839200) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244337) (lf 104463939911706) (lf 3244337) (lf 3244337))) (node (node (lf 53330676293663) (lf 8265042150715703230492) (lf 53330676293663) (lf 53330676293663)) (node (lf 112713432342723) (lf 8412670170690432434248) (lf 112713432342723) (lf 112713432342723)) (node (lf 16175128777) (lf 1130534360165761072) (lf 16175128777) (lf 16175128777)) (node (lf 774704907143184412) (lf 855777393594843178) (lf 774704907143184412) (lf 774704907143184412))))) (node (node (node (node (lf 1335429) (lf 1116978478823964700) (lf 720966) (lf 1335429)) (node (lf 15235080355) (lf 8855473069064303984668) (lf 15235080355) (lf 15235080355)) (node (lf 98531217785703672605851654) (lf 1117002666804592712) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175177957) (lf 1103492972131467326) (lf 16175177957) (lf 16175177957))) (node (node (lf 24740957888517) (lf 136347495383051) (lf 24740957888517) (lf 24740957888517)) (node (lf 783720904639398026) (lf 8855301945472603127860) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1695823) (lf 1080990361923174502) (lf 1695823) (lf 1695823)) (node (lf 1859795) (lf 114358336749576) (lf 1859795) (lf 1859795))) (node (node (lf 29138736029701) (lf 1117015860944044043) (lf 29138736029701) (lf 29138736029701)) (node (lf 132504104607917) (lf 8043735279319965663286) (lf 132504104607917) (lf 132504104607917)) (node (lf 48384216547348) (lf 16442884116) (lf 48384216547348) (lf 48384216547348)) (node (lf 3195149) (lf 693635712381304852) (lf 3195149) (lf 3195149))) (node (node (lf 85232590957989897477251082) (lf 8265096191712208519192) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4228309039) (lf 126450951569466) (lf 4228309039) (lf 4228309039)) (node (lf 53332622835744) (lf 1103486373316771876) (lf 53332622835744) (lf 53332622835744)) (node (lf 3178833) (lf 13959299104) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2483101701) (lf 94567328989228) (lf 1071961172301365310) (lf 2483101701)) (node (lf 125906229436579) (lf 1035922479140782124) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027399365) (lf 9150666036628746534988) (lf 14027399365) (lf 14027399365)) (node (lf 7449960527) (lf 138002265882694) (lf 7449960527) (lf 7449960527))) (node (node (lf 7527046286980775231620) (lf 105562445267008) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318390243469) (lf 954862084163272756) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040845519) (lf 1130496974085505032) (lf 16040845519) (lf 16040845519)) (node (lf 2023655) (lf 8781650052977196253192) (lf 2023655) (lf 2023655))) (node (node (lf 117110136316053) (lf 1117024657037197323) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148170899) (lf 8855464076158700388406) (lf 12148170899) (lf 12148170899)) (node (lf 53332287332425) (lf 16845553686) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211543) (lf 936830092259754004) (lf 3211543) (lf 3211543))) (node (node (lf 17594132414476) (lf 9150666008041444212760) (lf 17594132414476) (lf 17594132414476)) (node (lf 141300197744817) (lf 8486457142587358347328) (lf 141300197744817) (lf 141300197744817)) (node (lf 15504007363) (lf 137999849930790) (lf 15504007363) (lf 15504007363)) (node (lf 3285391) (lf 7674701308757696561188) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221666949) (lf 1116991672695062580) (lf 13221666949) (lf 13221666949)) (node (lf 10847144912193109417990) (lf 8412634126500250615852) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 120410282221763) (lf 1080980466318524500) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129789599792) (lf 134706147213400) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 1433759) (lf 1026932871938015243) (lf 1433759) (lf 1433759)) (node (lf 7449468967) (lf 1080962874132480052) (lf 7449468967) (lf 7449468967)) (node (lf 123709085573321) (lf 137997836812296) (lf 123709085573321) (lf 123709085573321)) (node (lf 7986864223) (lf 7453232280287582666764) (lf 7986864223) (lf 7986864223))) (node (node (lf 10671562903) (lf 8043591147639215128600) (lf 10671562903) (lf 10671562903)) (node (lf 34638307581975) (lf 1116998268757737530) (lf 34638307581975) (lf 34638307581975)) (node (lf 50033349713947) (lf 1130507970409906202) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162407) (lf 1071939182068957206) (lf 3162407) (lf 3162407))) (node (node (lf 6375596059) (lf 900805692213379100) (lf 6375596059) (lf 6375596059)) (node (lf 15235326147) (lf 1035933474525855808) (lf 15235326147) (lf 15235326147)) (node (lf 61029808136231) (lf 1130525563669954602) (lf 61029808136231) (lf 61029808136231)) (node (lf 864774695634010119) (lf 855775194571587622) (lf 864774695634010119) (lf 864774695634010119)))) (node (node (node (lf 10268778629) (lf 1080963975456096310) (lf 10268778629) (lf 10268778629)) (node (lf 1450149) (lf 9150611975841031946284) (lf 1450149) (lf 1450149)) (node (lf 42336164282380) (lf 8486529217773582450784) (lf 42336164282380) (lf 42336164282380)) (node (lf 811091) (lf 675614716802023432) (lf 811091) (lf 811091))) (node (node (lf 3422773267) (lf 1035947770123173978) (lf 3422773267) (lf 3422773267)) (node (lf 62126769446957) (lf 8043645207327418089526) (lf 62126769446957) (lf 62126769446957)) (node (lf 8855446076609772716176) (lf 1103489670241091596) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3187075) (lf 8781505939988143390732) (lf 3187075) (lf 3187075))) (node (node (lf 84122774184073) (lf 1116976278525132824) (lf 84122774184073) (lf 84122774184073)) (node (lf 32439015923739) (lf 1035944469373550650) (lf 32439015923739) (lf 32439015923739)) (node (lf 12913153249393756454942) (lf 134703328296992) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244351) (lf 10335485978) (lf 3244351) (lf 3244351))) (node (node (lf 53330676293657) (lf 8855355975473992138780) (lf 53330676293657) (lf 53330676293657)) (node (lf 125908377182403) (lf 9150539933640156676168) (lf 125908377182403) (lf 125908377182403)) (node (lf 16712081637) (lf 2007110) (lf 16712081637) (lf 16712081637)) (node (lf 85765799510027) (lf 11811733552) (lf 85765799510027) (lf 85765799510027)))))))
set_option maxRecDepth 524288 in
private def p37912 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d9c37f870d0e221e548b25111907e46cc04a91a50d221a642f581ed21f638546f282d51b62375465f84b1236a03ac88880e32216375c1e9841f0f1a1e5437f870d0e221d9c03c800504b544460f690fb1aae458403783b101ca0d6c25b825f1bbe1d8c0ef9110a36b1b543698677236146ce04a82ed05420aec14251b185aa1b448b08d571baa376465f84b10cb231d45d08197233f031c394872d0dfe1c1c388879122cb459403c49b9812a20fc34886990bd607b487d8e151bca1b5436980e72356111433b919f137146be063841f0e5a46b63e08790a34707b487d83ad07620ecc1ad83070ee61bfc394875f018e097c8d149b9810e26e434d8689088618342938ca318b61524706519f884e469416a869b0d22196472084b1233e14ca8d5c427088a46828d4c7670f6e1e528d0d1a50d221a642f586d50da619dc8d051a7993e2e841488302a34b01a40358dbea343024416a86d12342129c32c8c9f18ea2e8414883030ee61bfc394875f018e465c8d1c1971aa946866e18e41232e12c43b3870d0f2a108a8cfc1ed00de37646e18e4105da0ec4072835b0976097c726876707a61c343ca841ea33b096c8cdc2090549466634d86910a65465e107825aa32b0f4c20f51939bda462e2ef918aa2170254368910aa3230a445d0518f8da61a743488373231b0f241d4518b87a610928c4c2ed21bd461e2ef841ea30b00c4152518380d2096487e82091b96460617682a4a2b312c46f650fb812e43ea8a9c5df084520fe178883f03a2451a41fce1522b2454a41dc83f0c7a20ea8acc2f10da60f241d483ad06b60dac0f881e91bca024469f827b22b145fe2588e46a2a7454c8a191011b9d45f603a800302ad45a68b480c6a2f7028c18091798e3e1dd63e28774a2ef026c25a80e4a2db45b406351758f821d028b9cbe50c7a2f828b8c74122df1f043965159998e019c16a8d7b1aba45640b880fd22db1cbc8b5d09f02ad454e13a9152a2d31cc4182877b8e1a1dea8b3c1db03be35328b2c007083d458e0358d44a2c3023c0488d56a2a70bc4369915321bd36766ce82a91b9d457e3e1873ca2a7454c6ce515d812a06cc0da80b700ae345a8a9d1531bc9449e0339126a2b701d48abc0c721e743cc38851539c2a0bc404a91531b9e08340f681f103a2038415482db0122455c3b986ff0e52456669f8e1100ce12cc063515785b6025436883030cb234fc704806722ae442c702474f8f7e1d3a8abc2db012212b4309829922ab43bc3b6515384360a928a8d13b0ea1453e1688069018e43e439683b30e0e0ea43b1835b04b1445e88b875ea29b076c0ab514b8602429c12c51498f861d7a8a3c6d321bd45163e2874aa2871b548a0c2c705960264176913ca27f0b2c89ec2150549423e23786d1091212147258e3b1cba01ac25183cd085244e473184bb0b1e1644847513b8f861e3289cc4a300d6077c89bc0c70e5a1c1c3c8841ca26b1d441015133875a03941d9849f040244c6063912fa1e61d42896c6d12257025c0d650eba1d606dc04a8d0ea1cb1a74348806f00e20dcc87251298dfe1c4403a512781fa4496063872d22471c1c3a08158a24307a486c511f80d205c40ab911d84b21d0c3df8764a237055c03a91198e7a445e3e18710a22b1d4c889c7c50e6d440604c9100a2231c1c887c72d018d443603490f8a2171214234509981364262884c745041e0964883c70d0ecd44162d98616a2071d9c063870d0e6143ee36890faa2030bb415050ff812e43ea87ec20f04b143ee08581b0a1f30c0487bc0c721eb1dcc879c7c30e5143c618087730dfe1ca406384a31c9543be38190ed8e56031a875c1b3036a06dc6978d0f21d3015c05b50e7895e392a872c0d901b60ec2871c0cd21c3033c1d850df87920eb286ec6b70dd1436e1248352a1b31b4486bc09703610eae34d86910a710ea61d580df0751435617a865501c20eb2869c54b0d8d434635584010a4d1b3e35586cea19f087410f86a4a19b020c0c450cb82c20dca864c6b30d8d431e0ca81bca18b1ac437550c18d5a4302861c2f9076d430619d8354a17f1af485750bd8d6e1baa85dd09b006d42d63538507216942e62818562a16f1ae437550b5828a14a2859c139039142c63558507027214a2857c6f3064f1a9c3674315864e0c5407246638cc61b7227fc0310066170a1e8c5610b92172c33d83d1009a178c10584fe8dfb0bac14f45058c4a102424a44ff8a0614141f980170f0a1f0c37e44f589ea034427f50ad8d720e4c1b150ab803a00cc20943538d5a0d4a854c303214f1d7c852c7c30ee5428e06680d10b1d42863c9909f8f7e1d0a84ec0d701ba00da84dc21704321a9284cc4bb08d9425e25f80e4a12b128426a50938206052a848c4b709f9423e20e908d89a2422e3c690898f861e7a843c2e90ca514ee29d86950a69421636985aca107168c36e5081896e13f4066858ea0ff335c2ae8ce0a0fb1be436e507781360f6c83b507b896e163a83cc06d01de11040445077890612d423250758a22144c351868d06a6094411f8036a0e71ad4365c54f0d9541c634d868d0db941be2268560a0db1a6c346906b8c521b72834c44d0acd137e26f84f101c9419e35886c8a0cb1ad436550638a16143401b50618cfa0d2282fc2ff0cc1417619a838b0701416e10d82eb04dd416626584cf1865) (ReplayFast.packedGroup 6 0x1134726518d85f21b4c8c691d505f2063c17a869d0d221b4c1b981ed21bd476625c80e4a3af0b3c1688db0a3ab0be40c786d307920ea413690d4a3a712bc6df51d181ce46e2874c1052241344e06680d321d1339e8e88d1319ce06d46754d13837606dc68951d19a2a35440dc8cee9a2f345c0b58d34a39f03848e6c6550bf21942698c32f069128fe51f8d3103a634ca8e5c1d11aea074c0ea8d5721f634e28b5d16b00d21cbc3b280c70c8609828c8c7c30ed527168c889c519e9453e04c82ed05420a941538209229d47263688469215211bc8e3c03b0149471610785df04c126e603490fd1372097a8e1c7c10ec5469e69c8d1b197e468e0b68156a3230abc1558d96a31f1d548c4c7c10e291eee03487baa2f3184c6e0470780ce1c1a8b7c4331ca144461ed849ca1ef03841d850a98da2026c2348d03090a3902718c4b11b7d2f9e8338be697bf2f7c31a91728e0f031c39687070e82057264fc635060528fe0ea81db1aa11dd63b687750605063e41f818f231d27161548cf08f7700f403a418f907e1eec0c746ff9b82177c71f418f831e1bfa482d179014d1c7e3e2871e8e0743dc18146ff907e36da0c7ce15107e07b487d818f120a2a0c4e291611c2a177c10780691bca0b5471f8a3f193e0a643b5876d0dfe1c0c3b9876121fa0d6c1d483b30601327e31e8e14947f38542ef8de505aa1b5436982ab1a06442c33b8e41094e196431e820f00d21b4463c8ba5147e065c37f80c70ee61cb4183870707661d8c1d48b6786b643f2482c1ed21f6063c41f8e15120a2a0e6aa8a1f8bbe358a482ce15138a07b40c78de5107e0e2450f90fb22c2184c4828dbf0bb7176c3754905895a0b540ef855d1b7e1b4448283d308b243bc3cd4a1f9c2a063c1c485dd143e1baa51fc7290ed6031c0cb829c943f063c70a85dd138a184c368855d0c6a31e430486c918f527160c78e15107e36c44dcc5df1ba920ee07587bd80b202da3ddc09905da0a844dc81ed0daa1b4c140918905891c360488069041e465c14c87610c8f1f143b64295a2de1d8a0fac069232d063e70a8de505aa20fc36a86d30d321a442f5870d031e07d404a8295054e0aa44e2883b0cee1804075910b0c8e184c1488e3f1b522d9c02c82810176335c247842d1c61191e8ca8091234a305c3238c930f761ef438187070f361d8c8cb8dbf1b820f4c22a83ed0b9d271636991b705fe0a441e48bde9077464464f429583ea063c048883f234a1a4434c85eb03da43ec70a8de505aa1b5436982951aaa083c8cb875f0ec21bfc38187730eda0a643098d65221619dc6b38659234d0a5636a818f050e0a541628227048a07d4048870d107e469434886990bd638546f282d50da620ec33b89c5147e287c32c8dc3041e465c3b087030eda18c414c4a1f812a0b543688a1f193e31d45d080b50c7e11a407191a2947f02443688e4d232a370432c820f229e31d40cb8ba090771b540c78287052a0b14113824503ea0244386883f234a1a4434c85eb1c2a379416a910b138a370410791970ec21c0c3b682990c6220ea4e2c6d10c26305c5cf8c73192606542e78a1d07da02d461c483b9b8242a48cb429583ea063c048883f0d221a642f581ed21f6379470a86d50da61b445388a3f15022a0c14a86130c7e19dc8858dc11aca065c8a741f5831e024441f91a50d221a642f581ed21f638546f282d50daa1b4c36891430396470c8e282ab14e228fc54091111506271414a80e30cee065441d8d551aa229dc0fa914ea38b02446798ceb19de465c0e9910290771b4441d8a71147e2a0454189c50c2613a40ca84691ac9470e368849f094e12cc25891951a063904723809b08d20aac2c784e91505444616a86d114e228fc54086312345063e41f91a51c2a379416a818f137236c46ea8cbf0962444467a91b3234147060e981b7018e02948dec7290f861c72888d1bd031e20fc4dc8cbf1baa02548888431085a37646e980eb091e46fe02d80baa37b063c41f89b9197e37548a19111236710cc6ee49b981320bb415091b32285063e0f686d323121c3441f91a50d221a642f581ed21f638546f282d50daa45846d88d571baa12c44dc80ef2356063c14082c51b2e082c12d875f0dfe1dcc8dc8cf523770abc18151b9812a013c05b418f85aa0a046cb820b04b61d8c383872d236e063c3188a1c831f063c06351b78c622e7a50fc6d118ea2e840ca8a1ea35701bc8d5808902fe07228d5c04f00a207324dcce151baa1c3441f86910d3217ac6f286d50da619dc6ec8659183210bc6ee470d907e469434886990bd607b487d8e151bca0b5436a86d30da2109c4dc914322021c3467a8db11aae375425891a1197e111433b8dd90cb231d45d081950396287a8d0c03b22ca01e412d8711002a1bfc3c6841e8e1b07b487d89b9228644048b08427107e1a4434c85eb1c2a379416a86d1234246ac386809b096a11a427291b705562a0e5408631150546de8d28cf31a0632a48cb84b122c926e6213883f0d221a642f581ed21f6379470a89b92366458488891a10e1a442e25a910a8e1b0b543869195895a12c471f470da34a1b443868dbf1ac638fc8cb86130ec62e7c6398707032e443a386d1b7232e1d9c8b2870d19ae1e548ca51b78da235546e0861307a62e7c639841f032e46d63cb870f818e1c3c39951658ebe)) (q (ReplayFast.packedGroup 6 0x47d28e3c42724d6388c8e38e190872389a935c43b1c4d471e92b8d5f01fa023c0b881d101c2033403281590e7a1f0c38e875124d6080c2c884f708de123c8e38cfca4d7033406981b5036e348c67e805724cb123c05c5261a4ae0d6c1d4835f1abe03f40b881d100ca06cc93082032247448c3aa5261a4ae072c1ad83a906be357c07e817103a201940ac873d0f861c449308e27084e164407080cd0b32388c21c84f7091e3862930c17124bb019403d4745876609741ad83a9072636e21c6c19b22461d3212ec17124ae0744032838d04ba355404792230e7a1d0c3e187bf0e221cbc3a280c724ba365492fc03f00e9497606680d300ca01d401c803b19e61ef405b8db30576475a918c03b24c91d168e98dc703e236e41da92311b6509760b8925703a249a492e8d5904ba354c15b925f1aad09760b8925703a2038406f80650416446c3a282df0f6e35b43b3825ca4bb0744934925d02e20194911873d0f861c449308cf7007601d2934c17105a2446a930c06502e2074491187430f7e1d9439e87c30e22038406f9261223601d416f8005007e498c12ec25d24cf175c32a5265836e028a931cde1056e36ba930c17103a2497e16b911a871b0e3492b81cb24bb01940b881d124ba488c39e87c30e221d0c3df876502e2074407080df00ca446c03a82d105ae0b7c002803f227a097491985d70caa378292ec17124ae074406f911b05a20b5c6ac92331aad0e3692b81cb036605c40aa81d101c2034c03286d11aaa023c07e92230e7a1d0c3a087c30f7e1f04388872f0e9a066c0ce838d1b8211a488584891b7e370c6dd8431008201da1c6c08f03a21a74348855d1b8e07c41bb8db923da0e3422780c6a4b701948ad525985b20b3c6f3525783d6495687d92538d221a6c29e512980ca44a2928c4b3248e439a927c2e11bc149361da8306a49710b420f52498b2e135a923c0e101be466e2f48654a2fb037c06990fd04b2466c6ba511b80ca1d143db876704b20044002911a8e8b019438c874522f9491625990e6852b0a5412f52438cd2364a576c6d1071e2bb2897c0c7225e081a920c39d110d44a68948728a47f12ac063523d9bce0d7c69d523ba3da2d6a3b7c7b70edd44f66cc8dcb013244f291cd2391ad90ade10a82b6a4730df46f047898f821e2291bc215058d48d63c18796a467025415c82a0a463127c7188dc9245f0ba4916c6690ca146f68de80c6a113031c26b90890e5148ae6e5837d1bcd48a604c82ea856f026415b82a29b1f463c1004d4b9b1e352a913c065014601dc912d1890e41488e07e8156a44307a490fc2e7075948760488296a40f481c063521ba1b204140e75219871e0eda90bc2e30549485687d869d0d2206048748370a42701940ea820102ae479e8ba87549a23436408290fb23ce34440bb8d32a4231e9c907c7830e4d48363b787b70e491ef604a80e9057e1ef2387c70f0f4d0bae10d82eb0549482e2168d60a4131edc38550f3818e43cc03b5131a2620812903c7bf0e5d363e6c78d3302fa32ba6c7c17502e632d26a5cd4b1b1e05c466f52058cd61942398c731018d480e6af90fb1a81437e87d8d5c8d130cbc1a541ad835a1a2486f8d5ca40312bc70e50dfa1be37ea8ffc4bf0a7947d61528dd0a1bf43ec36991f521be1a743488370a3eb1a74348837123db0ecc9019204a14b1dac8528300a1bf0f1c5434a4b94820e3c5254a87a4062d6a519cd6d0dca35aa344d0df035b06b434e86910d1247bc6ae90fb23ea07a41d68373062e0c941368a870c9a47b45404689a3fe1a7434892011abe28cc18b8689240528ce9008d5f23fe1a74348839d0d1228ca901c39d071e2c1a900d0fb23fe1a74348837124020c5c9018a32a4031a74348837123fe48045839203873a37ea900d1ff071e37ea8ffc69d0d22290418b830b16b647fc6ae90fb06e248028ffc3ad03d235720d6c69d0d2206b490191ff23de357487d91f503d20eb41b9832504da2e945cf864d23d947fe0d691ff1ab948161c98af4a3ff1a7434890fb06e22bd490291ff16b5481636983c4a40706b486f8d5d21f61a7434886d307860dc45ad920195ea47fe1c98dfaa3fb0c1c32b864aa3f7195c32650dfa1be35728fcc1ed06e5437e86f8de4a3ef42a4710428b812e0a2a8fad1ef0e6f07a41d8428b85460a8401880df21b106b614581ac8d1309e41b7428b9aba0e741c4838f21f61a7434886d306e20f1458341ad87060e1419c8335065e0a2c39b8689054e357c66590fb1a8247d467e91f11a4635f40b590fb1a8235f40ea91f11a46019c0ab873d0e861f0c3df87350eca06b487e80491b7209cc6d051f5855a0aac6d0827d1bcd1cde3448d5f1afa43ec6a081710e6d43ee0f390fa8e6f47cc03282a700ea1c4438987c30f8a1d7c39b90fd1b7206b467e82ad055636841388de6835b025c36891f11a46049c0d981ad035e033400e80b6a3e3025c36891f0a3e7025c368803b007a33f469191f1820a07140d746899aba47bc0f490df0d120eb28f7c2f505ce063a344c1e921f643a4344869d0d223794192831107620d541b9826d15be193456d91ed8c6a385286fc1e90da60be40c782f521bd47ae19a91e9873a0e0a8f3c17102da34528f2c2f523c712e48f0c6670ca1477e39b87c50e2547761978382a3b7355c3098d64a0ff41fc65851d5899a) (q (ReplayFast.packedGroup 6 0x292c8b4863f1ad90e3692b81ef033648a40e880651aae374469c81b7076a03f41c6839d2425365e032803f00ea1c543e08777060649341548dd09a7f066c914925703a203340328e1103de34fc69a8da11aa633c48ae8d9706fa0e3269fc2750335327e39480c6943f287c0f78e10943f05c469f477f876a0df451b470f8336494432b9257033648a48b081d100ca097441f86df018e1ca43e18773249a37ea36fd25905a6374212ed2470337495c0e880e101be019493a927703da066c32886570dbe09746aa8d731b72371c8e9808f018e1ca43e187730e1e49346d9470fa4e2066a12ec0df033649d4069806504ba1c3c6c892711bea0ed49308209041e0a946ef470f8dbe038406f819b0caa175c92b81d101a60194368870f0efe287c1528035041211b41ec80931ac9287e8b08d57041e0f623bfc4af1ac51c3e36f80e101be066c32a85d703a20194047870f0efe0f642578d848eff037c0698209041e1dfa387c08f04ba1b7c07080df0336194432b81d100ca49c450f870f018e0ed487a8306943f037c06984af1bda0ed49308209041e0a946ea470fa4ae066c873808f0c5a038406f8651193e1b7c0e880650e1e287a873d2711ab1327e9218d76943f038406f819b0ca2195c93886671bda37c42cb843109ad097636f80e101be066c32a85d724ee07b493a825d03a2019490191f51c52023c90083d88dbf038406f819b0ca249dc0f680d3143e0b7416882d71ba21b7c6f34a1f81c2037c0cd865124ee07b40698db905b20b4c6d88db30dbf0c6c150419ba4ee07b40cd837f86fe0b7c1708db886ff372416e8e2a833749dc0f6927524ae074406f80d300ca0dfc6e48d6d1b2638ac73190e7011e031c39487c30e22066c6f082a5042a36bc3a2817d1cc1066e92b8d6d011e074403290e7018e1cac3e2876d0e96038406680d30da20df41078297054e43ac0cd819f0026000c2ae8e5508d211b4725846f07b6470471d8d0f085a442c89c8e5c86ff49dc0f6927524ae0dfc6e38e291ad61b7c6ef837d22fe1b7c6ef820f24ae35ac04781d101c2034c03286d1018e1cac39687c50f821db43c8829d0c26394c2368e4707960f6c2ef924b1c711b7e92b8d6b011e074407080df01a6019436882a5006a08242368e53095a0f642ef8e4686ff49dc0f686df06fe287c92f8c9f03da1b948fa4c9f89660744032808f018e1ca43e1877303da0f6437280df01a637446f382a1054e327a50fd27703da495c3728d5e86ff1b4c93b81ed0dbe0f1c259925703a202441bf8d551abe35446ac820f076a49b236fc4b324ae074407080d300ca1b4436f81ad1aaa287c8b091db018e11b43968a831ac60f2c1ed87c11ac21e449254a1fa4ae074406f80d300ca0a94919820919d6023450f83d88dbf49dc0f686df0dca35f236fc4b303a2019404780c706fe1ca43e1871d24ee07b4372808f01be034c6e882a124660a9c9188cfc87af1b946e8437f89660744032808f018e1cb43e087630f221cac3e2879b0e521f0c38e927703da038406986d106fe11a4236846f07960f5c1ed84c322161b7c93d92791a0606dc8e4527b811e36ec6798041036e029293cc065230f177c8cb46df80ca35cc6c28d810bbe492a1ebc0d301c21b4493b81ed09660744032808f018e1cac3e2879b06fe11b41e5872d0f821e441eb8d731b163614218918687af49dc06986d101c207b425981d100ca023c063872b0f8a1e6c1bf846908de1ca43e1879f0dca388c70e8597086213421bfc08f09661b443728e210aba184c5c6845906fe1b7c1eb5277a4ea494a1ecd10304b50f5e1eb83d90d0949d612e81ef1a7d49ce2588d84a14f0a9c150425fa14e097a938c0e101be48b2937c6131ba149b616f8065018e1ca439687c30f821dcc3b1830704b6195c31785d717bd498616880e101be195432885d70cae096c853d0a7060d1dfe1528d748ecb18b40c7425d84ba1d943bf81f11af91d96930825d24ae35441af82dd0ec949ae107837d054e0a5a3b2c0fd03a201940ae87430f7e1d948be526184ba35ca576c39315d92bfe3688aff073a2d4a92fc6e51b71097612e81f10eff0554929474580ca497a12ec25d02e2495c0e880650e8a1dfc93492611abe379c07e922324261cf40d981b70f86471c67e871100ee1ef401f8da0a4c307443a2877f02e20b7488d477f8e8a495c12e817103a2037c0328d551b7203f4911926124261d0467981b3036a1f0468c877f1a2649ac6d882d907430df41d0474584ba1d146db526b854e019491982bb1b663654169803f060201d4932d1890eed498692b8d55011e09740b881d101be034c03281b704020e343ab837d0f7e36c439182a1054e00ec051438d81fa023c1c64745a4ae05c40e8806506be357c07e8745224706cc89182008e8b495c1af8d5f011e05540e880cd01a601948e392651c4649ac01c803b007e010467e8da11c3202dc05c87bd054e122491e8e2105a2128487c425d82e2055492b81d1019a034c03283b304ba0d6c1d4874506be357c0479261238e4994711926b007200ec01f804119fa368470c80b90f7a122491e8e2105a212848ab807aa4d7495c6af80fd02e20744032926aa4cb471c92b8d5f01fa05c40e8806524ca49ae03b87110f861cf40ac5265819a034c01c803b008233f49328e18a3eb037c0698209041e) (ReplayFast.packedGroup 6 0xd6c1af87451a8a05a40b352c385c20c0494dc3b51b09176604c82a1054a0a9c10482150e5a1f043b187290f861d6c17080651b4e00fc118825b04b20cb42ec529785c2023c0ee8065018e1cb43e087630f2238e46e086ff04b600542124e39811e0194063872d0f821e441e98e39252e107294cc0990e521f0c3888065054a08546ca803f00f24a5e2198dc49c730f4c03280c70e5a1f043c8929a99e302640478065018e0b8c15b923305420a94153820919e238fc39587c50e021ca43e1871d011e01946d38d03007e4a62678c08f00ca031c39587c50e021ca43e1871d19e200fc6d48dc119e60f4c94b4da980ca38e2678c72b0f8a1c0439487c30e3a023c0328da919e20f4c01d9297a52e028a960c2e1011e077403280c70e5a1f043c88dd71b62375495fc06523154af68cc92ad1caa287c6f0809905d60e241bf81dd011e0194063872d0f821e4472592b987a64ae495dc4331cc14ae6032841ca56f1cb43e087630e521f0c3888de101320bac6e4838906fe0664032926305c6082c3a282a504b205a4013803106b60d7c0b38d4ea55b12fc95692b585e6466a956d2ab255e4ab4959d2b11c7e375425091e11c814ac625484a31bae478472652af85a60b746d952ad897e07740478065018e1cb43e087910ec64ab48cecdd5233a0bbc933519d80ca36fc6ea809905de4672956c4bf00ca48041e98425083a175c219865505de3772900cdd723c24802955c4bf245d4aa607e915386be1c1a71cc5df07b10d7604781dd06fa398c16d8e390da2391c258809b00ca031c39487c30e3a454c6fa835d254e396c88584b5252a3432953c6d30daa130c32c86770c7a2e928a9ce391cc6391c25882db00ca031c39687c10f2209e47318e47096201948a98dc69c731b44723842d086238e483b8e5aa54b17ac951c5df173d48ce1719232a543074c6c8529f8c221a1294ec7c10f22462a94dc5df08494a6694380a308964a5e0c98016a52b0aac94a525781360194368843124ae18bc269846f083a0f2c2355295a1ea4a1a949d24b1b154a461ad83b0a497026c368924aa51f0f6c946c0e90939492e25a80f1249611b2945c3b106d614f2944c6310c6a46dc0ca8a1c9a8301947258d411c754a1e01d80a68bbb177c1ae45d98bba1764342528580ca43f2941c6e51ca913b604d84bd0da211b401484ed0ca14a06032927707b149f6250806507a649f293fc06524fb10c420f527ba1fa1d7c8b292798f86175c3b9924f0c9946fe15391bea4ef175c93ac6670c9549b63cf84d2a23f1b4493645e983320ec41ad8def0bd20b3c6e0820f223e362218ad0e5062949b604d846d005213b2923c099054a009c92352619a0a0b1c92fc2ab0efd13b6368809b09da11a2923c6d501320a8415280e5042a491a92bc0650862108a928c0130839493e32b8306a49700a407244ed89da0392923c0eb059548c604c82ef054a00d436884bd08d9488e32a920b8bae0f628f0c4b905de4782900c0651bae393404c82eb05de0a942188dc1042a0b746d49139818e00fc89c51f78ca237b43358e40a3eb343c8858e5c9c57353c71580fd23a70df40d051c79c96361450f84a7036e42a28cfd2291b9d465639980c68423184c2af821105391c163e08704a2ff42246e882db1c55457606391398e521f0c3888078a1eb11bc23450eb82da05620cdc06502e205620ccc19b04f206626c0c0651b0108463708210a1cf06b48ed8d6c88b3184c22c508985b2493a6c0cd81018d365e2bc92529b031ca43e1871100ca3506020842d00f12f962cb908897bf46243d149df836e277a387c2d906fa004c00a81a108a20a720cccde50336491c0cc435d80ca467a109d1b5084506660cc819b107e35f4109819b245220fc36f819924ae45840e880650da6364c93980c70e5a35446ba83c70f820df45ad87910c260d72109c1991b26019492b819b033220fc91486df1afa45840e882131aea184c93980c70e5a1f043c8835c86c30f2c1ed920b08390d7693980e101a60194368863d1b1211b46c283cb07b6107c2168d8084bb0d841ae8684842745840d68d7503a20df437082130eda1f143959273018d084e14d82ff174a18243648ba68423084c10886848333066c07080df04ba194441f870f04ba066c07080df0ca220fc36983c703322f7c91486df24ae45840e880650da21b546a08be51ada378491c877f16a62d6c16390f921e2113c72e910b1ca92f9692b819b245245840e8806517c9350692b819b245245840e880651c562f9631c90f897bf37ec17f80e101be19440cd922924ae2f945ad8a87247209b45ef4be581c2037c328838d8c6238520ccc6d30336038406f825d0ca220fc1e3922924ae1b441c6870f17962d745f282911bc2355c6e886e5033206541ce8ddf03de34e44e3c17124251c3e1da8dfa871b066c91480e101be0974328883f0dbe1b4c1e3925703a2019436a870f076a0e346af809d036e072c16389c68e1f45848b48b5d17ca18fc91c8e2a871b03841da8e2b071a129c25684b123ed0e3692b819b245245840e880650e0509760cd92290da61b54387825d107e0f1c36f838d04ea0b1269fc1712445287e8ca8e4b095239521c6ca1f0cae495c0cd922922c207440328d971c2234fc0f7809d0076072c1c682ab21ce357c6a091c7036e489a873c3b50efe)))) (q (q (ReplayFast.packedGroup 6 0xb6c9448677173e20fc7108de70c2619645d28197018e1cb43e087910bb649f2948c72d0f821e448e5c43100ca472a944c279173d47d6063872d0f821e4421891cb87a610725cfd199120a12ec8e58e05233212fc34886990bd638543098b9f0bbe36da8e5c193233212fc70a890505b612ec24f80e3011e06640328197018e1cb43e087910ec636dc10785df24fa09849488e20920b466425f8193120a472c914883f1ba1472e8cc84bf096e1b4c36a89050cee10c470a84bb093e038c06b818d0d321a442f58b7705420a9c71c8197174246c62ef92a71b652e868db8ba09c7333c404780651c7237bc32c870299e30b5416f8db296ef01940398dcb1b62177c8d84905a33e064c8cc84bf1c2a12ec25b849f01c6035c047819900ca1a6434885eb120a2ddc5ba8cf1246636c416f92bf239646d2678ccf103a633ba5bac6d5013a11cc24c8b7496ef375c37f8e21054246dc1d6831f17412dd65bb863d16e9241624f808f032e06548fa890519e248cc6e74cf1a33212fc70a84bb093e33d46788cf2a3eb466425f8e150976127c6eb8dc119e30b7c678490580760f4c23980a50e421f043c88904a11f0d7c57ac61315e9396625b8e409bd301c417280e493cb1a64348922f0bd636246c98d730c264a8a1e8ce4d1cba184c1e849c19aea48cc67745d99bc248cc68742118eda08421e8c6990d224a946e14193a332066436885d905b20df472c809b097611a42c781931bd20f448e4876b25964b3c31f8e4a8ed7129c95a8e4a87a3026c3689199097611b41ed8e2f0332163c1e5846908de11241438579011e063436a8dbf13ca18b49178ded07a242a404e82ab058e36140e581b713810f46107804100ca10dc03c87110e261f0c3e2875f0ed61e1c12d829d07ea16dc1e849e581361b4425d8469031a1a643488e4b0bd6129c8548e41013a13a48e381cb251227926f4c193233239642ec837d05b212c4251908f13bf026c36884bb08da0f6c0cc858f08d20df414383890da61b549178e09221613a427182c7078e277c9688b6b14720bfc5a649df831a072c6f48cf71aee10b44ef508f81361b448cc84bb08da0f6c0cc858f08d2023c0c68e3b211e47d472e842d09c6364c0e589de83271b448cc81991cb212ec2c78591013611b41ed83cb08d211bc2ec82d903ba023c03280c70e521cb43e187c10e3a1e7c3c892d31c5e01040c98dbf239237b494690a90556029a946c43709a1472604d86d108da0f6c01484690daa0b94925928d01c9064e72c809b0da2466425d846d07b606642c7846908de0f2c2ec82d9011e077403280c70e521f0c3cf872d0f821e449698e2f00821cac3e287010e3a1644107801703264724722843b09a14b4e032841d25a310cc2168e369cb3466472c92c91c7e46642ec8e5925920df422792d0a5970bcc96552d1893e4b3c9178a1ea59f0e243698ded1b0a0f1c966c3b516b54b2e32884e91c814b263688199093e163c2c881dd00ca12a42518a1f22de39348f18d891ca20ba40be8def076a4b1603d9223a31e081a72cc5d905b207740478065018e1cac3e2876d1cb2488c1088e3ea44739648cc92ad1c964ad49118e3ea5870b9491652238da246640cc92ad0b1e16442ec82d9011e077403280c70e5a1f043b1872b0f8a1db439487c30f3e0df41c486d31b7e083c14e844d1c96488c95e864b0cae425472084e9078e2d3c1c990fca57b0194905522385d2488a954c1dd011e4aa2911d2ad1c96019491152ad897e392a72cc5d905b2023c0ee8065018e1cb43e087910e561f143b691990af23964108916f083a0f542b052ab80ca4a5e003807884230df416c808f0421398637086849cb3466472c8e611caa46ce25f92b49cc3176416c808f03ba0194063872d0f821e4439587c50eda1d2c387929705e6398272cd1b31c0a176416c808f03ba0194063872d0f821e4439587c50eda1d2c143838923321c3c48289e91b760bdc20e84250866175c32586671cb14a5e2ec82d9011e077403280c70e5a1f043c8872b0f8a1db43a591990e1e24146dd51b3a33246cc9558e54a367176416c808f03ba0194063872d0f821e4439587c50eda1d2c8cc870f120a36ec1748e61a57610726ddc06513d2107421284330bae195473049e9896e12fc72e490580ca4a5a2ecc1dd2332023c36885d9013612ec234846d08de00d41ed8dbb09da48c415282a305c60a9c4f48e4b1bda38bc25380412152241496149e98962128c71d91f51a82010491280a689db026c36884bb08da0f6c0cc858f08d20e240c686d31baa374c25884a3085a37846ec910b09da138c67a81cb05d235d41e381b71b960ed44f44dbb8da212ec04d846d07b60f2c0148035071201948d982eb24620a941bf82e3018e1ca439687c30f821c443c88d411b764b146df4dbb80ca1074212842d0bbe36ea8d9c6d1033212ec2c78591013611b41ed83cb08d211bc0328dd51ba646cc216878d0f221f0c3e0879f0e5a13440638dd9059a13b484445d9a3324ab450f92bd05c207740478065018e1cb43e087910bb248a46eb8dd5258f48a41e991b2a52f10c420e51b380ca46cc20e45d9a57a0b840ee92c119e24a5c71f81dd011e36fc2af82e100ca031c2ec80db258b026439687c10ec61ca43e187730e220b840cc80651bda4b0c15382a30062082410a82591b4e) (q (ReplayFast.packedGroup 6 0x84e92884571b72084c0c881990da24a5c2c7922f0b22385470e86d10d321a4421885dd0bbe17ac3c68c730f8618c43cf84d6a52f064404784bf0976387470a8e210bbe0f4c93e911f25271e3c935c7c50f35115e22b9251893e128c253922f1c95115e10984c303321b443698457239716b42c749c381320b8c07249c1813611a22eec06508621d9222bc1dd0426023c03284bf09760dfc063872d0f821e4422b8dbf2396370222bc08f03ba0194063872b0f8a1e6c3b687290f861c7425d80e301ae06442ee8431255a38fc4e0845708a6184c00389c28bbb023c0ee8065018e1cac3e2879b0eda1ca43e18711097e12ec0c885dd1c7e270495584528bbb023c0ee8065018e1cb43e087910e561f143a581910bba0df46a5d2510341177604781dd00ca031c2ee92b68427084c6a58e1ca41f12947234d4b9a96084c9178e32a36f019406387290f861c4403c800507b1451e04c82a1064203926a5c2131a96387288fc45908a63744239923319f9352e10980650322352c71950858dca3722719ce470dca392a6a5c1dd093e038c06b808f097a38fc6df82dd018e1ca439587c30f8a1c743a5876d0f36270422980070e1e270e6ea92330542340c15380a693830b7406880d7011e11bc23884731c5e340c919805b1baa49ac05d4213811e01942518431042648bc1bf89c31c52077c4e049c3842648bc1bf84310946023c03281dd1383031c39687c10f221d923cbcdb1246633ca3b2c41d08460f2c1e992bf0dfe3952109c4310946023c03287651c5236e40ef87971c2a0dfc2ef82128f2f038c2518191011e019425e8e2107a61e5c93e86698bae19a432647978f1e1e443e287c10f361cb422980c708e60b5c67e92331ba11d9625184c3011e01940ee876506fe1304063872d0f821e4439587c50e961ca43e1879f0e22077406b84310946064404780650da2107421183cb000e004c235807703420674237837d09a24adc0fd85df1ae51d9625e81dd01c6035c21884a3011e01942ed80c705b20b749008db107a648cc150841d19e60a9c3cb8473241e4a1a2edc0650e561cb43e287c10e961e4420e819383ba0644047801307a606841be92008323176c0c8876503260bc48cd883e8ecb064436891990332176c2c7818d00e60b940c983b106d642140788d4b031237a404a87dd039606543e841919382064c3b28193032246640cc85db031a1a74348825f05ce03c41d890e506e603940b080951b0a391468181cb02fa06dc3e849c18bb6385491781930efb3854231c2f50332451a12fc6d1210a163a0c9c191032638720cbc19900ca0bd41d683b10ca219541d9835b0cae175c6f6825f1b7d06462ed8193011e01940c88197256a385441f84b11bce389c6be82d50866074c0be80c70e521cb43e187c10e221e4403b80070839065e0c885db0326023c03281971c2a12c45cf8cf10f221f0439680c703a6063c6be4197832e064436881990bb6064c8d8846309521df4219842d22de389c04d846d05ea0f6c328911f1c651df62ed8191032e46c423184a923321b440cc858f0326063436a877d01aa0bd41778e231bce38846e8910b08d233f416381cb1afa138c0db82ab13851df68d8819900ca194432a86570bae199c7118df113820eb421083b30ef946c616686510cce370c1688df088c7065c0c881990bb6064c03284630866389c17a83ad0ca219541d986570bae199c4e08df1084a1df63cb83070f061df24e0c3cb07a64afc72644638bb6023c03284630e67031c394872d0f861f043888791252e1072231c19303a6473417a8d7c832f064436891990332176c2c785910326023c03284a30862118c91489c11c2a20fc6e88de705b6196426b87a30f4e1f043c187910e66108c0638197254d270617989c088c710c425181910da246640cc85db0b1e16440c9808f00ca4a2470a8cf12362065c063929108c546c634886990bd646c48db52898862128c03289c1059a0bd41778dd11b72083c944841d07960f4c95f8e20a5131e343ca87c30f6e1e7c3b384d704b6195c2eb864a832309e40c8508b831a074c51f8d7d13cb0dac1d849e3a4521a4434d8dd107620dac29c49c18946194432a8657120b175c84541918bb6064c047819900ca48bc70a84b1120a4a245cf87910f821cb406381d3032236246be82e7252506462ed922f1c2a12c40478199120a4a240328b9f0f221f0439680c70322065c0e9878d0f861c740c6844913ca270404e803b014a11340e589e2973f12c40328b9f07960f4c95f86ff22de108a95fc6d1254b026c2365289859a0b6c16f837f1b62370c04c80f121ca03925cfc4b100ca107421284330bbe3712482c5db245e385425886d1233206642c78591011e0194218890508c62e7c2ef928905b6031c0e98d72973f01942ed91990da206642c78591245e3854218890508c612c434886990bd6023c5cf91b6a5131b4437f85df013611b46d88035242d46de25891b72117108c84584d688c712c436887290e5a1f0c3e0879f0f22134420e842308de0f2c23186fe920b10c42ed922f1c2a12c434886990bd61b448cc81990b1e1644047806507a610743c687910f861f043cf872d09ae24145cfc197018e0b7c6db49058cae18d45d045db9c02466425b8e090326466425f8e15097612dc24f8579011e019436986d5120a) (ReplayFast.packedGroup 6 0x134c2ed846f1c42379c23984710e0633f48df8e18871b12f40aec0ff011e01946e58dd105a604062ed80c681ff066417c810105ca03fc24f815d071a47dc92288ff8f7a391a1c6c15d093e0b94254838d24961d9450f438da39239320aec49f094612848e48e3e81ff0404172819911fe03fc08082e5245201c417c8191011e06340cc80650da20e3453883ad07620ecc1ad836b02ba47dc70a890305b6031c39687c10e8234fc078924b01ca025448481cb0c26204c6c481b71a09240e0cc8dd91aea34e4078817101fa03949098095036e33d20aec08f00ca375448182db018e1cb43e0874102b934fe0328d8b1a7e3522538c38d01fe0404172807105f206440cc89e323ee43947118e1501e2492c53880e493c739644818e1d0dca391a481ce4b0e0f12e4720438d81fe0404172808f03320e341c483b106b636044818e151b4e03f44f182db0e0d36061c6810103320b941d8836b01fe48a40c8808f00ca33e470a8d971c2212dc25d8dd91c9a0b6c6c04da7871a04040cc82e507620dac07f92290322023c0328d491a72492c16d8d471b03031c722926b0e5533e6348869b23fd0e3607f810105ca48a40c8808f033201946d3922d22fe031c395872d0f8a1f043cd8791223e0e3467c835d239236048b783d31c8a36ea1c6c08f00ca040491482e501fe369c916917f018e01c40c881990da20e341be888d0dca03940788e5c9b4f03fc0809229011e019484591c722fe031c6d38e23096e38a26d3c72b0f8a1e6c07f91c7020248a40c8808f1b4e0d7425b84bb13d2391472651c7897e12e472d511f9ba2388c70a924b1c8a3882845c579233103fe08082e5033203fc47fc1dd211503fe07f810103320b941d8836b075503fe07f810111fe4ad48728e1c94e329c471050e5a45206440cc86d11c9647246ea837d171a398e3098e3e91ff03fc08092290322023c0cc8065086223fc8bf80c70e561f143cd8cf91ba2385472291c91c4133e639687c10f221cac3e2874b02020644047819900ca472420e8d810026474a1aec191011e398c6ef835d1c8a394a47fd2c3020103fe07f8e0082bb351469f8d8481ff03fc080819905ca0ec41b5835b0712422c0478065086233e470a8d971c2212ec47f82db018e1cb43e087910e820572722c3d308b1057620e801307a605746a34cf98d3603fc080819905ca0ec41b5869123fd03fe67c8e1d020248a407f8cf903221b4472586e51baa0df45c686131c8e12ec71f4cf999f238ee0ee8dfa99f3040491480ff22fe06440478065018e33e439587c50f3638ec7148e15097638841e9911e9c77040491480ff22fe023c03280c70e561f143a587290f861c4467c84310322369c1be8e338342000c03c4da7a452377c25d8d818e5a1f043c89229258e375a67cc0ff1bf6023c03280c70e561f143a587290f861c442618579098210c406b81910da20e341be8d8116c2067c0d086e51c7606cc07a800301f20f6c03b8d2f08d605a402f840102950e3637292b681ff04049148191011e019436884bf097a319c1c68e1d1baa391c71f837d05b22e3406386150dc61cac3e2874b01fe0682633c1dd03be38a21c6c08f00ca0e3406388ff05b237ea47fd19f02010e3625e825f8862176c6fd42138e5a1f043c8872b0f8a1d2c93e927f03263882080c1990202084c24f825f245e0b9c70a84b11c82492c50f425f893e130c251825f241d084e08082e7033243940c886d104260e3447f8dc301e2492c3b280e51b82385404c89090c2636c247fc8ff1c01240e3b28e0891ff0e34109810105ce066487281910da21a64348922f1c2a17ac2ef8e09120603c4072438d842604041738199075a064436886d30986097c2d588ff1ae6371c2cb8c6711fa0c54328838d18d123fe47f82e703320eb467c8e15064a1942109c2131c0133e66bd84c303320b9c1d8835b0da616ac708808f00ca0b7c0c886d10b2e319c31e82948427084c0e98d7a8427084c70a8db70332040417383b106b6023c03282df0bbe0a52109c4b90426382214ac295018d084e25f88ff0426380247fc1df2541084e6db84bf0426384222bc2d721f9084e08084bd05ce023c10982d70cd238141e9927d0322023c3c787c50f36114c2398dcf246633e2109c43103320b9c1d8835b00ca031c394872d0f861f043cf87910ec6084c93f801504c1084e31682e70bae193492186572491040610981011c4603c40c8819908ae1d9447f8e1c94e31b4404c926f121123fe70a8db90da21a6434885df0bd623fc4818c731716039431882e318ea3744187829114e11d96174920488af084c0808e231b72064436886990d2212e470e85eb1c2a177c63986310ce631d2080c2130202127c22b922f0eca1ef6368849f0332163c0c8818d143e390404d8469221641dc27181cb1c5e471c722843913e91d96368849f0332163c0c8818d0962287c72e809b08d2492c83b84e305c64b4491c8b6088af115c9228e63096238ca22bc49f245d04068cc8213020207740478065033248bc1bf80c70e5a1f043c88457173e1ca43e187510e221b442c785911b0a39140be82030e8a06cc0db8da70f7a340a22bc0651c964aec3b2410183221b4434c869101ae038c25b84bf097627a472c8dc31c9a17ac2ef8c731716184c1c7863125822f2463a831f054103fe08080ff0d09))) (q (ReplayFast.packedGroup 6 0x1f143cd87290f861c443688d4120ee39541e9843f098d0c263688de11372177c1ce8b8a82bb064407f80c50326084c71d808f00ca0dfc063872b0f8a1e6c08080d701c612dc18482a502ba0a82184cde107ae0d72109c6910d3217ac36886d30daa370c33b8e5d0bbe0e3463a4193818a38ec07f808f03261c1c10992590612176c6dc820f2501176e0478065018e1cac3e2876d0e960314383810103221b441be888d0342067c00881b3052e0a9c15582a90bb60194063872d0f821d8c39487c30ee643f495e839323f90c260628e3b011e019407f821324b2031c39687c10ec61ca43e1877303261c1c08081911b86388c10790fd257a0d6c3258aed249d084e71d81931c3a031471d81930e0e0404047806505a6031c39687c10ec646720c9c193042603fc92c81010322023c03286d1018e1cac3e2874b0eda0c246dc837d111a06840cf801103660a5c15382ab0552176e679883b1b290c2639687c10ec612e40329277232d084e07f80c503221b4434e86910da6388c1be836f07862bb45a941938202031407f8191011e01943688213097247848d88dd103ba031c184872b084e10b43e28dd30e961e6c33390770326194490080cf098f114c23784f8842704040628dc31bb2388c16e809905de0a9415081dd02bb0824153815c820303fc080818f0202031407f91e51be1040607f8ded01fe379c0ee808f00ca084c6fb82e1018e1cb43e08791018a131c9148100898f37dc6f88733096e2e7a109c0ff1bda03fc6f381dd018a37c48f081019b96084c2198df2818b03fc080849f018a128c2538e4b0ed6065c26384a709461284725920f093e06443688e1d1c7e026c236923109da0f6c1be8e2f086e176a263c4a3094e392c24f865105de375432581910da238741be8b8f098e17f45b045dd871e0c1a0aec08f00ca031c39687c10ec6064487c825906b62bb2080ce01098603fc0c886d10d321a4436986d5020219dc0ae883f1c2a17ac4f289031b66177c1c6c63118e5057626180ff0da61b54080867702ba10c40c8819900ca1b442ee9229071a1bfc6338e150b1e19644f2859112091bfe08085dd245245fc0c880ff09861b4c36a8677071a0574218808f00ca1b4406387290e561f0c3e2879f0f361bfc70a8dd10cb2391448584d321ea388237fc1010bba48a48bf808f00ca031c39587c50e961ca43e1879f0e22064407f84c30da61b5433b838d02ba10c40cc8a7106fa1bfa538c6d11bc2196426b86e50b22163c6ef45dd898603fc36986d5020219dc0ae8191011e019434c869106fe17ac2ee80c703ba38544f28de68bbb1cb43e087910bb9279632c89028e67379c6fb86e51be904060ae843103221b4408082f50ca219542fb85f520ce300a080c15d256a0664368810103ba319c2c785912511040621880ff011e019408092590e65084e047806501fe4964063872d0f821e4439587c50e960a1c0c8922b1a95040607f810104264abc1688db8842704040ae8431011e0194063830924620bbc93382128613023c03280c70e5a1f043b1872b0f8a1d2c39487c30ee61c440c88db11ba246dc03c85d70006001432581a104b2195c1c58306820303fc6f38dcb246204020aec4c301fe064436886d30daa0c24914815d107e19dc1c689e503ba319c70a8dd109761964710861318f127960c880ff061248a40ae883f09861b4c36a8677071a45fc218808f00ca1b44063872d0f821e4470a865918f218f421146ff8322023c0328e32871b1b449158df7171a097e3188b8e82bb0c240718199097e057463389e522cd057625f830901c60664348869b251612f407f808f00ca057492c825f018d057625e8309245210c40ae43098862130c07f81910d321a4436986d5061219dc2f58715071a077470a89030cb21bfc6f349038da231e431e8c748dff01946d98a710bbe45921c6c0ff0612063c07f83090e2a0e340478065018e1a4434c85eb09861b4c36a867708622ddc4818dc71b72372425d837d25221bfc5d04b7781fe1c5448190851b71240e04791b70bbe385238accf11c290e3636a80ff01c6035c0c684c308620c2438a82a1054a085416582a7006a023c03280c70e521cb43e187c10e221e7c3c8838d120638e495c8e54920710c4368846b08de122426986591a811c5634886990bd61b4c36a867716ee37821c6cdb3227a37dc1058da88613038c21880ff0332019425f83090182077c6338dc71bea0eb41d883b306b60e3493d8dde871b038c06b82a505420824153914a861303fc1848287071a475c16b8db2871b0c240cc80e3071a0ec41ad84bd011e0194063872d0f821d8c38a92851b811c56047806523e90c260718199071a0eb41d984bd01ae10c407f808f00ca240c15282a1042a0a9c69f8da105a237046ca803f00f21c4438a87c30f821e343bb927d0612175c8fd4da181c603fc0328def227a0f4c01f8d8b80f2360638887c30f1a107269fc0e301ae10c40cc83ad0766240c15082a700ca031c39687c10ec643e4538c19901c60ec41ad80d7230636ca481c0651b9636c416880c7236e49e439445db8c162d821c6c4bd01c6035c21880ff011e01942ed838d054a08540808db91bce36841689138820310c407f808f00ca4abc08045db897a034407180d7086203fc047806524b2031c39482130f86175c3cf864d0cae) (q (ReplayFast.packedGroup 6 0x34a4048874386be05b48b6425f893e03140d6806504be0244063872d0f821d0439986131b82351c3a18d2a8e6701946a78d2f0e86372212fc49f01c6035c032807304be36c469c809306be031c8b891a689db03146b1435d820213b413c80e301ae1b440cc81b100620a9408280f521f603140d6925509760d740f08d4f1a8e17763098d3886bb422424f80c5035a019439985dd0122031c39687c10e820d7403285df1a9e34bc3a1c35f23451cce24f80e301ae019407f8e551b82097c6a38d2b041e02441af816d22d517766f085df1b6113b624f80c5035a01946b682e109da48a48b091db0976064406387290e5a1f0c3e0879f0f22495a276c0c51ada0b84218849f035a35542ef84ed23b6131e25d84c689db03140329233234233aa263c0c51465040606281990da20ba41c681011abe388c04b912d0362009408284ed018a480c6af86d1012e06640d881051a4605b48f98065093e12f47108e1d07a6131a080d22f071a0314348869b097e177408085db8bb6359a2eec0c5097e064424f80d705d20194184809105b2031c39487c30e221772080c0c5097e12f4348869b020235942edd0fb0a7904062ed9229018a12fc0c8849f01ba035c174819900ca1b4408090fb036200c407a81050e66175c93e80ff0f260b643df8d391a361d0c87547338d3a1a441b8826e8203176c91480c5097e064424f80d101ae0ba46ab82d9020203fc237847108e6175c6b08ceb0c9a016c18d80ba8bb7031425f8191097a127c06b82e903321b443998dc104be359416e80910bb51cce06284bf0322127c06b82e903321b4439981b100620a943b282d905ba36c23b2c3d3012610c403291368e67031425f8191093e0ba46aa82dd0cd203fa383c097225a06c4012810509db13b407246ffa1d634b22eec0c5033201943688d6321f606c46a281051a5200f40b680748bb743ec0d88d4701ea454a276c0e9039d131e2188d8100ed0f5e89d8710871b12e43b24193818a06643688d5f1ba2025c0c94309818a06643688d630326375212fc0c503321b446b28dd7032746140d8419183c207946a690fb1ad50406049843100ca03fc06385d70e5219343e1865724d903fe0328093236a49f2062c0ff018a063c08080c5093e0bd48e640c5820203fc0c886d10da6064c12f819f018a0df45c6863f078e364c179c3b516a50316080825f248a031470a8e2909621ef212fc2f31c3a0bcc12f819301fe064436886d306fa0f1c94d8b5285e70bcc12f81930202127c0c8818d03321b4425484af061238a4710858f1afa026c885907708d2138c0e58cfd25a206dc4fa4309820212bc25480c501fe06441be830913be4b22184c2870da21b54729910b058e34341558a3a85e7064c0628e231c82040406284a9095e39344ef8e5a84bf03fc6f3819304be37b214acaed15fd097e08080c501fe12a42578def13be37d20c9c101018a064c9228e15096223fa109c3b515fd067e8ac8df6832704040ae8dd11baa12bc95884ed1bbd057691892b2820303fc080818f020203fc23141018202031407f8191011e019471d815d24521b7c063872b0f8a1d2c3b6819304260bcc70e89e30dbe38ec04786d106fa2e3444681a1033e097c00880f903660a5c15382ab055242a4731829485e7084c0c980c51c76023c032810101fe057491486df018e1cac3e2879b0e521f0c38e81910da20bcc7118e151c8a388404d910b096a4a5467e42f38426064c0628e3b011e019408080ff02ba48a436f80c70e5a1f043c8872b0f8a1db43a581910da20df45c6888d0342067c009801101f206cc14b82a705560aa412f82950c7a109214acd2f1a1e36bc02e830884bf1b445c686d30daa19dc12f8e5c8427467c0ae4193818a38ec0478065020203fc0ae92290dbe031c39587c50eda1d2c1798213052a064c711429585e603140c8808f0da20df444681a1033e004407c81b3052e0a9c15582a923c634b46838dab256a017406880b684270bcc9148dd9032712e48cd415d9c760404047806503260dfc06387290e561cb43e187c50f821c443b9874b0eda1d8c0ae82131c3a064406289e306fe38ec04786d106fa2e340d08011052e0aac854829506bb45e46e442959c76023c0c8837d0342000c07a86d11116066403290fd232e01d41ad835d02d2059c715421382ba38740ae8dbf02ba38ec047806503260dfc06387290f861dcc0808191052a084c725835d8da218f431a85dd17190a560ae8dd48427026406387290f861dcc14a83d906b6082457682a3054e0c020aec0c51c76023c032819306fe031c39687c10ec61cac3e2876d0e961ca43e18711020203fc0c8821302ba0d741be8db9230e38521aec6910d3217ac0c8808f0da22e3444681a1033e2e2c00880f9036618f414b8d2f1a820a9c155805f1a1e0c2607580b682bb1a440c986990bd60dfc71d81010322023c03286d102ba36e46e88e150132177c63983d9041218c415182a70e0505760c98e3b011e01941bf80c70e5a1f043c8815d1b9236c45cf80e3253105760c880ff018a064c10986910d3217ac71d808f00ca0dfc063872d0f821d8c39487c30ee604040cc815d0612026492380cf06ba195c3818307054e2bb4151835b041209621aec6910d3217ac0c886d106ba177c1c6890286bb064407f80c50426023c03280c70e56) (ReplayFast.packedGroup 6 0x5c382872086d701ec66b807b197a336c65c8ca905ba01142398361a37a029a1aec9d10726277218ac07b197a32bc8478ce486130dec2af86e1253d065e37183790ab5064e6e78193032e439a0ccc31101c9065e141807b0d321a4465e8ccb19ae33941be86130bd64a8c6694193a45e064625f919882030a0c66540c58aba384203dc199020203140c882f1075a0ec41d9835b06d601ec0cb8a3f032612ec383419780f60644184810083230644080818f0202064423141938da2025c0cc81b101ea44b40d990fb018a064c4e381e31b21064e69981d91a9903160808193018a065c184c309107d065e0808193018a066417883b106d60d6c1d683b32452026c3688197225a06c42638707036603d425e835d05b63852062c193013606643688191018a06c4019846d01c6127c25e871506c103160c98191020203146aa8d5905a21b7c0c741938202064c0cc82f107620dac1d692290da617a41e486d1062a025c0cc81b101ea44b40d9810121d20ec41ad83ad076603140d680730da61c1c688921506ba073c16d8293051a38544bb894d071a12fc05a831f0b5625d44be91d512f10c560808199075a03140d685db1aae0b3c149828d1ab233e43288315063e20a22f4c1010326066417883ad0da6065c1e484c78da2025c0cc81b101ea44b40d9810121d20bc41d8836b06b60eb41d9922900e201943838d1106ba034424f80912266031c68a803d2251064e08081990d3a1a440c982cd0762065c87d8372832f03146ae4193820206643688193012e06c40189181032204040c784c7093e1b440c98097033206c407a912d0366040487d819105ea19541d683b107660d6c1ae8197095217a46a344c78202064c8f783618da2025c0cc81b101ea00c489681b321f6040403283ad07620a941d9835b1a220d7404880c70e521cb43e187c10ea21d0410081571a65064e0c88101018a35646b28d55032612b43be4193818a3594049810103320194063914f0e5a176c6ab87c105ea1d8c5b383b08323040406281990d3a1a4417383b121be0dca080c0c50332019436881010322357c6f39203012e43ec0d88031006603d408283611c4211b42358e1d01c6127c25e84b5097611bc0c982a522fe3854714809103c61bfc0634361818a06449018d5f0da2025c0cc81b1020a348c0b6810123e606b404983611b7248a46e8825f0c263854263925b03c646cc71444c7895238721b0c0c50322480c1b081d51af90d860c880c52406357c3688097033206c40828d2302da1eec38887c30e7a03d4032815883230404062807b032248a412f830906c2075c1d590fb1aa10d86368809b018a0664348869b06c21d7c6b143618da2026c0cc86910d36131c3a183608dff0194394872d0f861f043cf87410e661bfc6a44733886219642694361818a01941b044c7818a019487d8361a2c235b425880c70e5a1f043c884c706c24afa184c4bd2569064603d80c500ca0c24061819109764afc1d583cb07b643ec6b08d6325a201046c5430982024abc368807b013603140cc87331ac636fc87d81b1020a0c22399c10100f61b4404d81990d221a6c399875fa1f61d0e0d8803308da12ec29e4733a55e1b7c06280651ada355454184b1098e4afc1ed8d61085a46dc8b2800d04b51b7e062819900ca12f491892bf00660f6c86c8d611ac635548b08d57008210b403c87110f861ca43af80c7232e128c2eb92751acd17761da820089db17746a744699bde372c3098df680f701ec23484ec861335141848d288ab7156c342407b80f611a687d83aa86130d7c0b6911a80f703146b283d3095203146b480c500ca10cc20e878d0f861c4403d817d1aa1097e92c86df1b95040606281ad03320194368810104be357c9018e15012e06c48f98033020a348c0b6830901220b6c3098e2108da387424f84b50976388c714843103c643ca184c25f03260b8c6e8425f8202066436886d504be1ccc91482e50e0e0c242ed84c3013611a4236928f1bd11cce12f80c503321b443b28733013611b46b1803303611cce3b2810106fe097c06281ad03321b44276809721f606c438380f5020a0b8c3998e6321f6375c69c81e10e851cce0328d4f1bc237240f0835f22121cca3a1c6d1012e06640d8810501ea43ec06281ad00ca024c25686131b62346c3a18d388ed71cbc063476582020dfc12f80c5033201943688765013611b401a8033079643646b68d55150612c421287950f6e1d9c90b80c500ca465c6ab476582020dfc348869b0eca43ec29c4765943e03140328d6d1aaa35942ed85df07a60adc2128d530f2a082c3db876704b51c1e36887068bb70314873425f84f2097a1aecd39138e35d2184c0c5035a06646b38d6d2496476a12fc0c50612176c0c880e301ae04040cc86d106fe0d746b190fb036200c407a8105054a097c9258e408bb7038c06b80c5035a066436884b713d212ec6b38e4d0362184c01882a51bb10d76348830901c603140cc869b06ba492c2ed435d818a0644080837f01c6035c0cc86d106ba43ec0d8803101ea0414152825e86bb127c07180d7018a06b46b68d551aca476c04982a5041236a2184c279018a0d74184819102020dfc3b2430981c6035c06281ad255a12ec73183088ecb127c07180d70332019436884ed21f606c401880f5020a0a946ea8dbf1a8a))))) (q (q (q (ReplayFast.packedGroup 6 0x1a404c80e305420a9c87c45db83ba023c03484ad018e1cb43e0879100f6462c669436b80d20ed404c81dd011e01ec36886d319ca0dac2c785ad07a21d5c3df872f018e12a472543d18b22039c027806d040a081c0d981690172138c044436b80d2026407189e905420a9c878429da55e077404786d103960a5c071858f0b220a746b98d9324e601a4063872d0f821e448c58d84853b077404783b506d633cc0db880305390dae0ee808f00d20a740db8d0f095a031c396929d1a050a7636886de833f4abc6d9819f053a37da184d1a904b701a412d429d80d2077404780c70e5a1f043c89192852f026436a913f0541064e3698191078e057495781dd011e1a6434886d505ee064c8cc82b700da0c2404a80e701ca12dc33b91a50bd6176c1be83d106d61cac3e2874b0eda0a5c008820f034208446e44297852e0a741548613050236ba2edcde11aea37641da837f8cb245ca184c19102ba1b4c1e381930daa0b1c0e583090e0e46643698191078e4abc368837f096e163c2c886e286ff06440ae86d3078e064c0e5830906fa1b5416385e9041e01a41be92af03ba023c1bf87c50e560dac1e8c3d11c810dfe1be808f0eda084414b82ab1a1d0c263688de11aea33d41da81b713d6277418489ee856f01ec6728cbf196a184c1be92cc83274abc36884691b66372c9158df711262e345ad839304221f143b091c51bd905760c982ef01320a84153828703224abc0ee808f056e37046f78d8900d20ed40ae90f8856f06440c982ef239e1b5404c82ef05420a9410a82cb0412009c1538287255e0774047807b02ba0adc25f80e501ce1c5466142b78da60f1c95781dd011e1b44387871501ce039425c85ab234a0dfc6e18d73056e371a1bfc08f03ba4abc1bf872d0f821d8c39487c30ee6096c2eb864d0cae176c9268d908e2b01ec65e8cb500d20ed487c470f80f61b443698cc31aee37d4073855d01ca12e42d58df10b2e2f1c1c78b868327064c07080df23991c1e6b9925f19e5064e0c881931bae0df46e0806900f6335c0368def0c5a4abc0ee86d10da60f1c6c483b50ab6039c02786ff0af212fc2c785910b5a11140448169040e1d543e08763232e1c1635b86e68dff1b445a986d31ca615ec2d48b548ab7375c6f786d524c1064e0c984b903224abc0ee808f00f61b4436983c70ab632f46d88db31ae601b4077837d076a22145ad8b53089a113c2ae8b4f018e371c394858f0f8616442718751040a081c0da81b702d2346467980570111156e3698191078e064c25c92af03ba023c3688069018a163c2c886e301d61bfc1be820f0e0e1c3c2ad87150e0a12a46c24705841e0df403481dd011e031c954872b0e5a34cc3e287c10e961db43c887051b091c5603484b9076a2d6c226844f169e13a4905864a8e1f01ec3688cb519be0ed45ad8b53089a2d3c24784e3199e2d342158cd28e0f06440c98069018a4abc36983c709721b442c785910dc61bfc0758707095237b2383c07b1986083c1be806903ba023c06392a90e561cb469d87c50f821d2c3b687911bda1c163878297083a0a9c21391ab23711bfe36884b90b1e164436983c7255e372c6ba8ddd076a156c37f8b5b089a2d3c24784e31baa374c2158b4c8dff07740478195040a1d5c3df872f2566031a371c06903ba023c36a82c703961b8c1be820f1bca17a437f8cef0556290414b844f22a91bfe37f837d0bd2072c36a83b50efe2d6c4ee82ab138a11342278ce700a62d3c954849b19d205fc83c46ff80f632d492f8ca88dc7077404786d11b9633d46ba81b7076a1b7e10289ef13d61d5c2279206818b0644062855a8bd31b445a98a3b076a0aac67742f380f61b4465f8cc3196a41fc1be82f28bb715742adc69d0d221b4c1b783c30529064e36886d3032646621bfc36b247e396a1b5c4a1018d0ade1da855d0b2e2f1a0c9c4bf239506460c880d301be033407081d10326357c6b28d55012601a416e927121ce35b415b9233054212b46a98ceb054e01141b0807b196211bc23a84731ac2359c220831b09f1064e2ad8e050bb60dfc34e869106d60ddc0c982b72466072c141808f00f61b4465e8caf19ca32d465c8ca900d20d7c2568045036e276c8e0844d13ad064e34e869106d60ddc0c985dba4e206422ecc6d30b5601ec368907f19c2336c65a8597170d156e03d810086f31b445798b2d032a27620c9c28303250dae34881910d3a1b4c0f7836f078a031414a431586fa2bd20c9c07b197e0df418a41919aba01ec08081dd011e06441bf819301320b8c15280270d3a1a4450f836b06ee156c26383791b824aa46a343798daa48cc24c809905c60a8415382a50d221a642f591a504120a1c1bc85d91b6e0d7c6a48ce9073a2dd22ecd233050e17642f487970bb6370a2ecc6d10bb22cb22f4c5df1c82340c2edc4730c7a2c722eccb43089a2c6a1bcc08f1a9e39742ec92631c9603f41bc455b811e07741b5925286f70dec730436b8d22064434c85eb143e46940c9809905c60a94018802705420a9c91982b7050e1a7436a9199098e12641b580ed01ca0dbc0b3817f0b0e07346738e150ab61e5c6e28dc31ae616644fe84731c09156e7008d7b1c1238342ef85991425131e07884b701c911b603d8ce508c71b9467041918326064404c82e3054a009c8a3865086f30f4c0228473014e) (ReplayFast.packedGroup 6 0x4aa2385c08d244d055e0ea8156833707540cd470983aa49a2383c4a324fd1c0604692868dff0b5c386407980ca01e203ac06500e901de032807684b301a412c40a7811a029a14cc09105310676047819c8343023c0d0442180d6108220fc06b083d028e04680a288ab024c22a441d80d61072212c06b0849108e035842282b3019c0ac415b80ce056a229c09308a5029604680a48153023405446fd899a11e214dc09105351b8e3e087ac8dbf1f0439c46cf8f86327a334c7c30f3118e63c187b88c2b1e0c3d846118f061e9a2f4c7830f15176e3df87ae8bb31efc3ab45738f8a15ca2eac7c50f0d15de3e2875c802f1c2c00b45758e12005a2b9c701002d0986032826088af01a422b457181fa019c8a6456f8d761b3a2afc0990df9119604d8464817f025405f40bb812a02ea1abc6ad06ad119e04d846688d7026c235426f80e209ba152c09905490a7e04c829e8543026415042a381320a8a294c6ab0a51156e36885708a5b1b442b9452b8da215d2293c6d10add059e0378166811301b404440b9812a02e205bc095016d02f604a80bc89db1aa42ea446d8d5614b2234c6ab0a4d118e355852a86ab1ab41aa43598d5a0d620d5c097035506a604b81a8835f025c0d7444f8da215da1e8c07120b50e8603d8ce4871b01ec670437f80f6337a1bdc07b19ad0de603d8cd286ef01ec661436b80f632d218ac07b19590bce03d8ca885d701ec65842e580f6332a15bc2f523b10a768528298852f189436e429582fa080a130cd8f00e9097e2cc843b2589084e24784f883c318a416241b185a60ed418041ad8c5212520cfc58f0a1e15d2080c7830f39031e3e18748818b38146fd80c50202064c049818d0d3a1a4487d8371035a1b4c1e18295089e031c914827304be067c12f8de51af6078403383b51b3a43e20cfc09321f6458c10940c7818a04040c98281018d065e04682af008a028a063c6d3078e43ec0cf869d0d220ddc0cb8093031a06b49578295089e1144226821303c206c406f80cd018e35cc1af910322f9031e0f092af21f6067c14b91f104c20ed406390f90e520a9c3e1828b23721d440d9829c852f0a5c15b83b5138a43e215bccf71b32372c156804506c106c687d819f255e084c04b86d1036203d408282b71ae635c468a835f0416012412c801724121d9a15bc6d1012e06c4082912d0366078495790fb033e09841da80c721f21ca415387c305161d4414ec20102d6345c1548d1a84c3067c6d98d1d1b3248f4105911d02ad084e87d8d331a7634d40eb83b521f20a9c154828b1a71065e049818d035a43ec04b807b0d3a1a443698ccb198632bc169806703c20f1c65a8197076a0a2c17582a706ee43e42278212832f024c87d807b198632bc65a806703c20ed40cb8cad01ee05ac13081eb19c212ac892426180f643ec6578067224644b20cbc07b197e330c36886d523e2041465482c721b20aac5258a4903d628dc30a819719c1055e07b816b02ad040603d810104ee331a12ec09703d6131a108c283032701ec663410180f6040406282830325067e03380691a6d064e0c681ad21f6025c03d8cbd19ae32d465782dd03ae0d7c0c98ce50c2632fc17182a5006243640f584628327024c034807b05d20e3466d84a1018e1cb43e0876303260984104820f054a32fa0c9c2e90cd103160628d5c832300d420c40c59bf61b4c0c883c7018a48a40c98def1b12375c1da837d16b61bfc8d98e550c6218f45ae85f916b1064e06281910da60f1c13d922900f6330c17991b3056d0646062807b033e031403d819303220314914916104ee0774914917f00f61b446728cbf095a184c1be8b8d112643bc1084191818a0b940c884bf24590646062807b0322067e13b8cca832709dc66b4191818a064413b846c83230314914838d04ee01ec65f837d0bb103160628d5c82bb015483c40c59bf605740c892af03ba023c34e86910da60f1c06280d301be064c6e08def1caa362403483b52506394c0f783771a8e2a1c1af8ae506fa18fc3188dd7214e45a20c9c0c501be034c3698191078e05748cc857903de064c15082971af60a9c34e869106ee0a542af92af03ba023c14e83b5150e113c18a8611221a34dc12e819e862b44346e4429d8d3a1a441bb82950abe36cc6fb923d033e47b4837838f15d202d4318863d15ee17e41bc419f852a157c1bd8a8683271a7434883770da60f1c9578193033e35cc6ba8d931a660d7c18a419f852a077404783b5150e113c2768067018e1cbc3df8781033e184c9548db0833f07746e48de106be0e820c9c469245648ea062c6d303220f1c0ae92af03ba023c03d86d1018a335c6e08def1caa362403483b5032602649418e53033e0a742c785ad07a21d5c3df872f0ef2031c31c924c853b127c2f4419f9b12023c3688d0503960a5c0db80e313de163c31f85912261064e6f78d89076a01ec66b806d1caa1b4c1e386d505ee375c2ad837d012a039c5ad86ff01ca18c425b867716b903163698191078e05740c9819f018a0a741b58d7a86f718441bd8ae486d7026495781dd011e01ec36886d3076a0dac6e48cbd1c620dfc2c785ad07a21d5c3df872f234a031a1bfcdc90d321a4436986d5096e19dc6e185eb06fd0dae1da809903ba023c36886d300d20dac25680c70e521f0c3a885db0bd2163c1e885ac8bd3)) (q (ReplayFast.packedGroup 6 0xb9c1d74d17a3be04a2087c10f21ad345603391249a17018401b4cfd841a0ab490e4ceb8b7e1b043524ccb859e0834154829898e719641834b7583d20bb41d34b6781d202ea58dc2910c623fe249ac2e7076124c625f9086925f16c42e54913862e0f22480c13706a923be120835291c304fc1aa48d38de61b720a9c105035105360a9801d029920e631886e8856b0ad441c8901011e024c046879511de31cc868846919fa238241cc6d10126024449788390c3624c241cd067126a1a9c3778b1b0db90af607584fa856b419c49a82bd0de2244c15a88ef11a614fc3778931099e332c2cd85790f9b1aec29942b5856a274220dc5ad0b520f2426383c4857b419c42b8934856b106c15a88ef08122d9a15ac41b056a20e431483e7057a044c4698b750f9a244a5bad067126a1a9c3788cbd1202248636886dc856b234c15e811307ce106c15a88ef0f9a244c83389350a42140c686890091771bbc36e48578d760c9a3e6c53f0a450ad602f87cd011610241fd8921090e215c0998037067a023404882b5044e0d4a243c08d012211ee11682b4883723841f38093011a11fa15eccd716ea244c23d82bd090e33ac31484118822008420d4487857a234c66b88ef16ea244c29f9067126a1a9c04684871a32342c36e86ef1262133c786848309e9121e15e88d319ae23bc5ba89130a7e419c49a86a70126394469186dd11c21bbc26484f520a90af64698cd711de419c49a82bd07de345215ec8d319ae23bc5ba891308f614fc83389350d4e024c04680911c6e413c7818ffb057a1b743778931099e414424284f488f7234c66b88ef16ea244c29f9067126a1a9c049808d1072345c49083ef090e38dc8278f0308f61b7437986ef117624c417f84cf0cc111ee049808d09162384264847a890f345c4698cd711de2dd4489853f012602346948d1d00c2106c24384931e1134a668b892111a6335c4778b75122620e429f8d29045a0d6442b4d298126023476d8fc500b6122420d4d1d91a6335c4778b75122614fc83389350d4e02340308d1d1a4612242418d0b1e1a1b7426786ef1261348e83389350d4e024c0468e511e121b7424786ef20aa133c4984d1d91a6335c4778b75122614fc049808d11c2104c26483db1e12415468dc0eb0175346602d848907b6104a68bd0670c0624d268ac60312413446196834896eb419c49a86f119ae23bc3538093011e1e5448086d116ea1b72687c6a109d9343635d850f1a0f16042994b7591a6335c4778093011a2dd447083eb08fd340e284852899fb0f9c23f4cf98d02172267bc50908c533ce1c78384973f02340488b9e99e302d40e74cef8d8614f21b8c6c306e133ae312861f11c22d844984ce98a821b1a673c24906b1339637c85a499c31bd436e4cdf810e062a66dc32d07260d9266bc5070a51334e20484ec999f1b0c0b083708c3718c430d4ccb997a143c4804cc787ce11a2661c6c302c214da65fc57b0ac931ce04780930a0214246394cbd811e024c3ca4cb98dee0c941e44cb585da0eb214bc6a9052d32c637b86dc995f19e42e44cad8b7a16ec01b4ca98a12149a64fc50f0ab531d634386dc98e7159c4804c67828a0d5a5d0c1390a512e7e17f82b2971b04940e04b8b8d561b725c3c32f070d2dde10a829e96eb18945b3c92f16b624825b0c093011a2d0a5adc09301222bfa5a7c31707852d0e266847c963b023c04681fd037d2c6e04980910c3e24844978aff8b66187257bc1450a511e5628185668e6f0bb439b400d80d21e548d69107221e003412d4af5812612b43674aed80b602e2574c9c122224a92572c9df1f0d2a1e38f878e9507107c538c3d700f1292e0dd80a294830104216841f147f0f5c03b4a37809e02e2519c58b0a1e149a50fc1e7021606a24fac629093527be06880cf0ca120ee051883b040527a608781a884c30ed40eb826093cb143c2c0852693c7062c0b349df835244ac08885268ecf0aa4106876693bb038c27c49db816a072a4ecc5c30d49275e173832893a3141c23449c786760d4a4e2c4a50d9d26e691280a492f307bc0b34675a2be44d2337c6750cde1b724bac03b00e9253616d910e920b038c27b44c785ce07c4263490383e2200a47fc14b02a6041c1a948938a0e4342445c59909a122161e6841c856f07b403782b690771c7c3a948298e86105a3c6c4bf0f19200e17a90968f8b1b7c39047c3a4ba2f7c26847c18876166492e87bfa31e080a3a5c1bb00861d2a3dec47701491d2e155874a8f73457c3b647b78b32080a3d8d09f0ae91ebe338866d0db91eb619783808f4f00d420a479d866a0e0a3cdc00708391e662ca820323ce05623cbc6cf22691e4628d81288f1b0bd4329478b854e02ea3c3d09b04a5115e03c911708ad1e0e8c480788f0334c4093477f879a107a3bec1ed0eeb040c0b3476d83b603f40ac4767859e1dd414c476585ea0eb23b1c5d3082d1d7e8c480748ebb03ac24780ba8eaf1c448af819a8e97028c90682988e9345d40ac474387be0f74352474183be1b3a2b8c075223215c239ec045055e1caa39cc3ed0e67132c23c43758d860dba1b6c36d0d2e0dd2397c2a708de02ea396d1a9083d097e032825e853b0b3c14e472b811a45ea1b0c08d06c10f6603483d881ff12a407f472980d6459238ac4a524911c3e169924c88b3024c22c470d85ba) (q (ReplayFast.packedGroup 6 0x22d43fe88791062027c4f28876813f21d43e580950116026404b81950a061e542b1809f10e602842258ec91d8e07040df828f024604643d88156813f12ac0ca87cb012a022c04c8097103621fc43e829108a23b247a18387013e078c3408339066e18642b9863321d920c61b28877032a026404b88af1ed520b60438188904b0e7458d481387e217221cdc61f0db90e6604a8097039622fc3ea81bd0132025c3fb839910ea0d9443b81950a0e0e6c4578f708737153c2a587db10e2434443980a10382044c0c24399837a1f5435a8591013602540458099012e41cc363854b10260cd41488d711ed63d3c7708fe707360e640db9127094212ac2cf48138366025404b88f111ae0d94283881321a2231476547f78a821b323eac8250faa226c41687f6905f3c8478c81b71d8120b635a883119d247ac0ca88368fab20940de891706ca20cc04d8095012e1f5444d87f7032a3b2c7bd8f450a0e11a47bf855102ea20b474290d1088220bc2398f7c922f025404b89170fee04e40e6491786ca203c419490b82420d2a40dc62110352426196834a91fb1afc29c48e582360d2a462c0a111c922be148887c911308b4698481b8136025427484989027222440d48018a06147a1b2c09b012e0d92227c5030a86048428f43a7844e34c21b2c5090a5506f61b280d501a6226c0de88c50762364440f8095012e21321b2c8c5037a226c40080d301aa0e9c22783648bcb1794352444f9026207c19a8383032a113c487481d832a3dda227c09b012e143c22788178af242da409c0d701aa034c42b86f10dde36cc2c7865111fa22bc4098817103a206c2bd8631209922be0ca88ae91fb026c04c80971eda3e0c7c28f871eca3e242ca8613122d22be45788fd1216242431881fd1f590d9644188570de236cc1b28876918b200443681bd10022b9437988c495cb20040de88571189246e31182c6918b0e74441486d873a0e3c43645b98b721a9245fc7fd116b1ad436448ab85221862446c3351ae122260ca8908906f026c41989e5106d21462d985ca909b36147bb4807909a21421b2c0970ffa21b443c819503fa3d920dec0d31b66226c40080d5037a0d9440983b11b6621dc1ce8095100e21366c58f2303723b62403c095012e21421b2c0d3037a226c40080d5012a025c1b283a7100e1ff44368195071e2142403c39d02aa211435a8335100d0d960de8cd7113620041b286f90b5215e46c9884c90a3363c7b2484d8ffa21d40ca90b8901f0cd40ca91e886cb034c0de8cd71136200406b80d50136025c42883650da60ec40cf884d102e203c2a0839d0af64122426c6f701ae03543288097032a2134478888d12360e74444488d873a2b92428c7fd1b4e0654426436582aa0d92426c095012e213478f4365911a0cd435a8364908b0cd4422484d9ece06ec76841bd81a603541d881bc908b06541c147fb89fa12620dec851113600ac0698167022620041e281bd027e21144268dab0ff5213619a8d8106962132422c689108906f66d988b50226226c40088ab0ffa21d443681950a0606f42b181fd0af216a443c48ab82aa0cd435a88ab100f201c1c583649157360445585031b3a368428f48b5913621dc45f881290a336cc44d8851116a21dc47e88130df222fe6c088ae916b226c40080d701aa36e445a88170df21bd44038651103a0e2c80a8631103522d606b80d5012e36040ca88b50dee1be448d8651073a222448b48b581ae035404b88b50dea1944462839d1f1218c445f4db981ae035404b87fd10f2065437c86f510da194443f838f10fa22263188f8890a300ac0698167022636cc44d880110a204fc444887510ee140c2a0851e91d715ec2b148898b2236cc04a8097111223ac1ce88131f0a3ea40db8efc9b67026c04b8db18a1e14aa444c39d15ca0654407854111112b962c8809b018a035c06980971f0a3d942ca819f15c921462c8809b018a00ac069889b1002035c00d809702a2141c2958db1108a21443fd8195033e0e742bd8ae49b63044c34488009b5f00ec03b8701a44a1c026d5c335069523ae475854111f923c64788541122d36a635686dc9b4f21d42a088789b4322ac2a088b49b3b16a42bc8d93873a4312444c099012e3dfc7f5837d2021200644488011137025404b81ca912f025404b81cc911b0e241e248899112364c06b80d501a6026c04b86d30dee1be444d819f0ca2223c296888d112e15ec31890309b27034c06a83b11b25366617c865e9b2b130c3304d93878a22226c8c6bb215d363e78d81bb1d99362e0da81b71d8536262bd888c9113222443380d301aa0e9c6c0c0951b020e4c6c2ceef036e3e5a6c0c09707263dda6bec05b017535de0b08d758a0e14e26b9c63d21b935c614883809ad71b5c36982238442088c3524d6987ba141c20c85f10825359e25683d30bbe10926b0cc9f2549357e10582309abb04ec1ac4d5982ea056a6a9c0e9057202ea6a8c1e90351353e02980889a9b18d46104d4b87de173a6a4c06f0a752bde2838af69a8f16cc2e64d4585fe0eda6a0c3d3095210cc51fca3f083934fe2ab86150e3534ee251843114e2108a3b3c6130ecd34de01d8473014934d62ae84529a6701740a74d2f8c261152696c75f0e4134ae91280a28f23012c3c84d2981320bb40724d238872146c2aa4d178872146c68b80769a3b) (ReplayFast.packedGroup 6 0x1c261af87089c6705c43dfc7bf00e9029e15780a69c63082c12c4e2f85224172714c6350bc1381631a839321b937c635186970a79372e219842b1d35349e0fe85a0801b003448ec5791a91168e16886cf1a2a1c44001807485af37c416b8433062b10c481442d7a03e01ee21d901c801b00346e582d7086210cc8148427085a10cc18a85a300f6406c2e886dc91db08b41a74315922238d216bc00d1b96168c18a85ac83eb0b5c0fa4315a03e003418a8dcb0b4601ec213806f00da10e480b818911da349c274891c8ba30374065848d0ba213e26bbc6c31aed168e7028431086640b42d190289c0b407c810843b0b4640726e5cdcb1be123b6014801911d937c60368e9d1d4210bc74f4dcb801a3524037806d0b4606246e5885720ce1fca693c0cb1a4d37b606584271a4f037427c802900323812692c0191a3632ae31186dc946733442158ccc875701bc1d5491d881238746f6860e922300a400c86ab0d52105a476c4170826189471447e78cfa0d2a006c00d071b3774833891c862b0e340368e71062a3ce421d8f3a862b01b41c68e711e7a109c3f38f3b08723cd40368e7100de3c5479d817503063c9469383150052006466b8581082632ac2478f1d038e28cc76247e7801a109c06e80cb1bba247427e85f912221f9c2a28cd711d91f9e6ee90c912390e363f3842d084e0e346f88d2500da0c546e24df1886610c479f438d884e1f9c216843308620e32655c0dd01b2032c01281ab039e1ebc109438d9e82335c79f8d2500da0c542d1838d1e6d28ce0db87ce8fcf01b473b87e71bba39d4217842b1ce632ac73747e7801a01b473b8dc300da28cc217842b1ce639bc65587e70aa22472655c06d19560c542138cd70b460e32519c06d1ce90e366f886dc801b01b42c8800d14660e3473a4e2b8f2646b484f910f001605621c6c591071928ce2c88ddd01ba0364037854b0a7e23d429d858f071a340a338c69f0d2614e21c6c0dd0196109c0068a3309fa19c4091838d1c4638a435587ae9c53009400c8da9029d388e037806d031128ce2298ddd01b60364038806f00da3a4c73e8ebb0a9614fc47a8de70d8628cc4404e21811e470270ec6bf1bcd349601480190d561aa420b8d24801b01bc006854d1eaa05c47d0400d88a6109c6ee80dd019601c4037806d03121fcc2a5901f1eaa3f5c8148fa1085a075427e84f72036199c3398483205e401481384b10bbe0f4c00684248ec700a400c876288a701b42298e9d0876407a696cd2d01491f160dd87c49c0b180420a4dd982e23c5a6e1c06f00da060a6d9c6b10dcd359e2b5858e927b18a405a849c8e1b46d42124453899e114c2178ddd0d9a24f2262c20b1b65114e26484c5085e10c470286f70cca3874386845300e201b474a44538a1e15640368d670ad63af42298eb69acf036c06c806f00da3afc29e85df0d861afc1d78dc310f5114e1e98d672526114a386c4c5085e10c470286f70cca387464f80d901b601c4037806d1cfe3a546ec8e870d861c341d78eac9c3b037406c807100de01b403180290b1e3a5c7408ebf05be3874744808f03b6465491a92a51ace3ae270ec02501b2435a702ce0500da10a4218842f1d6938461e984529c1b076c8934e05805200642138e050c02105a702c4270ba21aac36e838d81ba036403686d10b1e0e32700c22d0b9d174601480190c42174420a47c5814a1f140944df59bea3a72541c015000a2a0a6fbc31f07913746037806d1ba137d62188437202d37ce388913b08392a1e54380a49be300a400c85d1082d37be31386dc94830f345204ded8d76379a6f4d2650605376606e80d900de37642c74de780de35d26eecddd1a91379635b86350dcd377606e80d900de163c35d8dd98a1e14e26e5cdcb00de01b46eacea102e639ea6e8cdc91ba239b4037806d1ba705ac73d4dd180de37246e5c06d1d1537266e4817102ee3c4a6e4cf2102da3d1a6e3c1711f45048e06e80cb0245371606580dd0f5e13f26e1c06f00da3a041af8eae9b830e4c85b480b81ee34523fcc7f9101536fe313824d1a1f343c1a94dbb80e201bc19d83729b731c5c3c98431083a001c03b400d85a200326d9c2d107b11ca6394825a9b571a7c35182249b4f0f34215841c9b43082c6cec2df04b51e0e26887830f45364e02780e70111363e0108029005e00d46c5d06308c536162448d8187b6119267cc0f90372067258dc2d5221d15a62b490d6834315740d04ae58a220f8c3524a3386b60d7c1d88eaa922f117451948f1816a18a424c48d78396073c08290d6918b12f41f1846690171f3c3f181250fad1fe646287f90242202a462c11d0236213a45fc507115f1b0c35248838d7a0c9a43fc3ef10fb16cc2e4487987da1722418c8310cfe185a43bce1505ea193243ac1cb0392015c05d48738b621722438c0a10901219e3618532906f33e41a54833867e04cc1ab48318af615823fec62f0b6e185a3eac629016a0b1a3e5c39307711ec602d80be8cdb0f0c319c2f90cb9158e7e48fd30c263f6a225c44b013d114604a80990c4e0934164444b812a026418b8241058504661208358813f027c6c888a1116a219a04fc09f1b22210c08c893b07330cd41ce8d7086731bcc2b743378996196a147c4cf0cb506fe266859a824719b427e4119813e3644441409f837a026c3ea83991136)))) (q (q (ReplayFast.packedGroup 6 0x12f433b4f85896a119a7c1c1251ef31a0c2904f77848a0b127b8c39321893b4e7668ed50dca3b4a7b6c6f90b513d9e95284b509393d960fd85a09ebb03841d74f5b844e173a7acc6ab12413d3e204846891b7003446d48a5801a22927a2c0e102cd3d0e86b81ca9e8300c401982a501c64a92789c0df01c23c4a79fc2ed1e7b07a41d64f3b82261a2279cc18d170d3cde0198021029d31b631e8c6c89cf139c0724f3587121baa792c6a70de21b72791c511006d3c8635c83930dd13c7e0c681ca9e3b1afc2f54e7d8dea39f278dd06714453c668338ba69e2f04943444f15897a0bbc789c2a5006a4a92786c6bf0a653c1e34f86930a653c0e0f3810b03553c0625e86509ddf0e243744edf8a061482730c3171cc13b6662f863518b13b46318863d18313b1e318863d19113b16318863d18b53b0e28986a49d7f323c2bd8c7a9d7304944844eb78af642da45dc6a711753abe37a85aa91d7140c4754e9783d2072a013c02701b60a92469c6a711a53a561c78b9c9d2738ec60e440d881a3a2612784ec9d0f1a041a54e85944a04946314e818c6a437273ec4e90b5539ee113834e9cef04941a54e73824a0d3a738c53f0a823052737c53f0a82307a732d06715c1398e1f78d469cc309141654e5d899e1682728c10502a138fe18c82ca9c53147c341c683069537de17786509b2f14fc2a08ab093c707bc4f1479983b21e6214ec091053935b635b8e289637023458d4d6787da21ca3a5c2cf0e95200e04a8802814f0114053420f80d2083a418c631106106860ef81a0917f1aac45f4d5f807e357a525c0431495358e0aa8d9688b312b422c470b80761c2a6abc1eb1acd35560f582d69a8703a46a14923808638fa473c6f71bed214e04780931aca358c0488d57245235549188d6d0d321a4472841af8da206bc019912b01c24a940f480c4822307ac088483d8de2215a315c1372181121e02c825288fb214c23e883d090e11bc47389230c55395600f8021053e038c233492390a611f449144d38bbe134a491ce551079239e473883d811a024449b883d0c3e11ec4914e5b811e02445c34e59897e0bbc0724e55812602442fc82b51ca716dc30e4e518bbe17ac15a462b8c56024c048861d0b6e17cc15a48e78c4e188c471cb5b124920f649b8623107911f642988590126121c36c808d16c211f448a84c30b59159e04780930a0214242b388fa890f024c04884870c3e189446fc8e30c36239a243c48711be188449288591245121e2438e530c523942729cb5b107939465ad88e290b3024c048861a90a7394442d861f10b22d6c4294e5190b2394415a8b5b0be6214a728c85901261ff2726c103003a00cc66b84169c97003c20e4a83879a10823c5c0eb01791ca615481b08c9f12f4177864e89a72a0c39443058f46196416a910f09ae134c0fb846f0f160c12724c4bf1c8f07c42c74e4580ba0542720c3f11a8d250e092895b0a8a25a24a0c943128215144a54e3d925e172c2d98c389c7718d43188c169a5731741f88c3a8ad300ec6954111822215a2401c06d01ce200a51bc0e7146d38ce028810302fe052a6f6c5090ab5372e0f581529b8b170401b455f8d621b1a10dc21b0abd34ae69580749b7b04442b690d69b3b088c1524d678976359a655c6f5195519360f683ae8c97192c071864c9a870ae4692c05b016d24468d6841c9033015422180888f8f1acc3644685865a1a123afc5df1b39114e0dd84528ba31afc30743798226335a16bc56b0355095e34686870a79055e0ea8d1480c702340498ede8053140c28e400d801a01b4014806302da05bc750406386f201bc0368e7b08663d52014c2d700da00a41bc80631b963a82031cded08de00340368029084e064c66280631cca010c0378e7b01ee3a2c0ea8e3f0e921c82031c5d101ba032c24784f719c213e2014c00d007a01d43af871122be1c4c006803d06f210cc089842700e201bc036806303021f1c40c8fa11eaa3f5c014815703aa03dc81384a907a6095a40cc00d00de1c448af837908623e7c7a987cf83aa1f1607b815884af095c2b947bf83c6056212bc2570d9d1d7e1bc842d0866406a014c02900321d5e24190771a06104a229c2af01450de67cd8e4100de0de43af845303aa3d6421d8f5a88a73904006817700e201bc2298fe31eb203dc3ab44539c8200340bb803d0f7e164422947bb83e60c023afc0250366036400681a90ebd1d5e3ab87ba8ebf06d47bc45a383aa38ca1bcc5a303aa01bc0ec8f5d1a863904006817700da0de408984270ebe420c72281831a4a073c3e7475f80de350c0368379084e37122d1ce41001a05dc01e842701ba032c3af84f709fa11bc6de85a31c76044c213806f0d5224446a18e2d1a02073c07b81bb0f8a0fbc40c45a381ba032c21384fd09ee05dc0378063090a38ec6a18e3d012619cc3338deb1c9212b42d14e3b80da38ea6dec0dd0196109c27e806d06f201c46de87ae8ebf39040068177007a391c3af87549c8f1644720800d02ee080c722c00d1c8239140dd84271c8e174478084391e0d391e680806d06f2420c6a44e45836a06cc06c80cb004a006405c848f090a39144f281aa9c8b3e2c21c8f8e9c8301b474e44538b2e114a71fc1bb014938ee1bc87ae841f024410785729c73010c3e24e378d3e118a692c6d901ba032c2488d2509f1) (q (ReplayFast.packedGroup 6 0x58c29c525982c60dca761d2271d85495e0b08cc30d460dc292ac0e7017546368a2871292d70e3c4b5513783e20eb259cd137167144e620791389d2f3a5c65a516d80be053a7f2c51107c93ede361916c861f0b24165830f05493bb61488b869cdb073c0e5812f1dd9374e2c08c9e9b9337247458dd31cd90dde8c68376870b0a1c0c683849b1f0ffc6c74fb58cfa0e0a776c097006d39d604d8e749dcf04dc0e74edb9db63f9477682ad1f6d3b6e76d82a9055e3b9a76dcedb05563ed2929c38f070549462bc8c9ea3e306948f848af8a1e22ba90dc6dd2436072a927c19f0a594936171829e8f7b011c3de50e9842a0a8a7a4c1e70216059a793c1e921ad3a361d581cb039e025c890810521d2017c0628e7587b600da6ecc46b0b760f6c276416d82da3c9c6ec8e749cff0c7c165416d82da39fc0bb8f4882db05ac0b68e8ca4970bb41525233a46628b214cc6130531448601a80310da2435c89080e123ff4afc0625137a26e152c8ff52058dd642dc902524985ea1952923c6b919b549161c783b8a4870cec457509d8a2e069484e923fa2a614aa84ec5270ab6119c0d2909ca47b068c2ad4f879f0e27028ffcb0d161e150458a4b0ba3fe2c2a573c38f15cd48ee4f18180a473033c06683aca4672a5c1488ae09d871b0c7615231825e00da917ca530a822942916c33d067e00da89cc3ff2271489e1a092268ebb016c3ae522b94b629ec29f8a6ca44f0d0c01b5225896e13da90ec1c5033d485690a89890a9e2fd290ac5490a82262a8b8c6e70dda1adc5d1838f17c544e60a29214a26b142429581c51a051f060be87c096172d7c1ce8b0a9eff44e489a9171189d03fe81490271fae404480f8ea1205e3dfc16f85df03ba03fa90bc38f0dd548564198357067a00da583cb070c7a2c12909cba70c7a2e8a907c14506b14836361851306861a92905d063006e04c429452098dda437463b857b1915481e09b835896732ce45944d979b2e2ed45e2853f17a9365e6cb85450a822eb2902c6b7168d480e8089005076a3e82900cb51073a2bf28ffc393071e2be2677c16519dd47f61c78380820f041c08486a4a3f704140e551f7821a14e28fac38f1d0147b626491eca3e7039405588d6a3e3145c2ad4ab7956e132455751ed87d614fc82851e982c220b28f3c6f1064d478e37a84e90b59478624c8ae908b642624a8c9510a8a15244a7495194a215444a851df8dd6476e2bc85a8a3af14e44bc8532a3ab0f9c4e851d3850e474a2b4c2af0ad1474e224861ca39f033c06683aea39b09941b9478388e21e0a8e5d1ab06a547262888ae507c946f61f891bc89e713cc2d651c7951608b457151c58df216b28e0c6d90b5946fe13a8372a37b0fbc5f851998c5e46628dcc4eb09b603928dbc5b70c3146d6294908f16813d168b78f44a3671afc3528dc58b7e37128d8c6110eb1413637b904ca35708dc1238036a34f153c2af51a58d86432a8d1c6210939468628885bf2115467e2888ceaa33b4844268519b8cd21c7233cc6c70cf2172a8ccc8510cba0aa42735197865a0de41a54c658bf631928c9c60918d102ce05981cea31715e437547cb83fe1f2a8c3c4cd0b41310e2a181211c512fce6218631051e18345f9518582420d3a8c1c60d17550ef617f83bca30318c4273517f8c4222ea245c48b039545f6116834986921a042e5517b899e166a273c5b30c31136626c84e6a2f342c44b24479889a11e28b9c1c90396015c0a751718a9a2ffa4a9c1ff12a545be25d89c0a2db1444352516b896a2702014c029187945a6889878ea2cf016c0e65165899240c28b1c6311e41458617d876aa2b30bfc318865ca2ab1b641e4459d8a8216728a9c4bb08cd452e8a5834aa29f133489343bd83fe0ef28a6c18d2297044c0e450698a0641a28a3c3fd09d944e689c9134a27f15042a28549131544f60c4814ea273150c2a38c0c96732ce429f8b149b2f44e45dd4aa5954a2ac4569853f15852a9689e8d970a962a9289ecaa70a8a2af289cc54b175544de5908545161d44d64d889950a7e269a3fdc0950136032406b87fa847316f411c84eca09313342678aa2a08b16dc31786189f571ae43734fa79f4e41142cc8faa9f4f16542c98fa69f533ea4821859720913d164e08f450a793d9e7b3849aa26704a488a8202a2630f6c233512d8c6236ca895c5510abd40c62a690309fd711347f551298c9640aa893c6310cb5449631a865aa247419c63547fd88921ff288fd067189d4476154865ca237419c63e51198c62185c33c86e8a22318d432e510d8c6a442617f865ca2070f6c23550fd80ae02da87ac1670a7943ce2bd86eaa1e308b484450ef966243ae80b8a72a1cf242459c50e580ae03a405b50df88122742868c5b32153141c6635089869a42242e650a78a1211a468190a587b6425e02f8414a11f044c484508b8d7e1a92663ccc70b9142261f3811308c5421e48481130a514216030805d08c541fe1c983b6a0f30fc41f78beea0e714fc1f7851ca0bb18f4382402987d614fc01444e589ca24f2277c4ef0b4d416e3058aaca0ab419c503504d864a0f0a818c1ff0b4140b63608372a04308b44285017845a34422dcc6bf0b713fae2db863d0c2d3f8e05081c29f8b028423f4fad801a21ba7d1c22705f20b127c7c5b310253e2e07580b89f130f8c2e14f87896a) (ReplayFast.packedGroup 6 0x1a9c4a089a3084a25724a1c54b131217f44a149a3809225040928947a0ce281a4a1c7c71345250635586a7129625042fe87c7128d10964a1825b8d5a1a9c4b485fd03071f1c4b1407f8d4e1ab42a48121023a273a024c04925b201fc69d86ab0d52105c1ed83cb03061a9c307828104f60a0c2eb8d9b1b6a378c6ff8e0304160b44254825b2352109269dcd971bfa012496c868f0d4e1aac28d8bff04f6469445a8b0c89e7082c168825a809333140c192d9009205a496d86a90d4e1aac6fe860f0822175c6ff84331a7601dc7038711090613ca96dccc525b21a9c355851b08720c268338bfe80931aa435386ab000a00f4021804b009233346538cb70c1e104468c827504fe175c2478cd119aa32ec6608cd909520b44217830908454b660898cdea58b08ac497508da2761e1266dd08d10d12a1e2478aec8c9321a42398a8689e744ec4348e0289c31c5c189c5db20ce155a0c1ccb90c16336c0c186d7258a13cc270864901ca0c4c2d446498dae16962c485a889c31b5c2c384e10b490c4e2bc83130c5a19246d986a722e10c4e36b83130db619dc66d8581022616240c290ff03921aac35484e90822365c83386a70d561ab45ff8ab1024a27ea96bc6d703e216a26cbcdfd085637fa66dc1130c16061435586a702c22ce40aa86ad154a1ae465c8cdb1b2d4b5650b8125189d13ce343868d0a7205840de418389e6182c0c144f38dae13ca932c6ad0d4e1aac55286a9245608b4738cc571ce232120c1c6ad0d4e1aac55281130106499459c8cb91b2e060c0aa9246a5a715149694bf7980a39c45fb52d38a963122968c6a70d5a25a42a38ab0a59f312c2a789a2a59b25a411689b6940f1a9c35586ad1586269c08d8a06935b15042a489aca597281c09089cea59315042a489aea58f150450252c58d0e1a340378538a58726ec0908adc8b3b012c2ce52c18d720e7437452bd820a355295dc2f91b8d4ae60838036a56f14ac6e585268f4f007c3d352b580ae02fa761cec3006d0cc6198834a840b165c10252af80ca0b3c3b5473d876a0b4c39e513381ee07548995255809e4952765c0591a35330e8ff83db01892d662838cc28b6b335c02f846887d318c430c423396b24abc7654015855e005400387610e3e15dc05382330b6a0fa42e452b3820a04242ad4b5983763b2a582cb59073a2c12269c4b109a546560eb9194a5630bbc1524ecb9dae06d476552af83723d8a956c03f00ed1de62ec87789bab37540be81711ea94aae355907ca55300bc20a52a78076028a951c10702914a5e37c92a30df216b42d484b70d561b741e4848d252d4a8e10883c8a543088c14f529f897615ac6c049df83d2277a1efc3df08294a760d782eaa537176410352998366354294bc66f01e210fc27c52958dc6155220fc3d30952107a948c03b00ed4a3e06680e109f14a2e25a9130a51302844aa5285803a4a120d4c1eb03514a1e048808f1d914a1601984148e4f00d401983450e8517a62f48726a0f718346c94fa983de41ea7d3cfa71f514a0e028814e98a331fc6288541192d222e217888aa5030f6c8a9527f8db20b1293dcd93050949e631182c4a32f05840c4515d827e0d626f4cde900f10646030819104a5421e03082529fbf48b401b812b06a93dc60a290c09eaf12ec23247b38afe06748a287b29e673ccc41c49eda0c611a2319c63313d93cce1c492789d4709244e346339d4628548338a170bf6284c31a86331e653a8e3048ea28cdb0e243364f339d4617ec3798a1307860e24740860914293a8e8338a169bbb129487c4dc78b6649ec2e54dc380c239d215ec4850579345e1e7804d0ae923d60e281aa914f01948ae47c5807a03e40da819d231a01da0f1c1e30f8922062578da690f7128c6d3486989520f4c20e485f81f2074c0ce48558b2a076414a484f82163552424c0b90042119a3fbc03d1a2d16761e6842b0a360fca06dcfd706be404206cc6bb01b216741c680db0a821fdc42488a70d86335c84788688fef036c36186bf1a9215e47b887c710f5036e2ce884f1a9215e43618dc1110103662ce87f7109e377406e80db01b201c436186bf11b6220449983af072640f47ef85df2096182c329484f8d76231a3fbc6af0d8d1cb67ab8dc71d451b2e258820b0e59167635d859d0d96217c35d86c3232e2202365c59d0d7e1b0c34a86cb0f8e421c43d46cb8f8e21522cec6bb071a167442f87f7109d16761c688f50d9635242bc83b300de01b401280190312053c3f1859d0a8200347998ea11eaa049493f459d8b3a1f8a365c38d11ea1abc36548f58d760e34037806d11ea44f46e187f30a8605b289ec06f00da009400c913ca4ff07541008755231245d403b800302b136ee3618dba8d271a843498372a4f7139c1138287058949e617c83c2a4ef189c71b84ec88a7010c2294db9894636e2639c2d518e51f3e0b587cea4eb02d44fa440d8c521032669c62519a5200e0f88802a4e71bc42d452718d7a479a182c77706091d260b7874888371be420d4943823a250a715c0671c551cb62ef872d0ebd383621b8a3f808201da0cdc1711b7210c484f819b0026000c51f431d811e3832186c31d061a0392937c051011149b602f841287770bfc1dd52698a06499e08e851ea4cb05840c3526385960b2418682a4a4c3037c0708650a4bf025404d849aa4b7))) (q (ReplayFast.packedGroup 6 0x4dae56f8de50bfa2b6a9b4d067107a2b82328c4bf0ca14d9e0fc9244a6cb17ec56d5363a24a2b6a9b0c6bf0a0e14ca9afd12515bd4d762fd8ae09bdf1aa46f7523d8bfe17d456a8d6715b533863558ce0a3cf18247324f518c4e0c5c7bb48e5865e23923b0c761194618f465247618c6218d465045739ea23a62034c62508be0ff424d4015841601a41578045011a1d8400a871f0aee15cc0cb811704613aee1ba816694ab163491e4a51821a0d12518c58113ca3aec2d3494f8a72040c8eb4327864e28c452a908f144d0c9e19390bf14890c9e193894f0d7a29448f38a5294a307fc9228a38864f295451381131aee1af419386ef14b249c45298a5114d238a252ac60914aa29646c88a45107a294c53489c715ce0ea4808535b9f223d340b88e90a6af0bc4137535583f2431a663c3530d2e0c9a52ac5070c0629542fd8a570b62331a9a9c5b1102529a69a98a6926ae16442a0922b0bfa4d54542535987ce21ca9abc5fb26aa183452b53558c6a196c2c98de494d34d4c528860d14da17f45348635224a164c6d953538b22109c29f854b099e48ac2fd912514d117a602383f30bd202929a8c3ef0a454d3e31e91b6a69b419c46d419b8946066a9a5c1d504054d260bc87b6a68f05e43c847c582ee1f1298bcabb0b8613fc00f81489a5f12ec98b44ad895a34ba9a2c01f0062052a9a1c05f10514d0602d8828a67f15543d486e322761d5420e80c3040501fe2578595083a01fc2aa533d887221548c79116a22b05e43db91150f211fde07c87f6a6770b744534a71885a29c269ac4ab1a694ce671584a31be529c65388868a66f09948d2533585224112791c1091e454cce2c3853aa6631bbc2b74f598c463d620d5c10503553e2e02b8f8aa65f015c05c532d8d5a48b48ff86a4a1971afc13690cb02c21a8c29c45858b0a48f2995c03505454ca6266865a98df18846704c6d98da31ba993d22d06ad4c962058462a647271c02e90c0a6430cec09d8356a63f0cec667531d8676469298dc241138d4c6631482caa62f0f6c9524abb806600840a44a03a62e280c08d8abaa62f047409089caa62b2a2c53d84cd14c14b3e25a8485138126b64d692ce87871b641e1531383d6435a988c6f907894c3e311862909f13d1e07890909bab37547a3434d865e08b4776829108f606e41a6530d8c5e196a8f7d1ef07594c2e31384eca6130f9c2249274a60f0f9c7ad530587ce089c6a349718912440a47ac10511e925ae4b58393073a25c239ec1bb0e7919ae174866b06514c0e2428d1b00423e12697c3cf1a5d4c062448d7ca5ff010421b80788cc7199433152fd854e0c0a97dc43f25f3120c27c4e2b886201e24b6c4a303aa05cc2178e2b001e25b2715c173085e38aa945c737078138ae0ea8e2a8eff128c214877e843b08741b4826ea42b174c142513f81e244fa904d1ad10d12f960ec8be4a3b315642bf513f85d2476288bc17d00ed0a6616d82989c5738ac20e5051885222125f2c4a517c93dfe0eb82d30d9d096612c911724b9342e3a18d0a8cab0bbc25e8654884712c42114ebb89064a2a37fc2a90dfd1cbe253865909aa1cbc1814eb5857e1d722f2c5e70bc9267e4cf8eb5086241424cfc429085a3aea2a8cf7f242a44fc2a8854b133d3e4e2cb8f929d2b0d4c8608b5780ba052a582c6e90d624822417c5490a9e3122199c62306360cca119c233105d2c0e74a8bdc95e32bc4581839d16ad2bc61c9838f15e12bce5828393071e2bca7a3cfa11d1605d47a34b0196020e745aa4f1182ea05ec0be8f10a5ef33041da8cc8a5eb2f144f9812515414bce647854318c134ae6958c9682b707540ad52f180ae0542977c05f02a14bb696282c8a5d710ec26b8bdf00ed25b668a8e2b002610724b5c96b12d94ba61c7839315dd4b9e2c7924f01c94b96077926e95cf0e4c57352e383fe4912970c01f006a105a96fc1fd218d422e283908a912f051444b491b803600b412992c512354b76312840924bd39863138e60a58b006c01692dc86cb035406983b12589008e1b28023012a00bc015801b005a052c736814ea5bb0c6c129524f8da2035c069809b012e493a96dc09501321b64164491b812a026448d4f519f2e05c47a852d9836e080a968d23523294b1604a8099013e0c5c5a786d9058d46a601a803306893a2612092069c6f188c45d4d3b881238dc66949c385920b2c013c0271385281e0198515035314ac0d48526934704e4678498988ba160c293495d8c4e103c74449478592250e07480b8928316f411e8cd28667090416241178666045c1a548f78dae16b2479c9b1099a266a12dc25b15851eae2f5860e84b70fc455c407fa2761ea2024c07f0092146c12d812120ce1eaa1ebc3d710d11eae35386a90b3f26dc43e89bc8aa7121407584b509f1096e35486a70d5a096c9688ad90bfa21cc56e425b8d5a15142a4825b12b501fe35386ab0d5a01fc08ad067158501fe03f80490d4e1aac08a81791af110962cf86e50cb5047e116892e822b250c4d3407f8092045403f86a70d56047a03fc07f0092044c0bc817b039e364c659411580921a9c3558115023f419c4d341158d56182c35385fd023e045421386a920ce23dc62b8c630aa6317447987ab084a15cc43985b1079a35b2212c6a70d521aac9628c5680ff0124212807f128d109602486ab0d5a) (q (ReplayFast.packedGroup 6 0x36833800d00da1d8c22389290bfa4d6449947638c0a0032038c6050bfa24a4499807100da0a14113892e801b00348e2836c830f1bdc5c5400d91b6061c00688a5071a469c3f0418786da39e446d8187071a44f43b188cb1b7615044374763830e44f4037806d133e1d8c468c8d106a5061e037806d030e01c4037806d1b921f841428763133d39e637c83c898cf15e47b648a5914a335a466c145119a319a734c29109cd05be7888e6902dd39ae37a839a9c3b063485d4db3894610726a4c55908c923662ac819c919b1a8c231416f80de01b47888e7902de39aa460c0b52631229609f80d88fdb38743e387ec86db2334460806f00da236446688a500e201bc711836c8fb30764101436d9a9215e4862838907260db43ec48d983121fca46acd490af201bc33883470a3201b40c48071004a00640a78f311e563c743f685df1b65036e06d8f5491a31a8c82d48cd80de01b46ea48b98dea22e2463c14508c61a8c1aa486fa0ca21ba460c8a5118201bc038800d06da0e2403686030c1a17ec46688d1125e089c861828491831824460860d114a003446c8f210c622352460c60d1f5922e63118da8914b2304452806f1a9219c42bc88b90c1a231a45ccf1d1bca22e278ec07126ba3c72460c8c10c1622928b3c05f22cd238609f88e126d31a8c29447ab84ea1eaa965d2cb0cb54d9651b81ad23a14d7e36b83c8a67b31c42bd8c84a61b02847604ecf811a024c76744a781a60eb2182c4a706094bf636185390ce21a6c3518ec2a383024404680931dc93ede1f8848096bb0e745ae4ec39f6e3b0a418cc85193a326c4188c70a35f01ac25891aea31b470416345178da21a9428ac5170a2a00da802d02f0cb240127d8c4a70cb2135a42fc85f231a4aa20bac1751f613b1e7638c8ca203086c880836ea5f712f42334e59813239623a0c08f0e814be60f489e8a2b7019416a84b122b54b6606680e109f94b2e238861694a715142a08a52a57301b402892b8834f069c2c68c9e8a6f143c29b52bf9d022a12957c1ed02cd4286850876ca55300f40bb8074a54f0244167910e9f7703c427e400fa05e3eec814901f001e3f5a949ca6514d229aa6e5cda1252621a2088c1111b9614a2943c1eb0976436401992be9a4b12646928494a4fb09149854f4f9e9e1a7c66952698d12279a933c6b721e5495e267930ca487150c934523d87de21ca902c223058545e625c84fca2e3006c95451658b1233ba734c1731cd143fe1d69256a1a700cc010815093a70064012806d21a526764e9875486bb26741ae50d382a2061a501c235048600da3bcc3010ef2081a4e9d1750ed926761c7839d13a5257e501899d024a257a29ac5070a692b0e1c491dc823b434c965811d02362b0a869c9a7129604944b450bb87161e7284ec3eb099214fc29185a103761202845c1fd24891a0e08d868324cd242e197890a9bcf32442a18c6285b30b7416c8fc881b303646f34949935e260c0fe8948a0bf143c64f8a1f0a69416e34b8538a0a306d492250318b0216a2813c38f23b93d6634b868f0d3a1a8c6ce4ef5873a42da759c12d027a00da73fc1d325b11f160e987c49ccb010499e415b82e6056a708c4b525f537de355908a940f117c5034df581224aba397c0310e5d36862548e109a4f1bdc7ac4c7389464142335c0f10cd52b8618f927895bf00ec03c42bd896a0af256dc4bd1bed2b560b781e290bf06d442f4acf8c4639fa55ac08d250d2a1e28385b4915f079c87f477f81d62a1a3bbcdb322e11d2607b87488ed34314902430f8c460c3a397c01d2139097e0be825e8e0f1ab492146cb8da222ba1ecc05d2175095615592a6801f09540078ef484ab082c3af91490e2201147158ea1002a0a0c802400f84161d7c3b492350bbe1dfc80d91c30eee0b7c1138255001e409c2448ab5200a0a1432c92fd24a9003e105875f0ed248d42ef877f2036016c00791c30eee184416f84b107a649f43838ea1200a039c639872f07b207dc7d0400f84161d7c3b492350bbe0234049800f056a3bd481386cb0be617e4213855320521dfc80d8abf80b60f6c2448414956b177c6d091490e221c1c0038e2b15691c1e2ef8da10ed248d43838ab585063a82556c4b525f12a760f48d28945715ac84c42ef85de2dda3ccc1730f31267e515899f086610bc2158eb2945737d480e496592ca399231bc2fd0c6e19724e6c2f91b2925968698965156a273455f842726d22b3c91e84f523da180c20849cd92ca2b5482d90d326d22b3c55a8adf099a2b8454e8d2722ca45e44e649a38c462e2a4b2d365157e1834556936926be2b3c5708a9d15aa2b7c267903120be25944d18a2a95ab180c56a860d155a17d456d85b126e217229b2c60315aa183455683ef20b64d8e28e867f0b914d7e3048adf139a2b8454e9369159e416c69384cf21a71834556505b8c1a4da45678aad0a7e2afc9988adf099e4d7c9b24ae1a6d62afc9b9850726da2ab49b48acf1b222b8482d8adf11262ad426690d31e1a4d8a9b5d37326d22b3c2a0936aa6e736449b953778af6166a9bac50f0f99416e9ba936d20b54dd630493738d9a2b821cdc6a907354dc61f383ef13a22afa9b7c21525614db69b48acf0a964dae6c88ae0a1a715e435890d2a6bb18b46d951e7880e118a869d1e715be379456d9369159e4dac55690d326b9) (ReplayFast.packedGroup 6 0x1a5c97353258d7e141c94b527b8636188c7aa50bb87a20a1211cc627048a4c2c93b82390b76050c85d423f849208fa7aac2c505960f4493d49f193e207fc50a48978d464c923fcc62b1ea908fe3fc8897047d489e2929226a34713a48d152b78de62d3a397c0330e5d3b3e0478ecea45f1b549b54e95807e4cea3d9c33b1d29077e0ef87b294e310c499c47f7808229c20bdc17b0fed48ae28792b6938b07644e2488b8946222a102c1d90409345e0498d1694a7294c91551d382de474c93a4a53a45e294c2a58a648ff3225c3fc4ce18c4633829b8c26b06160a1271fc629015e38fa9b6c6bf0d4217aa9b5c2cb26b20b229aec16f11824d6618582a4a367469c23380e102a646ca983c6a50e86149493648b5916a2ce2203c40708d12dbe1f783ed16dd2cde98388c684a3094459347ef94f2323459b8399172d129e06a84a68fd720e43f746c186761b0413683730d5a058c8cf87eaa69b49bc1425341a1861fac1ac5325867a430c992886e9e6718c4799865c919b21bc466532d8d461434993c50b00d9101e20383f92643430c97cc6770a5146ae06691aa919b2354018806c84a3317c5358399170508fe0a288cd08c6094411f51f78b7e3f9249ac1f11269238e471893696cf0afc5b34d5d848e3572629d1f70d492ef659b8541164d2cee2a08c8696470fe44e846b585a237a2359c6b50d662cea42fc55d10bd26865be8b2318a6299c7178bbc905f20bc4d04cb1a5f207a40a983548c3f187c3548cb0a6332f04123823700314bf6019851123ad4b9e351833f23ad2f061a98359028221ba00cc01910de0d525a8c1f103da14ea523ca4716a20e645e04fc587ce3f1211fc23f0ced44f62bc913c870f06541c352c98492481a95dc3ff067a430a73ac6ab1ce945de28385270a5645dc2c689e8a52f253c66b525ba4c20ec2760c14d1d813d563568901026e481c34e8f5497370e645cd5251820e052a91dc51323bd48c628a8526a45b0c5c73c49a58c4e41f22a7d2c9189a153c4d25227821245b23f0c6270fc1483606780e309f545e64f79178a417141c8b251f3803243028efc6c324b51d960f48764935713fc90649a1935615044d051cb87f222928dec223058946e6283853ca36737b425d91a6a357068c43a4a558a1e29528d3c509256d45de35586d10a121a928a6c5b5006d430e0a390c29b8b170434f85bf1b8a14a224ac4952682126289fca87082a274289ec449195144e60f880e489bf137c2d651338fe249640a450c3826600da4c4c323078111862c18527131233942308f84a17704c401b50b7848e4c8252cd01714b141d62888d0aa0cb04140a55005a00a40a2831c16b2265416e94b89d09fbf0e9c4604fad873a3ada793cc1f0732296a70ecf271972327e8338fad181a2ed45b68b15073a1ae487986eb180615e470e8c9e9eab0cfc7aa4fada0ce3c9c37a8b6d162a0e7435c91de8a6f160429b4f55839e32ac6378ecb24aa48ec757479d873a42dc2bc8f550f3920de08983e7106d3d560c68dec9e631be41e34f27a0ce308458a8b6d258218c460f4f23831a49443754f1d8c6203725a6c89b08352bee09b81c9115e0612573cae7169a2bea2d1c03f0b452d36573839d16993c4611182a29d8707f47f14eb39a622db273ac5071a15277606789dc9cdb0c2c18c80e49a373c9c1e349cd9a3616b249ec9cd1279396639384149b1703b4044419986460662006c00d1b15388e0068e589c03003497e4517801a145a28ac00d0a2937460068ec287b300341ec4a03801a280a6e2c00d1d652a760068a9c9b8700349934dbb801a3c8a694c00d1b89342e00691b2995b003499649ed801a45da4e9c00d1a1524ce0068dc29253003489f491d801a32b2481c00d25cd0666006819891b700344f6430d801a0c3246ac00d1fbd23460068e749197003473648a5801a482a437c00d24591fe600691388fe700348dc47f1801a489a3f6c00d23e5136600684d88fd700348d547e3801a34a220dc00d08351f5e0068902898f0034263425d801a09723e9c00d20e9039600680e489bf003426f4037801a00da33bc00d20c5134e13f8676875717ec4c7438d862e23021b6d14d23b90b7e356906a82df18a405a82c881bb4aec32e40d981d20ca2038cbff237a3052036c00d239500961fd8468803300340a09230801b0db46c8800d04fe00640388e23004a01b406e814e80df181420c406d80de01b41f3836d001a0c5c7118dd10fa61f5c06c8e010fd50366302934c80df05bc006406d80da003413f80dc80db00647118071004a053c9a6800d06da0c9417c806f00da111c6e484c30cc21fc2038c9d1269a0db4038843f238a0362038c00d00e205140b7c27f06b101c6006827f1c4601c4037802500320d641a9814b0d2e35d2091d0db0c1d01c600c80251c4605240388dd10fe501c60918e230fda01c2091c019004a388c0a48cd700320094711814900de01b43fc816f0245061e16f84d282db0f341f9412380de01b40b640dd80de2342065c14919ad01c600c802502a201bc03689d31b921fe43eb88d50fc500361b68e79001a037406580710246182c44984fa82470db41d580dd019613f4091818680e30db400680dd01960e340388cb909f90e361c684c310de24742cd486f871a01bc036854f0a8206243f147e1849a0b2a3b1c4cd2249)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c8c9a04c3584fe092a60ec6cd144a318c63e89bf2486324253cc6cd0a46173c62b48dd951632945d4839916951f4e833876084970d4c4e393388247048c12544fd9a9e0224028835882471a74369812306a609f41e443b19b3a0b0a125c12304960a044e3424b9972092c09183b10502481a1d8c44b263200840918089019e033419183b10781092e12581230d5a112c86d824919ce1f4c34b86a1067a4ae427e88cf82fe14e227ec05124a202241ff832322aa13b2125c123050236441a9812304f60a0c307936d07820bd45a883b08247048c5a6824b024618ac4e384fd14f20dfa27eccb904963a8c12581231ee218ac19d9323138e1ab460e8d910d8620a406480d709fa089c2a8899f11ba19e44674c1d84964c8c19d8123218204bc6c88b189783305c7408c1c8497048c5a6812304961a74480837f06a629e613f93868497112c53c81231d1230d453c4019978208ec1258018986b048c98c88ef006614445b9c69723ad29e653c8ce7024629e409b933921b529f601986bf23ad1946174864b0ca23c3253cca7914fa1bdc1e4455f8abe321253ec12314fa0d540a0812f14f2027c9c38b198d5a183c83a931894fb048c755933894bf2dcc58c8c350732297a53cc27f198529d653c8a7c904b2ccc5c98c81104a29d253cca79167d29761f683ef14b9330e0918c2586a6481c1ac812f10892e6e1f683ef184929e65cd8c9890df320c7638b9714f239a464648458d2e1a8c8eb46c193a21d0c89f4123824639e413f81231cf21b04188812306a64e442c481ed1be11b0698881238326048a2e0c29113cd125e36886d5018a330c9bf41239b2232e424b81231d46183a24bc5f90246170475189c7044e1b0404a809b0192035c27e849707ce419c2e7892c906335cc64b43c3943631c45ce880f168109ae4228b48824732e4225826b0b82048c3518697067e475c6ae88cd2726343c307426b8bf217041358237048e342c1aa86a110de090411385f30d7e09fc3d5883122f2496c4f783c31a4920c650385f30892419c41888511f574e3c5a44d0b8d7e1ab41a88dbb1a1604ac4a7426b8d7e0d641a986a3067e475c09d853322de0a141e0826b1f5545be18882790ca240ea7d5c1f1076117066c885c09da337bc8df493386de09c41e045c18b8232e4751860f1d46271c11386c120ce24ec428892c92073d4c807835f1fa917066c88ed10b8224cc188844b05f232e413f860f04f20d4c3e986970a6615e44818e9322de3eac59c516f8d9a26bc3308c2092070d4c34b85330ca213d403d800e8b1b12ec8b7858d12053b462e08cb908964cb430745c199723b4422585c11bee1afc47092e6926732e449992af2727092430752af86a60a1419e9394926724cc65c8ed189ea17cc2088ed0926732e49c98ce71266183a724d051078124ce1ac823704ea0d5419f86a10d2e0d64470846d126645dc1e0833f255e39229cad35707814e4e65c93930d2e04cc28388e123ad4e4e09981470896436c73a860ea0771afc69485ea94e30104538437f95ee15441bf466f8b5a16a4078866f096e13e27a2cf45006611aa4ccd393133210b421b903aa72740d47538431206525464a88a6d0a8e25528dcc033082d392634b936d1c9246e29c8c9c707613d0e57b84109d5704dc0c54553a5b213d4019845f0aa63d0a4d7cc2117e2133460649879326261c266898a93333aa42148eaa862b01ec18a4997933226bc2658996a71f288c5d3880f18f54e269c48e909da3267c70e4e939da23a4a4ccc4c9099e26629c6d06713294e2e82c8c3f18c647b46484315a03e0c5475053899fa210c47ea53878de60f229c2c05f082d4e0e7d98edd055a3f229c0cc6107d630f23f0c6270fc121165118ba7108a31ea9bfc49d13814df6019802102954de647f8358a1c3414496c90e109f9343e31283fd1a1d1f861ac813b0d5a0d5c3f082c50172033c6ce525b85ea496a849d09318154d8e81590250c263fa244bc89700d901ee03d8e9f085e3a7203dc43300f54cb69968ce71a7611a295dc40909e92df63128b8a87cb1a841f245c18d4216fc2e090c306a9299e5be829114cd4a961488a6ca47f286c5ce8b41108a31c287bc4c9187d424e5b58b131f5a3002828c0e321ed37be1a9835500ba424a5abc6bf25ce14e41a983550a262d5a6dfce8118b1363e3b092c09a77174c95d8352995f0fbc9b145378d86058429b49418da237ba282c91d0fe222fa006cd3b25ba10243128d8f1ece01640068941016e034407592a50a092c7e284923f07b614aa386c8c102de0b8c6ce43d580d60f543864afda04e414434449d5995e1b22190c32101720c3a228cafd13aa2bac58f819524a50d5e1ab8451049a36fc1a9813b26f1451e1f384809b87172433f8520881b026404a82c886af09343148357081a1a848a3440d849a11441ab8dc30d421032518ca3113a14bb63118099012a4bb41634f7785f23dda93ec91d24f94dee9bd869d11dd4dee35686230232090418d88ef18de04ec1658321017133de2048cf6a6f30ff4437523f8a1248fc6f648b98da222e259bcb37241d4dce0fc89f0a4cf34ec6698f55828604c448e43218c46033c1908f5905892c962f982450c4e18147aa493d927a2302590cb21164a499c58f533b993238146494c2798be381462c4bfb98b2309c6b38bfaa673) (ReplayFast.packedGroup 6 0x157e58a8f2716d9153e0d38b0b0752327c46e82a30296101c24bc3c904d621fc1e1440789ea02fc82c8fbf20863bec7fa83bb855a294a1d2c8b50d990e8e1cc8c9a86d72e746b88a7e8297052c5364147a0b226ba040c8e10047008c30680230c16069c0a3808112d60dac5ab9067137e3a044dd4081828e02040d383a906d62d5c1d182810ae50e8e58587c715e502060d3808112d6051c1a9836b16ae37c42bc87688103008c0a3937901020dac6ea435d83f607e45ea41478046157c24b8249046e069c3058281044e141c4e8840707ce06f41d1894f1baa1abc4b587ea80fb26c40fe89848047008c27e807d028e008c140854e828f0a049bc41339d264052011c133034e0ea41dd8023037a025c6ea896b0fba1f4440e87e482670d441d28133049218cc1a94133828e20f4099414b98c235c45c24133834e04cc1b58dd512d64df40a3814b003a0d720a5cc9f029604146e99067137a48fc43f89a686bb01b4195835c871716c42e48d6707de2dbc58b838b176d19e65858761202904ce1a881328c671a8c34b894e8b1b1bc466341338266157e9b4835489ff410c7568431207904ce099855f08d234ec27f455f8d464c9a27fc133028e20f44e883e709fe4c942af8dd50c1e1bd42d69067098625544a588711335157e3ba89790b4a169c37a928e89ff0fec44b4147834e051c06484a709fa0eec01181bd01ae034c2c784ff0ae61cb44368d89111d13fe3ed87e90fba3eb43f243bb837a025404b8dc912d6201c3e84147828e0d4699c88ee828f051c1d28351034e0ea483386ad06d637544b583bb05ca180c2fd8497048e052c27f86bb020d0eee4aa897f12de22344de436ba67237ba1a8c051050223fa179c2ad14b9051e1d283510c12069c1d490670266051c17991d1016e344c0678167054237544b58955129625fc4d88985137a0a440fe8f9485e70d440d3836b25ca0bcc35687ae86d704cc08981a706a21824833849707760dac1408dd4892f4ce41a943bba0ce25fc4b7833506b90dae1d48f4912f24cc46f68b0b1f4e2e644d88c6b17aa4d5450b435da0ce25ac4aa897f1ae226f2179c3a905ca4a741b582f3036e0d721a8c54f0502153c11b8247264200cc33b835116e60d521a8c033046e091c33b8249034e0ea41a884971baa475c35d83ba892f00cc356816701c24b64689849720ea1404307454f86a620cc42243bb92d6419c4aa894b137e26c44c281fd0775145613d936c8a031aec4a744d995ce4042225c0df019a0ca2125c851125e32820d3c1a7049639e498883110246021c0c481ed04fe4e421e4ca07249e00da125c1a704960f164e383bf84ea4c72125c24b04820efa125c1a71aba112c4668d0b1972048c30280871d56092c50388e10c1a0efc113906711ba1d8432d83c5262a2e7464b933519350f1642885cf1c7a24bc1f88c58877f069c6ae844b119a048c68580871d56092c50380350a2a0d641a986970a660efc9ab893505090efe1e0922b06220c8c2c6424b834e32e4091860d11c218140438eab0766092c11382410bfa330c35886c7077e0e241e283c91d0231421e4c8511b7e24bc59d43c594ea2ef41e28851174a203c63c43bf849609fc1e0424b834e357422588cd006a048c04383530bfa0f249ab8285077e092a1e4c3c9062e0f021e4c123034e32e41a986970d462384302860d010e17f429985390af23ea422383c107ce0be426c83c90a0244b46f28c870a823162280c6b114ea21bc5de90c519d221f41ce8b8089b31b341e4c8dd0ec219721e2d2c70c65092e34b86a30a6624d41e241a7834e092a1d2d33906a90e8e2e78926834f069c73c827f06a61a5c35189c7129d069e0d3824b86aa430499c41a79972048c1258237034e0f2459183a30bfa0e94361860d049205141a882270d5a30d4280869f0b8600bc3a188670af2147c26184d90a9e339c60e87610e09153e12489330492153c2cd855e8a9f089c33c451f8502111a280c24b1646048c11b8247034e0f242fe8c350712051430683510d5a3744280851f1642307449d86b71071147e2a78e81135914060918237048e17f461a81450c1a0d4408986ad0e0e374428086cd0a3e23e261ac64b04fe063a591c1a70d86092c1a88a7984ea0dba1e4c1a704960d4436183c91da124ce2cd8d248793069c12585070d860d44124823712660e94658827f07921b4c3838b23005e026c06b819f26c2170a0d3ccb90496091c120809f046e36ec0d38123025e342c61a8a5502ce29e430691d70a761abc2bc87610dcd30d661a83c10efa4144723853a94f3069c0a28d0b14f134966278c33190a4d4c6454d0b8bfa048a60ec9bb18ba150c6454b219bce26fa53cc6cd0f8e26b2417c3f118c50bde5908c4b1d6e31020d3c24b048e08dc2258c3507922c8c0a58123048209241a88def16ae30749598579034e4e5401986f30da6044c11386ad0502342c2e190e90c96041c357882f07ce111c26c8f3505ed20be53c882f11ba173c6f28c50905f173c4174d0b8496091c11b844b186a2c8c0a58123048209241a88def16ae307495981051b7614ac0199152983b0f24724814b0de61b6460e858f0a753076019822701be03346898653183a3d9c21f853b1a5e349260ec4fb183a330c673c82f125e26b260ed0051839330e7d58c8190a20f0a591c1230266)) (q (ReplayFast.packedGroup 6 0x2066078c13162238145d7407b8d764722015cbf917fa2eac7028b0c8047008c040802b1aba09041ab8627064223bc19e86970d3a1a8c9ac87e08057008c040824122ba23bc19e81a7075235740a586090c1a163406f802b043a192c0fa8133034e23bc08c81f50d2e1a8c1d48231119e1a5c351807a8463192c0d3904b046205fc141827b01b6480c58342318d2e1a8c29985391f5213fa03dc5330a723ea403d421d8bf6052a06fc023010209040a588ef067a04646ae8cc70db20c8415280cf01be038c99789c283eb2bc40958ae7247a2bca0a5c08111de1a7412080231aba1ab40a581f505be31bc96d88cd043a183c04384e307ee111a10ec08104821ab40a588ef0d3a07d4637833d0d421a5c10e851504610bce3188c62846318a49b882a5058a09e42f5421d8c521a8c9588651058907d60a5808100464dec0408241054e069c1d4802302d20d1c0fa8427010e419c58585fd05e507d60a580810232044c011824122ba069c1d48411193e0874833813b0c1e23bc19e86970d3a1a8c08c82411aba05a435683470bae08c40fa8fbc84630ccc1188327076108c636c80cf01c64c3c2d641f5854e0c2c4a182a51dee3fc4022820d04621d6c2bb91490e2607d44ba8fdd04ee3a9a199c2cb064f28dc7c589988643251c162414b81020464011824111de1a5c351814b06360ccc91488cf050909ae8338b0a829702040a588ef0d3a069c37d82de843b2bc4095821d26a1052e011808104824574477833d054e069c1d48d5d02d20d1c83383211616052c213808704d60bce3b0864b1f863ac401f80770e2615dc1188d5f041a3f841e88ff884d7008c0d383a9010209048ae906711de0cf46ae8321161617f40a5c411074a327a09dc54f0abe315a040c13b0c12180409d8081034e0ea40118d5d0d5a052c40d8c6f09d2188446686d1018a419c22d8ae916164744172414b834e008c6ae88e102760c9c3058c9f082202fc1d4906705e62c2c2a78ef704d6153c70c86ad06a63ef4351832b0d2e3c440a58ff1055a21fc54443278bf204ee01181a71aba04ec83383270c0609246878b0b06a62334195893b114235c4421432781020c9c41e8334867f21442e785cb17820fbc2d88c58866b069c12843278bf6069c011906701022c2c2fe833511c2419c5858c9f064e089c4288fab0b02417a193c35906a6044c195836b029504ee01181a70752357405f813b0c0609241a9833d20ce0a8c58585f30c961d8477f8ff91f860ab486e8a848277020441e813a85ef2e7464e8bdd23ea325a09dc1a702760bce5789067066904ee011808111c2069c09d82510b1a1834135c22710a2173c83c8bfa84a3419c3b08b0b21ba0cfa10ecb0b0a8a04aa09dc02311c2069c2fd85fd20ce2c2c64f854f1eb60d641a981130656370c0a5412ba4020e3c1c98aea8103087430481a7043a183430185fb04a22bc41358081043a180c1288a75034e2bc40118d5d0c1a04ec2fd864b075204ac11b90e90056209426789a10a7e412c2cd857b18d904ae1d486ad06b20d4c089812b0d461a7434b833d07923c4441284cf0cb62684636853f1001094610e80231aba069c306813b0bf6192c1d4825115ce3a4c17b822705e50bde70a86ad06b20d4c1938fc302561a8c34b833d07923c44849911d1ff109460118d5d0102069c10e860d027617ec1288227046e24bc0158af31a960bda128c35906a6044c095832b067a0f24128836b87de370a135cc0f1ae63042128c25108a2291c8b18c26827708743018081034e0ea4208813b044e43a430485fb09ea192c1b5826b14ea20944d08a5f23da1334749904684d709ac179c851178109ae2e5892f0b6628746438bfb213a30e209dc21d0c06020420881a70752008c356835906a604ec351869d06561a5c05f8f110c1213d42fd864b06d60f0c1358a75104a133c7df90431df63fd41568a6884d713d4179826b07164a4c5fd82511ae2495c5bf43c38c963a4c1938fc31ff20ab477f438b85e614fc135c7ef173609ac77b8873206a21f42398c3885e73f0477e8ff705e640da1b5cae715e20e2c579426b8e722e6c4398c30843b09ac10e8249034e419c5858335044e182c49785fd067f419c3b08be31e422d1a19acb9d1682326c19a836a84d708741238249046e089c0d380810046327c8338b0b067e09ac015c3c9140e00ac46a426b84d60f0c7318c4f1652311c7d68b84867f069c040821d044e092464f906716160cfc20388311935101e2a783bb925e351c650433f8bf2069c10e8249193e02041238237044e0ea401190671616237415183bb067e0d5409583c9190209aa19fcb0b06560cfc24b814a8777104427a9059206a3fd49c0854f0abe299a1d2c4f52716410c81a854f1ce108761d2860b00460d641a9813b074a08740d383a920ce2c2c1dd88dc843b021c87280b70bfa0a140c480cf04390eee1a9833d054617f43b0864b1f863fe477f82ad257d0e961a9833d0656008c1ac813b0256044c0d380810752101c3008c9f074a2c2c151814b07760f24135836b26a2294c59c853f07322e621ddc411017e157c7de8ef7206e0eec7f8455f87d60fbc61b454f87da0fbc614440786a60cf4195802306b204ec0958081034e0ea48338b0b0a9e2374151855f080e0f242f98d0f04d61d8432588d51ff215ce42182911141) (q (ReplayFast.packedGroup 6 0x1b0c19d86ad043a271c3d98def04e609c44d5837706e10876011833b1bde0dca08cc02320ce069c1ab821d0c1a4304089840713a2008c8608119046e271a10ec50700460cec10e86030ade1b4c2da88bf07be274210ec02306ae069c98d833b20ce1ab486081131d46090430783a3043a0f94193848b0b62125409d448b974628848638c768277307c5f88feb180501c609d807087770eec120445b85ee116c245449590f230cc5008b7925be30b2249c82f187d122e2e6867f0b62148462e445b925e34aa228c4cf099627f2214d1b315ca469a203c81f0fea22844649355121d0f964c289551336252c76189b0843b293c4f98bb9043a3f8a1f1c997130d0f86751802287a300fc71543c9a4720dba1e1c4d321aa29e21d2cae509290e8e36186f520622744905860b22061b048f780c487171b2c7c489e486d71b0c0d390b7263e058425391371b7614f21aec6cb1f1248aa1acc44308d10d5e09f90c086ab43040114351938e008a19fc5b10bc50cf635986c8866b0f34538408380b6020a193c1ff03f2285a16fd2e91601091e1ae821d03fe285a120cc9b186e325c7f58c70847f141c01290c319ad08764c2835d13e504de14391b682330fe486140ad99ae1042040c9bd0c6226fa03ec07d129500ae29183328047020430581a7004600ac356808120ce20f458583a90ff21bd4056862118de206c2748921018a0b9498c845b1b262ba2056c1a7005620f40568249193e008c8338b0b15ee0ea4208813b2011020e04181ce815b30940114081805620f40408334810702ec06690d68103008c0408355025e0d4c12382370be600ac41e81a70bfa0a04041802f012a232a041c3a91632419c58582e4810300ac35f86a31a0e008c57d933880f7038c7ae402b80460464015807b034e0ea401186ad0c1618242fc8601193e02040419067047e188409b83e707b6087406287af093202b416f8241242621cc5428ca107322d1a16fc281240e206209bc02b004600d404181a700f6182c1519067010218043048c9f0bf20ea435688c7043a0b7c19383ef1c321ebc8198999026e177c13d8fdc864f318431e8c5c85bf40e47fc83ef066508fe011802b0106069c03d860b20ce02043008609193e17e41d486ad047e0f6c20880c5241e1ebc1408241166e325c31e8c9a848340fc82384311d6108fe83388c7043a153c118c873026f21f465040838bf2020a040c1a70c1209aa015c02b004600d403d8241265604dc0d383a904620fdc1fe808100f600ac0118231026e0fdc11f83dd07ce173c11382de84630c9c015807b026e069c83383a90462109c3068761207e11bc19e90411b961564582433d88be2c12199cc61254a2e12040ca75104a0204267865b0c622f6499d8b3c84a33b1476c4231804601ec09b823f0462094448086bb25f908c6011807b026e00ac11f83270796069c1d483e108be154c35d823113323a4c758903f207229c48234231806608c2193c137034e419c585860306660f9c1934333834e008c8338b0b0c1a2b9c3018af1026e231c09583ef064d0906120935c864f2bc44398af2826f069c011807b20ce17ec58585fd193e0ea409b83dd004200cc017903b14fa09d490341378b7e3f942fe8021006600bc2a9899904f640ea015c1a720ce01ec1d4802b0c1a17f433c402b80f6008c09b823f0c063d0c011807b026e08fc30184f50056069c463825106a6089c140899f15ce0cca128c6a307c908fe0d3906707522c2c3078761047e4b242a8904a826f17ec2df81370be610441938275241d00ae128860d09ea01ec12885fb0c06008c1ed88c707c211240d383a9067e00ac19e899880570ea4749802b0102441481c83f117dd0cfe01181a715ce267c19ec28105bd0cce19f808084a30f6c1f1807b0666069c2fe82508667069c8338b0b075213d409b8761207e411c81c8429135d0c9e0108033005e40ea16fc359240e1402118c0230502481c27e80cd214643d209bc4f5034e327c35f85eb04f6267a08cc89b2631020e1208e890c1649ea03dc1a7075201ec08c80c50106188409b421d973a2d041d18a7e8107020c0d383a902320314011807b0df636a4325821d09263b9c011889b26320f7453e421d8046226c8fb9318823301ec08c8609004601ec08c86ad043a240434e8662843b008c0d3807b01364c6483383db118e2c2c08c860b0c420ea42a88e27026f19946d441198046026c98c906708be00cc3259261026e17ec0d383a916161bec08c8da8826f435c24541198d3a0b94140835280f701ec304808300f5036e06780d10ca501ee011807b240e04dc140818a80f70d440d38023075201ec0628119034e2bdc356860b0cce18042a88411193e267c10e84fd06b20d4c06780cd025e1a8c34b92a102ce036a099c2e90651046608c85fd0c9504660d3802315ee154427a8119026627bc27e4133834e0ea413584fe80f701ec30480838bf6192a03dc02300f6481c09b809b26320f6c25e81a7043a020c3058132810713dc041818a80f71ab446284bd0046026c98c933902960d4c1ed81a700f61afc3258667043b147c64f81f58502267a0a5c021006a026c28b89c080f70f841ed807b0d761b447a24133a41a17f432940db81b6199c27a41198752136206dc1a7133e364c141827b0502480c06d8edb145d037e5fb92d31ce1) (ReplayFast.packedGroup 6 0xe3c1b6883e9087486417c8fde8cf719ec879483f9442147c57e8be28a3f2e8c28f8ca30c0220fa28fc6570a3d20fe28f8ca1107e31743058c9710fe306a41fc83f0a3f147c6c78b46907f147c41f86f7063e188c69388451f0e21444218c8a90a31aac83e80c520a249240c748459086478c64548438a3e2d1c41f839d0d72349c8798c76907f2a1428f8b4719420e645d1451f90862a145d1851f107e18ac56e832f0696044c0e4818d1dda3282421cba30a3e20fc3158add065e0c5c8a583c1031a0e241c1483f906620fc3448ba2907f044c86092c319ae317228fc51f1746008c3448adc8a3f008c56e811319ae147a10ac64b1fdd00be19d89c7042a1b0c01748399d0e1862419c02315b91c8e35484ed0daa1a92158c02312c90a262b58f5684531c8c255809314961dac1008229051245841584831a3360292417c4b7227120968928966903f02444a6481d85063a942ef82791d21206e8338b4a900f00dc3f891cc83bf03e42ae81de9003419c08e47f99876379461f419f833e28b2364d0610d911fae19c906718410ce63f58b6b0ff2264c0918aaf107a302c344812106722ff23f5c83d18161fe44c98bb303fe1fac1dc47f990022c4c6c88bb310ae1fe46e048018fd6215c8658c190ff242f23f5c6031826200458983931766048c5578a5910022c4c1c987ea90032dac1c790bf17651fe62bc86f1181615ec9ba8c008fdf143c2994339a5c60ce45d947eb87124adc5d947e99a9a306a0fdc11b03f6431a1b1c6b906c5093e5da838f16d908f6127823d006d1f9610b8a508fc3306c31e8c1e8fbb01ac04984a9221d1f6e1688e308fa3040c3a183d88f671b6424e4787980a07fc5d7469f8d3e073a3bcc5390a76143c851450d93e207ec9b98bd28107340c294846d0a1a020a3b4cfcd1d32402c0c390148eb7085401182528e5b21f442883e7044e474a383c63122321bb42ae90268c5f18bc06e47059e7236c237ac22d0de91c061d480c48deb008c54746cd92aa0a444bf46cb8b023db2363c52f0a62426a160cecb0582420a360c4a108e24a3200ec01d2371119657284648d67033c482469fa3f64a0a33ccabb226519de0818dd48ca712e43294665a59a2552331c4bf0bd51946018801d04a518ce7e884af1fb115ce2b9893a8b9732d490f82c68aef16342bb84688b8712ec2c745bf91e626fa2dec62726d511464fb84511429163631385bd047a13b22bbc69f12ba19da26cd09b09b1142e361850a8abf0a1c8224269881209a22a7c54f12a9154e37c86e70dd215e41c485ab0782130c6cc454f9336053408e80bd261a252a291c8d109311486511812518c1147e62e81251441067e53681251391035693880d701aa034c04d809710ae1b4c0cf90fe8a2f21f498486168a2b0654564450b86864962280cde512f513fe572846a885313c421444fd8286459c23144f18286479a26ec3170175102e01288a50816050c2364133899e449206dc0db0265051e0a38c9121ee308226cc2230641134e43e85cf10e625941168a80894f09b4816449780ba094a24ac341266d05b6846816c891b026404a82c689171a74347906a805f492c914836e8037006c017841724bd116e42889648853472c46d4407858a48a414243e580aa105a1efc0b519e20f7c0e543e1a38a12342478e8d20f90f7e082916c87ab49844948f0111e104d63488c74816704d4059438b8716390a1b6c36d0d110f260ca88ea878b021c18b82c50bfa42ea1e1c087077f03bc27c43bb8a5216d4234928502910096285802484ef47bc07083a904da492441f827703250e960118786874706cc4af438b885a38d21bfc63125950dde2248b4286e318d419b40f3a5a21072042c4f1010a03ca1b5c8d124610d766bb832686af1a7c7aa846286ab141c8ef8351881e0ffc282432799ae2a1c28391df02910bde0b0818484e73d4418b8b25251642ca138c317031d09a69858f5524ed092e25783d4849303b4165423f87121eb211bcfc513a10876380897483eb0b4c1da8778834f1bd449041198e8604620a0c02d005e170a097c9a9089a266a08cd09b13b1016602c8b6680db044c006ccf7001900ae6428a1b03fa2f72011c023067600ac13686bf06de069c253802b06761ab40d386bf04da0dbc816816523de467c0b1806c8107073c04181c88057046410e81a7005620f444d9319004200d485a86bb0c12180c35680230676271c441860d0db21b4c13a83a51ba20dbc78392392121046601581a70d5a08740fa8023067618ac8608ea3138e1b0c0a0812f046e0464310823f113647cc6dd860b04820dfc6e889d315ca0e9429c8f07093613740b2921c847f00ac31089c70676069c27486f50785087601181f506a20efc01186c3043907d601189c704ea008c4e382370d8600ac19d81a706de129c11f4119834e419c1a882270492092c17b402b8232008c19d8ea3138e089c01586090d7a20f43068f4309ea09d41b7838903ea2f044288c131d02303a120c27307920222015c023263604644e390e9046e089c86081131d463dc4315833b20ce069c356802b0c16116a015c07108220eec1c5855100563fea10ec2750439046608c8023067609041aa83e104e24694132826906d509c619d86ad268a0d72120c0230d860464368833b0d5a10a41aa411980460f1401183e10232)))) (q (q (ReplayFast.packedGroup 6 0xe4473f82951ab23da40d98a1f1e99097e0f98fd501ce03a47488fcb1f220ed40eb825f1fad17962cc817d2446445a0a5c83303e63f547eb879b1d221a6c76e80e91f963e442cc817d09ae1e0c0a591171f9a1c5c1da81d72535135e2518fd082971a6c76e84d71f9e016c7eb879b1d223e440be81f31faa16640748fcb029620cc6da8db70f06445c975871b0cae19643088fdb09a21e342378d690bc91e0e26b8fcf1f221e6c748814b03e63f540648db51b6e00f401f8f2b1f663f440cd8f4d0a6214bc3e844d79fae1e6c748869b1dba3e440be84d68d371a6c7c846c789423f4a34dc79b1d2200ec7eb814b106607cc7ea8599222e05f438987170e361c7c2ec86111cfe3da43638fcf0d3611bc23987828d3720cc0f98fd5019a248c05284d11e56128434d46c78f363a447eb803b1066445c38d86110e261c7c0f98fd50b32052c06684770f7a1b0449186c68f373f440738edd1fae052c0f98fd510a23f3c3cd846f08e64a047e9479b83e63f542518f911fae052c419888b0f461e848d6926b0e3e1e6c2f3c0e71dba3e444918f2b019a02942f381b3036e1564437c1ab1ed121467c880e71dba07cc7ea8477111621163d191ad10f51ed67b48783a53e3f4a2f3c0cd124602946d086c689af039c7488fd11066010403b871103e63f541e8d13b18e5052e0f98fd51fb2052c2c98fd682973f647e883d11dba3e44046806b03e63f54252883301a2052c4e2879f09a211bc23984771fa644c47e7414b8bce07cc7ea84a510661e0c74880ed1f960b3c7e4814b0f461e848d6871f09ae21a47e944d783e63f5426b80a726de3eca26bc46f08ee4bec1ed8fce829720cc0f98fd501a236d426884d708de11cc32b814b1fa51e0e0ec81f31faa129441980d10f061e8c3da84d108de11cc23b8fd31f9e47646c04783807620cc8c488508bcf3f6c2f38fcb01da3e44035883303e63f543c1863b0e2a1e8c3228833235a108a3c1ce9100763e4404681f31faa20cc4e2871110a1179e046806b03e63f5441982d50cb22f947c843d19fa23f642f38fd301ce3a440f98fd51fb220cc3c183d11f9d1e0e25280410f050f467e983d31f2207640748fcb00d607cc7ea84a510660f447e48911254d0f4602d8fd301ce07cc7ea884507a21d6e15d85d30eb50f4674883d11f6521161e981f31faa12944198df28bcf03a47e581f31faa129441985e70e221c6c89d861110de13447d883cb08de4bec7ed45e79f2207640748fcb00d607cc7ea84a5106603446da884509a2135c7d8846f0cae3f6c0a58fc9254e21e48d6886e8297231497d864f0bce052a43ccf9101ce3a44419800710a121be41981f31faa129420e48459f2201ac0f98fd5094a20cc3d1879f235a211472589c4908b03a47e580d105aa0b3c7ed8fc9108a119c01a92b0908b039c74881f31faa1224422486d836e3da2428d1171fad211697f8fce906707cc3ddcfd50e473f5c383c42f1fa11b1e795869b85ae3f4a33ac1bb0cea1f3a0f9c0eb01de3b74748869b12ea03bc74881f304d23f5a1ebcd511ed10bbe3ad8fc884d310cc7e841f38e261c7c0778e911f2203ac76e80f11f96033c0f98f2b0376114c52582550d8e3eca0f9cfd70e261c7c388913b03e63f6c0778e9101d63b7401d8f9101e23f2c06683d71fa209a421f8fcf11023f6416b80a3032e095415382ee85af06cc0db8f69020a0b5a134c1f31fb6130c333826885df3ecc1778fc887af3f4c1eb8fd08d3703bc7488f910d2b05f47eb41f39fae1a547e780f11f960b540778e9100ca03ac76e803b011a3e4421c91170e2207cc7ec84b303b21b3a0f9c0f101de03ac76e8f910d2a3f3c748803b0872445c0f987130e3e3f2c067869b1ed206dc12a80a30d8f3f241538b768d371c4c38f87110d2a3f3c0788fcb05aa03bc748806501d63b7401d808d1f221a6c7bf86cf1f9a07547a6810b0d8e11d47e9856b115d1b1e94c80a48d3712c47e841f38e321dec389871f23123f2c16a8e9100ca3ecc22980a7032e0abc7958475036606dc1808fd31ed207cc0828b1b1aaa12cc7ec469581e23f2c16a80ef1d2201940758edd007602347c88db51b6e3f442588fd70866445c38887130e3244ec7bf86cf0e3e1dec7e681d903a607547ec8f691e9a1a547d98197055e1eea34ac10b01de032434a89e30d860d9c36389d28d2b042c06485310a5e10741e583d88b1b3e44748935b02ee1dd479545178b66145a286c5fb1895122e15080e323fd07360e682871e71117635e836e87ab0dd417483d486eb23049b787d484ef14344a44271871e1c1a134c65b0fd507760eb81dd1ec509763f88374826b189c34d86910d321a7436885f30c0209143258723026a03144b88211059504d634e869104e247bc1d4827723f101a631386a9016a01a4835906d091604d434c8e8d048a1c8a034c83304ba1b4c67889db020a025c05a86a904d208f41fe806924ea2b94789810e84d3276c04b88c104d21174141858c88bb2304171825d0da61aa42878d9c84bb276c04b86951066091446082e3108a068c12e845d1cd90976478825d0a4d21164ed8097048a230414182690b1b22bc01181890b1920fe122936a801f09e400745bd9e2643622c6c0b507be16342de451f8a3e2e8a3d6cd31044e0edc3d682f9050e49e2419c24502dd147e419851f17c6) (q (ReplayFast.packedGroup 6 0x18c0b681b306c63d340428e911f2207643e0436382aa15e429d416d800e018c0b6882d01d90ce603180f320ca21b44a2416d851a3f3c031810302d90a367c883e7000e018c1468f4d088e0216081805102fe0212146c007051a3a4417dc08703aa3f5c7ea806301e6008c0a69283036604143db899d1ed10a360aa8fd51fae166403180f300e638340c487170bb24d2c0d980ec83b7428463940a9800211bc23b932f1db9001e0898063000e3f5c0118aa50aa20d2c484832b234a2ce2003c0a90d8a3f5c0038fcf01e6000442b86ef21223f5421a81db1d22383438b85db040a155a0edc8570dde3f5c0038fcf015200048488fd5086a0ce43798f910b3217ec1418bad180e3f2c1da8e8081531b1400080a91d220144044815b82fe14ea054cfd91fae001c7e780f3008210e47c885951a7e445a003cfd11fae02a4748815b08de076c7ea8f91094610cc44587a3235a462420e8007222d076e079848f09063b7417d8fd282b73f44219806301e6000493683db1fa60bec4348edd0f262bb40e285d91f2206cc7b4885503a63f643db92251fa902a67eb81db1fa2017c03180f3000202240bf8f9100463d3429d81d502a206cc054926d244a0f6c7ea8fd3085e1edc8a888688153017c03181db004605440d981d51fae3f44079846f01523f5444591b10f6d02a602f806303b6008c0a8846f03aa3f5c7e881130002123c24190911dba3f4c3048aa5015224240ad40a989520f4c0d9873f22ea49ac38f87dd08aa02a4166828d054e0a847e441db9fa2018c0798109020604148558f4d1ed211bc0ed850b0eda1d1c8ba86110eaa3f5c29d85390af21aec59c8f9111163f542478edd036e3704100419b9d26192c7ed416d80464bba031cfd11fae018c7ea83d10a0e3f5c0318fd5085e05b40008f4d0a721b0c0cd8e9100a202247c8813f0b3225b45538b0f073e0cb41b1419b83363e421e8c2051fae018c7ea842f02da1464079898b0aaa05fc2ed8db91d2105b62138fd700c63f5428c80f30002141c7e8816d1742274440c83d082db018c7e88893084e3f5c7ea851901e600049978edd02da3f3c22183d19d2236e42ed8555040b16647c8416d98e6011c23b816c80c7274421f80631b6a36dc10240639fa227447eb80f3091e120c76e8fd300c60cd40bcc17f02b9018e2418fd30952123c0318edd1f2201ac7eb846f0a3200047a683d107ae10cc0bc43d79f223d34079812d0272062414082831f663f2c05387210e3a45d47bf876d07ae3f321e8c3d301e601fc4348dcb1fb21e4c2ac84b70b1e427c0f5876d1ed10cd674882fb88660f4c2548df3252103ce0798f9084fb05340a4810908d108163d784f483e711cc66d417990323a420bbc43b1fad03ce079833482970f443c2410d88ee17a2079c6951d2205a4000810d021620647eb817901e63caa086c10d1e5605e47eb410d8d2a3a440b4800100a2040c0118089250604342978358821b05a434a8e9100020144044802302064a0c0a48fd9021a057420092271faa169c2cb88670efa3f3416f83c109ba072a086c10302d21a5474880f38046274494140ed80460532064c47309a10216011814e80030324066814b0d2e3e440008edd01ce3a4407981b3010a05a40bb858d1e560cec02b8678810b000476e80e71d2201940748fcb010a3f647c881d903e63f542cb80ed094a052c41980cd24ba1c4438b871b0bb2184408782070e2a3da417e874081e7000476e80e91f96039c74880851fb23e440ec81f31faa129441982050eaa17648c48df51f9203cc51f92ad00ee3f3c7d980390eb503ce0a580011dba039c74880e91f9607cc7ea80851fb212947c881d9040a17646fa8fc9044203cc08680cd019e05a40bb858d1e560cec02b829f01560522102c0011dba03cc0748fcb01ce02147ec8f9103b207cc7ea8597029603341028203076a05a47e683670b1900060428fd91f2207cc7ea8597094a20cc04684d709a21e843cf87a50e3e17642ad8205014a0004022803b138a3ecc748827d1f960bec054455b8ab63cac7c880ed019a06cc0db886e89af07cc7ea847709ae3f3a2adc1f31faa02147ec8f910b2e12944198043037617947e784d7233a029226bc0ed03e63f54068846f08e636047e940ed810a052c35185590ab603b40d9814b019a27a2076cf9103e63f540428fd9094a052c066859703b203b47e684d71e9a15fc31c8759040605cc7eb45e588ee46743de40ed810a3f640f98fd50bca08141da8fcb01da3a4442a8fd68bcb02147ec81f31faa20cc3ac86110e2a1b9432b89ef1fb5135e08681d906ce059c2bf81690c721d6410140f383e63f540428fd91f22165c0738f4d26b64d2c3aa918901e50e467e980931efd097e6398fd0810b097c0428fd0866b3f5c0b98f4c810b02147e780e71dba011c0f98fd508ee31cc3c7926b0e3e179a12fc0851f9e07cc7ea8e91066a3f42042c1f31faa135c04240f39d2220cc92e4085810a052c34b86a30a72052c1b390e2810b3e447e683911d2203b402a83c11fae0e4474880ed1f960ed416981d704be3b74046814b106607cc7ea80cd01921664042816902f205cc7958f4d0eea3f443f8806b079603ca042c08d225e22c445180850fbd0e460eb825f1dba023441981f31faa019401d8fd70b3205f42f291170e221c5c8af86cf0bb2) (ReplayFast.packedGroup 6 0xa9c98083910ea102a60018f2b01e607bc0f58f4d1f223da40da934a80e738345ef86c08007000c7e8404780460522003c041222d000e001804713a1000e00180731dba001c17d8f4c800f05540618001000601cc76e90fd0c52011c7e7800701e636d46db853b0b02162447a90831ed2076c7ea40738006001c2c880f300e63d3429d85810b1206ac7c880c91ed101ce061800701523f542718047013a468c7eb8fcf0856000c0798e3300e63a447e984a91482175c0cd40c381fa3f4c25480c281fb0004001932f1dba001c2c880f300e63d3406186331f22032495e8f688193267473f40739fae011c7e7842b000603cc7198e9125221c4489d88811fb2213c03940c39fae011c7e7842b000e1644079888506261e4a054cfd7008e3f3c2158003000e164425180a9108a1342023cfd7000603cc7e880c31faa1dfc76e80c91fa60cd407e8fd101923f4c254800301863f543bf8edd000e164407981791e9a3e4402381b713ca14ec2c4886e81fb3f440648fd30952000c0618fd50efe3b74046806b00be3f5c003859101e636d46db84331d2205e40ae828105063d340118f911f663f2c0ea8045055e07d441d8fcd036e3da472881e903560f5c654858308de1ebc1e140c981863f547e88fd70002032474884330002030c7ea80c91d220f6c24180030efe3b7407992910e2e176c07e8519087e49b207ecfd7000e1644079855481930f6c2419077088249b485386011559030e7e88fd7000603cc00084a3085e032406187a30f3e462407e8fd301da3b749488e91010a3d347c881d502d903b6244932e81873f447eb842f000e164407980ed1d22030c76e84e1252103b67e880c902723f5c00180ed1f22222c237808724d904e6001802321a503f67eb842f241103267e88fd7085e128c00180070b22000406483db004a3f4c57681f31db9032628c8fd11fae10bc25184c3000e164407985550f521b8c89d87a310d23f4c2d385811eae11bc26840c380061dfc7ea8001265e3f5c00385910876009a001c00700063b7407980c31f9e03247ea8f91038a3da40e985910366080c3aa91ad04bd03260618fcf00063b747c881c51ed2074c00381b30b2203cc0648e910082080c3aa918900ee10e47eb40c980063b7402b8007000236d46db8fd10192138c24880892106056a064c0c31f9e3f5c0018edd1f2207147b481d300ae06cc00380011b6a36dc05d8cab0b2203cc00082030eaa46b44408fd9096e111427c40c380063b747c881c51ed2074c0d98007000236d46db80c3091e1d7465580c91d2211040bc8fd709f23d3425b80fd0f323f62064cfd10b2203cc10187550bb246240648fb3255a10cc7eb40c98eba123c6da8db71d6a0aec1608fcb1f9218cc6fa40c380063b747c881c51ed2074c0d980070b2203cc10187552312030c748938924b9030e7ea8fd10946000c76e8f91038a3da40e980070b2203cc0d982030eaa1b8c7eb842f008e3d3404285190aa9009e23784890d8e1342001c007036616440138fcf00063a447c880c31faa05dc079929107a21c5c7ec85d90fb1030e0618f691f22000c74880071fae025c0d9859101e600047e8843325221c4c38b871f0bb2080c42a81d71fb23f3425b8a9d098e3f2412a8fca8187027478f40039f22000c7ea8007004e3f3c0008fd7036616440798fd1085e128c0238f4d02fe2062023c1d5269605b43a840039fa2009c7e781791e9a06cc07980070b2211047c8934b0ea61c7c3aa91750ea20754033815d027200045a6808d1b6e0564001883b014a0a9c237926d08220f6c7358fd309f212a407184b90d9e0ca4018cfdb05aa3f2a013cfd707ce009c7a6803100e6011c74840739ed2001c2c880f308724a4438b85d91cfe3e42018c0271e9a0f9c0d98f911fa210ac1e6803108de11dc23a8fd51fa6011c7488e651fb215ac8b5404793a20212018c04701e6018c2f48e910a320212013c007169a06cc0188793004e3f42018c1b3000e164407985d926963e42013c3cd0856011c2c880f310f6108420e88691faa175c06184b11fa63f6c7c8883b054e19ac7e582ab0caa3f22003c0f3000e109c06482051f9e0a3401381b3006211bc2428edd008e018c2228e9080c726e4948403181920a3425a800109f603246da8db70f5d009e14680c90002009c242932e804f001c03180271d22021c0764027840a3f3c00380c91fa2109c76e80f325221c4489d8fd711023f6438c877b0e261c7c039828d096a018c00080311f66054427d846f1b5e029c9c18fcb004e07bc01181890299054632b86730cce3f2c7ed82d5237500c600380c901e60a3425a80630002017421380230c0a182c0a884fb006211bc12982a71b5d0bee081802325e10b5e16680e4851b3f4c1028fcf0192001c21384451fae3f44748804110d248d438d91171f210816064843f000d03267ea8fd7040a001c0318f910192021417d8f4c82db44ec8af841d00260562064cfd51f2205b47ec828d1f9e017c003842701e63a441cf84011dba0ce494883d103121c6c0f7861105ae3f4c25080c8880303cc000932f08de12247e984a10f850e7e7488fd51f2205b47ec828d1f9e001c21381b307a20e7c76e43d181e600ec94887130e2e1c7c2ec80a51a6e39fc23787b4873f06cc7488fd71faa07147b4836383a61f020b6cfd71faa))) (q (ReplayFast.packedGroup 6 0x445c9758fcf0e221c6c32c805b232218447e580270176354c02c82a71f923ecc106829880670a0c0098edd1fb23f543918fd100d6013c00080950fae3f6c0048fd301263f2c904830480431c3c7bf87728027000c79581bb0025002e6559254801302b476e8033009e3f5c0018f2b00023f4400480b908de12142448fd500163f3a004c0211fb23f5c7e880031e5600247b480f9015a3b7407981b3018e01bc7e740338042018c7ec4021804202b476e84891f9e12147ea846f1fae000c795800b1fa10086019802122a500ce0198fcf015a3b7400080b903663e440018f2b1fae00247b480f901e61e4436f81d3222a3f5409c81ef019100ce056806f1db9002e0a5859c801300247ec800b036600ca005c0ad1dba00247ec8f910ad612ec6c28fcf01fa3f547eb800b08de28ac21a80031e56146c02583cb07e63f443c487a31115002e0568edd1fae03f47ea80091fb23e442cc856b097636147e7843500063cac28d80f31eae0f2c99f8fd0801303f47ea80ad1dba3f5c22480031e5603cc2c980771f2207640a882030eaa1d443ac91750c222b547a681e700123f3c24487070e2a01d423340098b2603cc0ec82030eb218443aa86df0ea2026c22480031e56000421a93470e2a0024005807505ae271203bc0ad1dba112407e8fd500ee3f5c2c984a500063cac07981b3146e11bc2448fcf0a3610d426892950f4503f60568edd000212d424280fd0366212207ec0ad1dba03f47ec8485096a3f5c7c8846702a316540018f2b01e60f2c1ed8fcf1fa2146c215933e81fb15ac96740ad9fae000c795809d00863e440dd80ad00263f6407e8f690ad641dc7e7851b02a23d3483185911aad05460e7884e81fb3e440568fd900063cac0dd80131fae03e40e980c903de04e436f934701fa3f3c3a99077228a236209cc75502a100ce2b58d5500664262056c44900ee000c7958fd701e607640dd85950026080c09c87551f9e46b4056412985063f2a03bc0631fa501d689d8fd3097a3f447ed86350845018e7eb80631faa164c748843b01e6000c795803d09c201da031cfd700063cac748803d01e6000425a807500c613dc21380770e2244ec21f8fd71f9e02b64408fd080c7000c795803d01e611bc24284831dba3f3c21c812900c501d62c88fd700063cac748803d01e601d438b85db015a348c7e740ad815a0004708412780063cac01e80f3096a3f4c6a08fd0815b3a440568fb301e6000432b867309d2199c7e58fdb05aa1d1438c877b23760c0c76e82a71af902b62e98003087e02b40018f2b08de123c76e8127025306ec7c8412780063cac01e80f31a59043620887a725f1030605284271f660abc7e5801300063cac02180f30ce60a0c27a8e9108de34b2052cfb3055e3f2c04e8fdb0026000c21f86730fd6073c31889f8802703047e580a51d220434009806101e6174c9c4870b054e0aac17740c184fe004a052c2810027004c7d980031e56029407c8f69012e3f5402180f300020a0c7e582af032e3f5c7c887250b3220ec39e877b018207647e683031fb21f5c0ce401382da3a440018f2b014a004c0868fd5008603cc03a87110e2644ec38f8d371fa605dc6d98fd0814b04347ea80031e56010c04e80f31fae066c1ed8707014a3a4403192910e1611bc38982a7222604a40938519068e056c9c181911caa10620c8d0670c0618140c5899482b7174c0c840a59faa04347eb819b0e0e000c795804301e60294237815b02521cec30a92811fb2164c2aa415b833604341ed80a508de015428c8443082502967ea810d0336000c795804301e6029439086df025214640ad419b9fae3f54383819a833b19647ed419b80063cac0218fd51fa619247e8410d9faa3f3c0868179886a3f5a086cfd51f9e03cc0018f2b1fae1ef439086df0a361e44009810c82b7110c0ad4177884e00049c48673155905b67488fb301e615a47e5406f8006335c001816d00b612241ed806e82db335c68c415b9a323b741ed8fd100063cac02a841308de3f5c7c889232422222a0acc42f1fad05568ba87ce80cf07540018f2b01ee019c0dd8043012603cc00087cf0cea1cfc8ba909f0b221c7c8898755124604a4093846f08ea14647e780550882104c91283cb1fb208a42ba40fd80063cac0da80f901e63f5c07e87911d2204e47e7415180063cac07c81d30e9a06742ac800113da05447ed8fd720ee3f3c0018f2b01f203cc3c8873522763f442588da682a303cc17482f51f9617747e6413987b60154220875681fb000c79581d326923f540bd8fcf20ee3f442ac84330f8903260e980031e5603e47a680c91d221d240bd874d1f9e06742ac90768193000c0c28f4d1e5603e4079815d1f9e1e443dc8734818f22048b4879081330324334915f00d63f2c0018f2b01e6000436782cd05aa0b3c7ed8fc901321f5c7ec80fd1fa60f4c09c80c7056e078c7a640c7818e000407e8fd301321f5c7ec80031e56054457689df1dba3da42ae8cf882a3000407e8fd301321f5c7ec80031e5606cc0a88f6901f215740ce415181321f5c672876482733f4c00080990fae3f642378d351ed2277c1ba82a081fb02643eb83db097a4bec3f18e7d24c103260008091011a024c0478fc91dba3f4c7b482ed07b6122414481e913da339479e40c380063cac07980010e7a0ed40fa8edd040e) (q (ReplayFast.packedGroup 6 0x447c28683b30026004462640138c12447a008cbbb23ea2dea005cc4b189a0044532800b223d0046011811f1579002e62586350d6e3bbc95b40098692116a003cb0b1f2d00060008f90800712fc924400181e6000400381d900163f5400985971dba00447e7800308de2bb40d9820300861d52001c033000e002c7ea859700123f4c25581d90126000c79580f3004e1e5c0d981b51ed200247e980070956076404980031e5603cc50f880b1e99009e0138f4d0062010e0058fd51fa205640048fd307a646b40058db31fa900c600580131dba00447e7805b012a001c7ea859703b215e40048fd300063cac07980010eaa1e8c1018207212a06cc0da82fd016e3da47e582b9057e042c781836b1b56149a013c00b00263b740088fcf000e3f542cb81d901e6009c7e5803122ea1d5410182070366350c16c83b68063000c3e78f2a804f000c795800700163f542cb80091fa612ac01384d502aa1e8a013c0031e5603dc003800b1faa165c0ec80f305fa081c3aa91750f7d004600580131dba001c7ea859700123f4c25581d901e611c40398e9102f20f9c26887a50bb2080c0d993648017002c7e780031e563f5c28d802708da00440038fd70b2a2fd441e8308804f00247e9800b1f9e001c0018f2b0a360f3c079842700fe3f42005c0031e56010c7a687cf213e1c5c00592a91d21002e0218f4d00063cac3e791750eaa002c079804b26961644013842700123f4c00080671dba123c3ae84f509ee0c6c25c80308097001c0218f4d00063cac07b80091fa612ac0ec809301e63452021c00b00863a440258f69012e079c7eb806500123f4c00384ab03b2024c07980010b2a049c16b879680973a440018f2b00123f4c42f80068087002c0048fd3000e12ac0018f2b1fae165402181df1ed1010e04b8fd1000e3f5c2ca800b00123f4c25581d9012603cc000806b05020a0c7d98fcb01861e5c7e682d5056e3f6a013cfd70016001c0ec80f30b2a080c6db87530e3e010c6da848f00063cac00381d9001616540138e9108821d74153875100123f4c25580f305061ebc7e584f503ea3f3404c8fd08087000c795800703b2002c2ca80271d2205740c28edd124611bc02181c7012e079c14080031e56292c0058fb3014a114c4948fca8087110402a800310120434301906713f5009e01e9117231e0a52005c0031e5606cc0dd877f1db9001e0048fd3000e12a47e84007804e1eec0038fdb1fae009c1348e9100163f340eb8fd900123f4c04980030002010c7e7815d030a07bc7118fd11f920b6403587310ef60a041418fb30e523f2a021cfd70022009e0038fdb00163f340eb8fd71fb200247e9809300063cac00080431d2200f488b804b0e261c5c16982d90e3e17647e58e23004e02a40f58edd0b323da415c8fd5036a05ec3ae8fce8087002c7e6803300860b4c09440439fb2001c7ed84bf00163f340eb80091fa6024c0018f2b000243b439886cf0e3e1dec3a880271dba02540278043036606d405b8f69054e07ac07282e903623f2a021c1d700123f4c04986cf0ea203cc2ee8128804f075c0018f2b01e606ec0098a4b0bba08041538fcb076619aa003c00b1f9a075c7eb80091fa6024c0018f2b01e618b417080271dba010c0dd800700963f4403583d3235e2bd440e87510bba3f2a025c06500b1001e7eb800704d23a42003c0271dba000c79581bb000e3f3c0058fcd05c218b40eb80091fa6024c0798fd100d643b43cb871f0b220a040608a4a804f001c7e78fd9000236d46db8027084e1c8c7ea84b70eba123c025402780163f3417081d71fae00247e9809300063cac0138e9100ca00f402cd157222d009e0038fcf00163f341708fd71fb200046da8db71fa201ac0138fd5096e1d74247844100974c3c84184f6804f075c0048fd3012603cc0008599232a1e5c30881b3004e2bb2003c007006701ac7e840079fae001c008c42b1fa1001e7eb800b1f9a00247e9809303ae0b840038e91079e000c795851b009603cc88790ed15ea1b7c3c486470ea20fcc23784751dba013c51b925503660a9c2ee87911f9600446a982991f91001e032843922ae001a005cfd71fb200247e980031e5600040f88033096e1f8c7e480591f9e012c28d83cf00163a440328439000e1c4438991890cd217541f984751dba02543eb8fdb103e11640e981d50ab23da44578f4c8017000c7958fd700b23f3c28d8fd900123f4c079800100163f6c40187d71dba025c23a8e3901f23da2005c0031e5601647e7804b1fb207c40008033096e1f8c7e480091fa60b6c00584c7012e02547b481c704663b743e484751c41002e0048fd31f92184c7e780031e5600046da8db71f9611141408fb3041a332c3a587711dba0404256846f09ee002c27c40599fb200cc02c8e91088207c400084b70fc63f2414082831f663f2c03191e51fb5018e10680091fa6000c79580010c261d9c3a5865704263b7202ccfd704d2000c795803d1fb207c40008033096e1f8c7e48fd7222e1c4c38f80591dba06ec0518255270609fc7e540598e26444c388919100063cac01e81f1000212dc3f18fc900123f4c07980950eba1dfc3eb882f098e0a9c0d98fdb0ac60b347e582990536332c008878080673f5c7ec80091fa6000c79580f300023f5400985991dba02543eb8fdb00663a4401e80730876) (ReplayFast.packedGroup 6 0x1a92001c16302da27441fc850709e2335c098803704ca1b0c283853902c605b44e8850709e20fe4001816504ba487c1ac828482db335c28385b502d9000e66b800302c600240b780ab117e05044e393170186087c4e88443062e0a12001c16f02c6224c36185070da211a488180c50a66000c108818e82df17f40b1ccd702de02ac0b186290a0e002436a86ab19d644fa0b7c0ab02c600c4311860e82c7058c3618d7482c7103405580090d86141c355816313a2017c0d581930e86105401b822302de05b6011800e8197088c16440ab950e002409a88bf0b76189c122840d24761412018cd7700621b4c2b7403180121b0c35589d10e8622fc66b85070b6a008c00781311b2215bc0ce889b0db20864111821f04ba0b1434982e702ca0eb2007d23b029100264e88009150e0d041a18179012a00dc1fc8d771b260fec34e835106761b0c283800f063602ac0188b1f0a6614e47d4836903b502ae1a18179150e0d0446886a10d8602ac89a91768173147c9098b8700ed02ae28381bb039200245438341068605e404a803707f6141c05c86c3214614ca007ca87068635dc19d80cb150e0d040bc80950d56003c0b28e00801f05e46bb833b0a0e003c0188528801f06cc0048a8706820d0c0bc8095006e0fe41fd84f51aee364c34e835106761b0c28385330a720da40ee8315057e39b43f5816d097e38ec0078f811f4a40ac1b18ea480132a1c1a0834302f2025401b83f91aee364c1fd869d06a20cec35086c30a0e1aac8b28a311aea14cc1dd83690b0e32ac055883d0fda13e418a80f70c1e17ac1748009050905e619d850702f2459451888d706b905e63618507150e0d041a181d5006e14e41b481cd0676071c1fc8d7703a61a74355817903ba022406782810761077627a81db862a0a1407b8009844e00220bcc6c30a0e2a1c1a0834303aa00dc29c836706d205940e6833b038e0fe427a85331aee074c46883e700020d0c36183191cda0c2c044849f0b1605b425f8f59062a05e486b8e93238203dc0ee8ea51d2a173a0eac1d306760d041a181c7150e45c48f4889b0195074e1a08627107d07361a0830f048a0d04187862306760d0c0e3869d0d86141c35592ed1406182418d83f9058e3674914924b25620a04359904d02f20c54833824e838f141c449862900b64b749b587fb258a12320ddc343262633bc86b41ab9b260924044419d806e226c0a4407d848e01f20cdcfff20160ed47cd41979a3e348436e41919a6201720c2c287070d060e2898c5282f719b437440bb8176284a0bcc0750ed105de011810482eb073c236809d228d05b606b8d290cc50576283894e82b73a3c0ba8f4a82b301841d2415182423de202ec1550d76056c031805d0af215ec3f7897680bb05644be81550bf61402006c409001a3d3c02e815082b720f40aa41598c120556833897e82a309f42364129825226420a5c24d138d04e62bd86ec82534e3409486f30bf618244c787eb0d6e3cca094d38d02521adc1d54129930204a43f586310dd20e3c4b9412f8c121faa094c6092719049e09a8b7c82030e4c83f8101077102b637880ac821f075c2ee410d8da216f2085c4050aed04168338ae281fb07a4087405380a60902060c42712a101b607b860300da419c3008b6d0fd617cc28f87e90d6e47d42a98bb480db18043f5906716da307c197863101fa27ec73b834b17fe01b406040fd8c021fac8338c1f0c622db432d814700d217cc52d93350a3d03e657e8bb481ef03dc30480f9175e419c6c88c1481f303f458887eb01f2042a07ec0fd0209042e7028c0e820b008c5b2838f15520cbc1d9834b0772044c3c382f7131904061968f211b82344485684b303b2131207cd06701f103f6833883d182903e62fd8c1481ef419c60a40f3966a0e4c5e840c9819203e44b280f301ee2b2c2d9863101ba21f4314837f156503e63048ad081e703cc07c8ad112ca2b3407b8acb233228a207cd0670bf62b4a07bd0670c062b4a079d0670c122b4a064d06715a5031e882865b08e21722061c507085103062f984f5028e44a2031d06700c502ee092800a80c72e6430690671732180c03140b7927a20dc678406380c6419c5cc406380462a545c98063016e28f411685fb125e2e5205bc6f31225018e2fd8b9516c62e4c05b806300462d5405d8609172e2e5431a9109147a18a435e86a7111e141c2b78cd71aee0c9c012923b0da6102c05a83d91ad60b2205dc5fb017502de91e800a80c702dc5cc8b6316e218245cb84cb224a018a05bcb6316e202dc5c940bb8c062e4c3068b63172a008c54a8aef10e60f9c1f7800b211e11b205bc3ed13a902b637982de80c717ec5ca402780c628d2009c0b712b602b44b380bb12c2133c00980268177009c35d8027015a1bc42fd888312ae258c4b390af1c0a256205bc60d004d02b6056860912d1004e32b8825002502b62fc81828153184c4b240a5825e26f2051c9a9188e151c601409980462ac203fcb0b00e901de31e896480eb404480584331d3101ce4cd9289129501be521838f149d019e35485b880c71bd45a0405b804a453202cc6310a2d015e39b82c6809f0474760404b9b261a7a021c6a9134900ce1c493108063015c08281c50291009e8338968802717ec4b14011816a07340b7400ba23e00445dd86090bf6180c0058c488023))))) (q (q (q (ReplayFast.packedGroup 6 0x22c76788af02f614ea045c17b020e02bc0c780fd011a024467a808b028645fc1ea41438122023455a8cf502d903f60578ab5011a024467a81070d4e050c91083a901fa1f5435e84fe828702bc0bd8142831f041c78a818f196a05040bd80af011e0234769418f820e3c4a0bdc0af02f607ac0e5417b820e02bc2e1808d01263bc20b7c08d01223b820a1c08d01223bac77486e51dc5041e0118107015e18a43688e370286068c2e5808b012602341ea818f02f63be40b78f0a82f71b4471b8107015e050c2b6845f02f5063e0478091112a2e1c4b2417b81161b4471b8143034a1a9c35d8a030e19050e047808d01223b3c7648adb1d2e3b5476686e50dc2050c0b7c631031e230a0a1c895242e22f2083c6d11c6e02bc047808d012205ec0a1816f1d923a5c0838ecc82df1b4471b817b028602bc049808d0122068c0b78ee5196a3be4083c10716c2063e1c7889882f7023c0488887170e008c42541639166050e047809119e6018a057c093012202bc3778163016a050a0bcc08f012233ca08cc08f012204620b7cd570ada1f320b6c8af0d4e1aec6f8853d08ca03846de4163922a186c48c4143820e023c0488b610233230c6798898820f024c04888de815f1a9c08380af0db9039e08c810701cd05067898f4121ad041e049808d01221b44429814119ea041c682414190a6448436880b50276492c15280c501c6270209dc85321f6024c0488d391bae358c9438dde82331bc4049808d0122039c429828b19ea375c88592870b55039e01180e6821b18243018924820f3d04086407f80fe20f404a40e788fa3c92061cb5b1256180442c893e80ff030c03f8d91121a023c0498cbe819717bc15a40c39b22247a03fc07f012902e62fa82b4815f008c23e40958046218472d889e80ff008c23e86d111a501f61a78d3112fe04845c2407ba0ce01c203ac6ab0aa2382a02bc63502f500c60368ab0804b00c42d380310006009486f80471462419c3008cd7000e141c7c580b91e1a01ec28f807f027500c601280030c0215e48338b0b0dd61ae43768031169100964e880571462009473e8d2f00f9009602b8a310c5227440238025157e120c8f085a6804b000c023805719ae01d40618589004a02541d48e1d0b0e02bc4e8848f0e0218a48338b0b0c1e032c6e2926f20223a6421d900e81971afc5438cd70a0e1aac0838cad1cda039a061c05713a2123c2d3407580061c0402b86290d56126484189d1008e000c29a85a91c9a1b4c0de80570c52011c28386ab00b6183c35f909b0195018687380c880af335c023800300ae2744852806120ce01f403a8e1c80f701ec8e78b5109f21f8c68e918c80eb0ea4585807480fb000c3808ce080eb402c03a9011085e02e48074061808e335c003850700fa01840619067005602246b3851e818723f40bf83150bf213d2044ca01177207f46194061a0ce30344fd81fd1769015e66b8057008e42944e8405780ae3b5c0238f9d00c23e7c23980891f3610bc7d040619f36011c0308d7b19ae011c0018ce11f4202e474584331c3902e6972817f01de4ccc27c406189ea1aac0304089a0ce2fc2030cd7b0f5d015e0038a37008e000c66b932f1f16033402b87751baa0c54094405799ae001c7c58113146e011c001813f062a419c58a89091561001e28385290186011c85880570a0e13f40448061000602e483383a916163a648088007025226f44df843b224d001e1d48b0b20223a640be80068173030c2838469008e02e40a2806100061aac08c872707fe174208cc50700ae13f4098800306ca00dc234804713b609cc3d340c38a0e011c858805709fa022405c806100061aac0a08ce120ce030c1d48b0b20223a6421d87af201d039e00185070d561afc6fb8345042e46f2061c129176a30343e58b148113022407381ca817342c400185070d22253a030d0b10006141c35d929680af42c400185071e92015c35d853880af335c0a281c50262050c04b90b1008e000c28386ab00c21afc69480571b16064c6fb8345042e088c38682c90c4e39644e840578006335c0e2806100ae419c1d480b9161637ea05cc09719ae050c0988d290d7e05140e280030a0e1aac6fb8345042e481202bc3c122aa015a030c061012e011c05c82390c1d02e603080470c1e335c0308131028642c40018f49012e011c31390df07fe08f40d590671baa147c4df899b06e204a2030c31b19ae188c0e2813100c20b1c061800316ea046437786d316ea050c0988097006e05140c686ab20ce0a1c8d492b11616468405c901482332e2c08680c48187349c37b831f1a3501f6833807c8157145454b40478bfa011a030d2370595001e1d48006808f419c023860d13a20f9c11840478c1a274420280230006141c19e91b515b100c63188ba91dea2d2a016cb41190a31c4004cfad1739000e28380ab000635dc016889313a201841fc80090da214a423580c50bfa008c11a800f0186246c61a400980061aac00480ab005a274436185070bfa0462016c0ab006200b402380530c1e050637b89a280a71b4c48940478d56141c36180090156000c0168d77008e046445f909b0282421446d404780a6064a016c003048600b4136850a805b00b40048d771cea335c44d8046805b000c1408192800735dc05580090d86141c355816f000600b404a8141245e) (ReplayFast.packedGroup 6 0x2444c2800d00ba0cbc31086f7137a16cc027907121e242244aa8227063e2302027c9bd0046004c01a8091130a003402e832f12960d344aa8d311a4e0c7c11389a9030a0782006c9bd0046004c4df8081001a26dc810865b10fa44144aa84c301f900360408035137a1fd4204800d00d20d5c66986cd21d217cc10a400d806a008c0064035804603ac03989bf0046004c027805d065e26f44aa8091130a00d42248d710712031430f866500f901ce02789bd0d9a01740118013170e0634822851f039245cc081810911f9013e0488985006a013c03480a51ea20a1c05f404f809e02d401a844913ea0f9c2cf404f803e013c4df89b7054e024401a89a7137a008c009899b0b7e02941f88073017f055401a844900461c1400940738b6606cc309805d05261734240822f0e56197a027c9b70122261418f80350892269c4de8f8f133602d4460930513e900d60278287137a01cc4df8601006901ce0278287137a2bfc8228093136d013e0488985009e269c00f8073044e2b8405f89b7062e0784161899b0b7e02747db40bf812226147a8804e80e7013c03980911ea22612039c091130a013c4db8317137a269c01180131c82266c1a787d50239013e4de86cd137a008c06c86650c3a16dc049403595fe26da00fc02301c6030c0738107014a00d44aa8073021604740a6854f009e033c06880bf01d2270400f8f2f1e520a7c1548f2c821700d44aa80c3020e0294073894b046e266a01ac0c3020e02944d4899b01ce252c0718091130a1fd4086810b136e00d431189bf008e1ce40944035a55606bc02e819505d6359451b846b006a498a085c6270216010c6ec869906f625740d5410d81ce008c075c013023a1a240aa40e7818602444c286f901ce03ac4a0872f12aa46ac086850908c2008c0098955137a02444c287f500ba0cbc6b8838903320f1a086c023002626f48b9818d1dda0172075c0c3133626f40488985135203ac4d3850318ce41ba075c0c3014a039c30089bf133627441f384050e6604a2073c0eb23aa03ac0488985137a008c00987f501ce14242308585021a063402e8eed12aa0c345618f30821b374c073c0c31336029407381cb013a11fa073c18d018602944d48091130a1be407340eb81d6044c4db80c31336269c1f8810d01222614061802301d63cdc2c089e51f0a3392086cedf135103ae4de80c3133607240c680eb000e269c08390691351041e04886cb130903ae0e4818d137a008c00989551dda0552061c0e301222614011801301860e344aa810701d626da083c091130a038c06186f90d520a5c312869907c213b2061c1550186008c344801281fb11241f381ac81d7222402e40e3844e036601181910025032e30089b7133617e428f860b1ace04a2061c0230226335c08e40b982260042057c6291e390256882913d0dcd02460488154812717cc28f40918046004c0488afd129502461c7802306da004a047cab9139e0284516408d82b605cc0be8e8280ff419c03f408b829a1aac951407f8046022c03f80c3011e02341bc81c08117030c049808b01222c7441a40918116024c04888410c120252048c08b0126025493888230bf6381415a408b811602540468091173e11ec086408b804602543048b9f10b501fe045807f011e0234402884b171a22a2049c0d9012602bc07180b90016023c04681c10226159c29440b9997a23ea049c0950de202bc049809101d6394c06580b881d7023c049890701cf476c2b240b98126024430d8e530172238a071c0d90116205404a86f1015e022c408808f01261e542b7880c81b302bc045808f0126036465f881081b32c74057807f011e024c65f88ac815f025405780d90c1224da06cc0af0186025403f80d90232038c2ff8b1d0126024457f88b681c7023c04880e319e622cc45c884a81c7211c45c806281b3024c0488e5b01b22bfc44840d9815e396c3008898815f02bc0618b1d00fe023c0498091110e22f488c8aff170e0e740a088b70296212a057c0930122186c05740c3811601fc04780910ffe33cc40240af812a343448a408b811624e4061808b80fe039c04580d9015e023c049808d1de23dec0e290c101f9022e06c86bd015e022c049809101c60e247f3821b1f3a0dbc1da8221249a4002071c08f01263dec049809101c63cfc7f340e38126403206cc0af0116024c04680910e020ea407180eb104e21941c98ff31df2041c44c82ff200e0b8c06c410781260244377839b11222bfc44a40eb82f2038e04780ea815f023c05780e301d7221c8f5886a81c7038c2bc80af01d6370443240af8116008c07e80af104e396c41040fd910e396c42540af811602bc10d80e31aae15e4047860901d6226417f83b7071211747ba8221249902be0718d57015d038e04880fd01c63fb2075d2170d6e041a071c0fd01c602440b681c5027603ac0a181630282430423e88bb057a05ba075c0e302da071407e817b075203aa0bdc13b0122430423e88bb057a058c0b7cf931fd105b607e816e82870e4c920414190d60e3c43240eb81223e540758ff50b2e058a07ec0e301161a9c14581410ada1aec78840e3811603f415082a301c600d46b040eb896a0af424280eb0c0e13da083c5fb056903f604780911ee6022c55a808f01224c0c7b781630b2e3d82057c091011e3daa045c107015e)) (q (ReplayFast.packedGroup 6 0x11bc00986d7078e029c06b802b1afe360c67684850fee361a06bce171c3633ec24287f71c3d00ae0be86a90d4e1aac35681d7076a06c41308207021e06cc2a0802b045a2a82061c6a700261aa4307846f084e01040658ccd196633246688cb725ee0b4c0eb80d700d60f34653848519aa12a43ee802101b2030c8d6878924d6107c1fa919908a9022602080cb0d521a9c307842701e203ac66286a70d52183c21384c300f21c643bd808901eb36946cf8d6f03ae1c3c0be81090cb5022600986d7078e35e435486a70c1e109c03c87190ef61c5c2ec8df902fa1aa435386ab05a6075c1da8261040e043c0a681b30b22150407a802b0112171c40940eb9b5a33747128e431b1a0b4c0eb807901d61c6425884a90ef6397c72787290c9e376a07ace1719fe09840d881b3054e1e2a078c0131bc5032e0658ccd009a32da06bc6a70d52183c21380a70e42462456f8cc480931aa4353843f0c1d01060208dfd198a10fc0088dff0866382a020c041198a09d40008e130d521a2c34386a70f5637fc21381868083004c13a86870d1e1aac3568de3198a00046ff8041085a0f3400880790bfa1c443898e0b22762204707878d06de37e406b864f1b9a115c107835f01ea34f40f7816702d2012472281b304c235e206bccc50fee380a065c041007e368a03acba90c622e9a009c01305063312009c01300ea05846bc86a71c1605f4052d067001901d603a80130d0e1a3c1b94075802609b4097401384f20a0c09785fd0022004c06b80e1026e032a009c01300ea0d940cc4075825e17f4008828301ee004c069841b25b2032a009c12f0bf204e4353801300ea03c44eb80a480eb04bc2fe80110506032a009c155025e04e40b181f103da07a413f85fd050605ac35386ad00ea34f46cd8cc51af2356c2c88171007e168c0098571036a24220b5c15f04ad058e18583ae82ab04e483386a7161637e209cc13902ca04bc34784a6827303dc097868f0d4e09b42fe91a5027223dc03a41398d521aac36d80f1026e035c00d84f8826f1a2c34389290bd504be83386a701ee192c093c7611c2503e631e80f881f7324c3188c9481f318d464c40f7850603da042c085009103de66286730c1602a670380a90021032e66280c79c0e02a62188dfe814b09ac6fc406d8c5202d422f83f70935015e1c7857b0ac243cc09c867d01520e02008c011014a17bc05285c50046015c0368aaa814b03dc00886090fd6029402b80c702aa45f452b8f1d182d0296008802300ae17ec5554057814a175c09b87eb1d26015c14391b70195015e02b85d71d261fac06380110c0603dc4978fa30cb9032e5d891f516d1015e07c80f702da20ac0b180570022039c30487eb025e18d432e8e810c6e049c1cb91070195039e35b85b10d0a3c844848393248e0ee407d86450c8605ac073416d81ee047c0b1c0570046289c0088609221a1faa02bc01102c61bcc35b860900ae1faa074c6350d6e1ba432d86e703ca0cfc32e82dd01d1058e52280f901ee008c08f8a98825f16c431a86b70bc212bc6f240c780221b540b18e370fd6189c097802312ca18c43148aa3018e03da0b1c0a5025e008c54c8a91144e0e3c09b8d450fd504be0b1816d014a05e4008812f02da05ec00885fb14ae47d451c417ba21208b4698863116d105e68be8a4482db1b540088e370c521fac0b6817917de30242fd8e3b265105e62d9816d00221b5471b87eb0c5218c40bc8beb220a17ec5f6905d1ada15ec6e5417980221b5471b87eb02df18c4063c5b3018d05b641e801082c703e407b41558bf6004209bc609002103e63018010814b36440084099814a0322008d067002100c61c7836c8023026401889fb00222db4127836c80632db407c80118022048c018401182462ac4008917d14b5004660f801113f604dc3f5812315622db478b8bff0c624b040018b1480232db409b87eb02462ac40088a5b02aa307c0abd335012505560ab8a5a8023307c0918ab1065e04dc3f58155069634c4089822700220564003807082b317cc7a8855f0a3d05560918ab116da1be460f80331226296a019c32f006635c209bc15514b6008c09b8ab082ab008c0aa8ab082af222407b41558c0203dc1168eb2826f307c5b686231a62089c18d85f9058a147c3f08136829b0abc180414b8a420d2a08cc5450231050e6988ba6828349a44e7413b973a08b454b412985060f0208ec54b0a7e311a087c11d021e17ec5df410fa0ce2f140879182824f1adc31a85b1125e1f6c2f1410f821e2f0c31a8127107a0472093c10f02022f0a08ed0671789043e2fc8bbf0c121f1c5e240e383ae0b4c08785d901c5010e09a80428233152c005410d8d56426c0ac849708c50406147800a80ff01fc080402180fe0082085c07f0495042603f915a820f01fc4e240fd80fe2f92075c07f114d03a603f8ddc81cf01fc0ab40e380fe1daa06cc07f21d9032e03f8730802f01fc00b40c580fe1c0a061c07f21f101260248e0a80e313d4208814700e2406205fcdc903020032052d049156d00260048c84812329244a98a6e810314fc657407d8bf63102039c5fb1589013e73b8c468093012468f4035944a18c4511400d803e00d44df800d0b7e449c4de40358196003601a89bd0122261400686f7009e26dc2f6851f0b6e18f409386cd0c31013e0118013006a) (q (ReplayFast.packedGroup 6 0x7c0178045179900be5c8802f16620e7401c8c7d003e31ec032839914e5019600286f70c421b7405a8acf063e450c14082e4805f001401c8c7d0c42007c03286f70dba00bc53980b5063e450c5a7402f800a019401c8c7d18f61bdc31086dd17220a448108ac9005e373a032cb91179a007c022c04514e6210c0324045808a2e4201cc01f007231c4034807f07fa1894204840307ce31ec3188a730cae2e4414880890be6192c43b848b1bc1022600880050c62022483e8bcd071e35c433e86e880ff31ec318801f007231c40348a7300fe16bc4558b9080ff2e4401c8c710c4a13b4113807e8113311c63584cf023a04cc72e851d0cb6166c0ec863b021610f2024ce81012500e600f8039009101fe0118d31159101960118ac88073016463d401f81ae419c01c8a11003e2bf45c8404f8996004200fc02300ca419c5649271151a007c0448038803f419c011860915921804833801f0c1231c4508804f1aee311c0928f7900370fbc00d404fa0ce182401c8b31009e175c03f404f807218048338c711662039c28f40398072008c063401f809e419c032883d003d028e1f78010809f419c06c80a3009d036601c8bcd142207e49228b908147035c05180650072009406b906701e231c406c80eb023623b453940f181b203ac08d8e7b0072035c833860118fa03645e681f901d6046c0518f4f185a070c04e80a114e6189c63d82c906960a1c34083e881d7008c06b80ea8147035c01180a301d744ac56440a382d2036401183a301ae109c83380a31c52311a06cc0d72256284206bc83d00c90306073807e80cb03043048064818300e406090671799030689190671722008c060908b139503068338afd142101960608065171e00e45e5908b141d019601c802300ca031e5a989eb15360cbc3448e770226335c08740658182031c4f0838f20ce019450840c783fa031c065c3b9009e133c21240c783fa49148338b908183008c064803900c62f1c57e8a0881132b1c2fd8e05158902162fd8b2c80cb283431886e90d6e17ec505404f8c1a004201ccd9120ce00ec01c8023159228445c8832f0006013a01dc03b18fa2e4403280798c0231c2032ca73008b008c4448ac8807729cc0118ac9007631c463d85f30a3e4cd45c8403b845a34c45c84039804636448338ac91662011463890eb00720044023803a807300e48338d91008a31c40328c7b0c620cdc0578c2c80cb3644833804518e201260118ac922fa29ca01dd0671b22008c01d8ac8808b419c6c885f30a3e00e45988b91008318d4960403f8c0a00441b88092807b181400840399b2200e488d403b94222cc475c8c468073419c01d80391b2231c401e831f0c46364463d85f91b8e18f428f403d9b2243ba01dcd9120ce180463e4039804636448338ac8800b001434386ab0d1a021429c402b886a0042002c02b0c160012015c02b002233142198dfe8057337400886a90d5600e4208802a807300440158e430d521aac00e8011086211bc02480050d0e1a3472b84e90906123c7278d09007614e47d48559035236840d988308057365c1c5401b8c160042009c5fd0021001601c87190ef61c4400d802b01e200fc022800500260a1400885fd0112381c32c8e1300020b4403286a90d0e1a3c35586ad008235e41808107054e383c328878d1a6637e41b789e30e1234f201cc01b005603c401f8045000a004c14280110bfa022436b86ab0db61ab403c925d007200f40cb8677029d0226009816924ba4d7c38c877b044e022435386ad00020b4418080c1018e1f1c55040c78d521a9c364917d17b9030635380a9a0ce147a044c06500830bf417f87190ef61c447038d790cb2041c0d88e131c1e1e346fc40058026006c0228065007e0044078802b0d521a9c3568105050a17f470380011af20b4407e808902d2001402086b48113004c9af8e071af2022435386ab17d2043c4c18be10a924322053d06717d10226168806501fa0ed486286a70dae00340ff85ad19210016168925d0e321dec18380051b820962020c2a720ce32740208209202e0962022c0450036336436b86a70b5a3374659859920ce3242022c03f002203c400d8cd90bfa19643258ce2807f331400d80c68057006c70382750026331401586a90d4e183c2138de31b3600fc3258e1280831a9c3548c9d0d561b6c3569087090e37f424e84928057331400d802a807f00fc35386ad0cb2041416a86a90d5637a403c822d0e36327462a86110d6233a47d8402b8bfa02a200dc04100363314015843f0196109c03c8711227637fc5418dfc805700ac02285d720ce1a9c09340458bae1a1c346878d0a65006e01580410d521a9c008860f0bae011466e8a33196e33740098cc10d521aac36d8411091e11bc00d82cb194e022405384db09d61c8496b91c301ca13cc1788cba808b010400880d70182382a015c02b0bfa010400880d71c16004402080130d521aac0608cc119923344169806b085633342088483091e11bc66a8ca709520114157836103ae32ca060c01100261aa435386ab0db610e42198e2d1bd61044247846f05963404157821d02d2030206bccb71b4a10cc6d640c385e63182044c0110d56046493240498d0e1a34299402b8082012406584c30d521a9c307842701e203ac04484e3018601e438987170e321c7c2ec877b01ea) (ReplayFast.packedGroup 6 0x46dc05440bb817603220cbc3ed00210656273800881270cbc19680928327042c08c80331c5e046a0c8c18d0a59063e2648010830f18040044185801a434400440f78bf202a2006c023001a03dc5f38f1b12ca2bf478c40f7856200345f38f19071e03da0c1c5f3015100b6833802c8303419c96a40c3a0ce030a004d067001101d683380748277419c09d4141a0ce05020abd06702ad05668338158811f419c0474071a0ce01c201ad0670069018683380608157419c0554027a0ce009a037d06700dd05f6833819e82f7419c3fc4179a0ce15ca0bad067246505b683391c682d7419c7424169a0ce096a0a3d067028d058e833931482ab419c97a4151a0ce218a0a7d06710b905368338b5e8297419c5ea4143a0ce30a209cd06714c104de8338ab88267419c5dc412fa0ce30fa093d06711d104868338a24823b419c4e4411ba0ce2a8208cd067152d042e8338a8e8213419c5364107a0ce2a2a080d06714f503f68338a4e81f7419c5bc40f9a0ce290a07ad0671751024e8338af880fb419c5c24053a0ce2282024d0671139011e83389f2807b419c4f34033a0ce28b2014d067139d00668338c62801b419c00c801f174e0034511802918c200cc4078b48805300f402380288067419c01e8ba70032007c0068a23032a24ec85c85791e2e25944e39323218208ec6dd8866801b0ac48338019003e00f49168c8f1d7e00cc6528ba71f5a2d2434480b9022630f426681bf02ea4bcc17b800c8067239c01e4029a0ce00640248c8f00661bdc008801f007a014c4d1807d00523182024d22d007900ce8338ba70246259419780330092323c82d814a8093419c0198ba70032164407a4033a0ce32940088019007a48b46478ebf099e166c737800718c1006683380490032008c07c89648033419c5d3803d127600cc00c803d01722592019d067007a024c6528049245a323c6308ba7187a1334011896501f602742408fb70012181401940fb9e76073a024d067007a2e9c001879d169100f6833802312ca2a2401e8009045a050a01ed0670c02329401e8389009100f6988860120ce323c65285f30a3e04cc01e40f98a421a245d340f7a0ce0db45d340f5a0ce323c00f8ca50022133c51181951f5a2d240118965079207ec630800d16b204448408f7c81e3419c5a486311695037e8338a8b0c622a2201cc039020902fe8f8801e810703e407d40818a5a007a036c527003d01066f6801e80770204008403387d60042016c19f066648cc09285c10a4100260048101006500265ce80f100120034016810117ba01040788009001a321401d80f7003d0106004800d190a2e740808bdd01fa010401d8083267a224c008854d017d0106078800901ea0032016c8e5143500260208b41005a002400f8a1b173a03c40368f3b1a0501b60788b9d1e2e315a020cb9d01e20cbc03680411aee4cf40088c8502022f7406f80bfa2f632e464e406d80da286c6bb80be808347a45a08009003e041c28f860b173a010464e4107973a2d041ce8106805b04045ee803b0059041e28788171e19040607883b316062e741b68afd143503d650d811b01e903de2278100817f39dc62b406d8076008c56c8b9d16060db201dc023007602fc083403b80da008c01d406d925a0064678811301ed0066091806d003100ee56c8c370a1e2e7405f8c850126327418b83c122aa0e248ee803b031a02741bb852a81271bdc0494107973a321453f8ad9125a0cbc0418c9b1ae20e2448b83c114aa0662080c00718ad02fe1d9803397ba48b45ee802314fe2b6464d80331739020e0418b410d720e742c891eb1e4600b2041c0bf136e03f40808082817f18ac56c86890226073c92a8161017d040608981450d122b6207ecc570046310c56c40f795b203d63448b9c8127188c04940f180462b62075c525270900fe01f9096817334c43448227017100160028e5881cf00140c140d9800a136206bc005034d031e0029306812700144904091800a19ba042c0051c0101fe002934280fb00148354073800a20a2032c00524350176002907c808b0014867403f800a1d0a017c005210a0e9200fc02f1b22007c0178609179601945e48045002220f40998bc6803f008c00f403b83960e14163401f803e00bc039801f005e18245638e81003e0e3c54940398c62259200fc01f018200fa00fc02f0c1200bc306802f007200ec938805d18d200fc00f801121620204622405d807200ec01f807f00ba0bfc1a48227005e49c43068011010a02442e4867f00fa41cc632407d80fa00ba048c01f07ce0fb41f78c23127a298a042c63510e60fbc080407fa162007a02ec03900760edc1c482f702260d2c1958cce807700bc01d8609165d00ee017808500762cac01786350c1a0a3c008403b805e49cc30485fb0af22cbc6f28b2c807300e48be803e807300bc01d80392326017401d807f003e001c01f8039001604840a8834f07e2089c05b8c2a807301fc00f8007005e00e40488bf318890246621805c81131534008407f80760ecc0489245147501e61c787ac80bb007c018805c807f00fc00f8031171101962fd802e808b1834017403f8c0600ba01dc83d005d00e6304802fa0ce00ec0178c2d007231c400f804507e200fa022c03918e221f463d403f800e311a01cc60118fa00bc01f8c2c805f00e463e80791722)))) (q (q (ReplayFast.packedGroup 6 0x18044e88409081e016c1a98045216205fc00181bd020624741ff803707ce00bc01f8225242a0be417183290836051c330812f020e21c4090403f800a102420780452162287c0af817f000606f4081891d07fe00dc017826704c602a4072800d0fa6192c2db83a1007e031c298804101d61304261815b0836196c0dc40458006040c7a4877502920334022405b8c02141c4e88409081e000c0de810307fe00dc34e8697123a016c3ba90b100ee0014032841b010709ac2f980f080ef189c06c4065800a00bc4e88409028e056c00181bd081e0ffc081891d00b61dd485892b50be61f4c325819901ee3c3c1568fc680b71a5c34e8507019a03840f681e702be022c022c00710e9010e08d810b2316065a01fc00d0066046403b88aa805f17f4302850708d2001405483e702fa001666b86bb0006057441e86090bf600bc09685071742183435d8d91000600144e886290a721fec0af817f00b6215c11a8d6b0da638fc16482c5008a03b43bf8d1d02a6183435d85070a6624c407f803f203a056474e40058c1a04f401186030d76000c42b86d3000a274201fc011034a3a7a017c60d0226008c30186bb10ae182441e85fb0da627441f38043007e0cac01784d30106196c0c8804f185d010e02185070046180c35d88570da6043436c883d0c1204b430687fb0a72016c0bf80450509010e4e883e70d7617ec41e86090a0e008c6c8860d0c06000c2258d1d01b614cc7a384d315e2020c81f90470022412a017c4d306962b5a007c097013600ba001c00f0c06000a017c0d30085000e00789d10812101401786c30006017465c806502b6051c7f48e0902f20d52032d10104420a8a017ca8719ae48ec00790df0006003c6bb802302921804089802f13a2482c1ff806501221412032c6d50da62734032402f800635dc052802f0046070c02f811b019204140ff8089230d017e34480f900c605341de80f4805f1814007c02319ae27446bb800f1136061401786d3110500be66b818513a235dc00785070006017c09881c5038e3644361802f266218342fd864b010640bc0e483fb00b61fc4403826502ca3aec91c83ad05ce4d320e4c4f52056004481141c7a15216c42d98cd7030a044c00185fb12ca23b454041c5907a06120e1c1370d1203ea0e0c00d10fa00220dfc14709ea3bca0ddc889001106660cc80a8837304840538afd01e906ae0a79376833300343e991b68217042c1c9811a82c7008c08d4151801217cc30280a9009e449207bc10702c6196a078c0a90fa6437205ed04f20a615747c640af8046004a047c0f10fce1b9a02ece79004620f401686f905f20c9418b8323062203dc7b6805d0066041405780bd0052023c15981c1031a0544426837d0231054605e815103e220bc26f81aa815f008c0a88323015e07ac0cc405d907a0c5c02e802d0d1217cc00488ed01f103de37c85a501ed06d6051800881ef0c44011883d01ee06d43f98ce4836b008c41e80f70331024e049834a81ef00b4048c1510d12014a02ec0f7107a0c9432587d300ba189436a86f90c0a024202ece1500b906c66f2881a81ef20f418b832505f2008c05480f70012047c888810682fb21cc00440f7a2220412016c83d06f206c4011922d02fa00340ba802d0c020024273802300ee03da0bec1b50362049401e8379004648b40be800d005a4d3c0548889033d06d61bc81b1004648b408a90551cf20be403e81bb037206d20ddc1b100460de4916817d1dda00320dac17d005a0aca0d8cf6d022607240f5889b1cf206662c38198835f04140278136835704dc047804f1de5022e656808a82e315e4036415b880a4aea046c08d02b63d7c0b88ebc82eb00e40ba4197802600cc0cb81051a8a0e3c08c4197802606ac3008009035e023c09b84ef032e12042618eae835f004c01981ab035e041417f8d950b4d06be73e81ab835604620d6c0d500d906ae014908b019100462178010835310b400841a7886200420d2c4330021068e21b8010833b10e400841958a8e00420c8c4cf002105a6215801082b310ec008414f8a7e0042075c55908d503762ac90d6803f162c00f40d78b02007a06ac50f003d03163018158801f017c00740afa45a21d204ac3dd01d5015e6c880d4808736c42c740138026041408c80950c46003403b80a90086007c06b8013020a239c04a86410c7e046c1c782a7029e032492283b703ee0312021c013020a239c08d838f0086032433d80568087004c08288e70086002401281150bee21fc008409580260414473811b0086002404a801f023200341c786e9220a19f4376855d24a502560068013020a239c08d8043001204641c791050dd211240c840138086002432b80af001a00e400980a90d6e21cc06e809502d10646376867d0af206441c14013832a004a06ec62901b9065632b803900860024006910508920cdc43e9127026e0f9c26181ac826b17f405440af801a010c00f80090c62441422680af026d010e30081050be6010c00680a9026e04d43b180c90ffa279209acfeb003d02ae68c927c808701a4014800d0c0200e409a80430236065408c80ab071e3ed437441958086046c034810522c6042c29b8029014a4d9c08c41358c020414006813502b2046a09ac601026a0ecc37d829682eb05d4006819d001a05d42f98194833f17cc004419d8072) (q (ReplayFast.packedGroup 6 0x43c0fe801b0026043c9228b828037004c002810f03fa032a00cc6030009005e306800480273644002400f801e004c754819d2079004e0b481a91d59003e81b8ea7034a40ca006c19b02d2480a004c5fb0009001e30480058006008c00280170cae05d405780058026003c00380f90032005c03e800d062e031400480052302089c14382c303c2027407d801f1f6d003e0078005800e01f40028e730079003e003801900c6005c1a3813b0c0a003a003c32f000e0d2c0028013005a0602003c005068e001c4008688800f009400b800700360422012c007002e001478b811d00371a246988113045a337c004800f8322003a003c017000e18a400d8009004a17f4054862f0019009600480170cae064401d80c30cb5006e00b85f30c0a02a40c89124800f005c2c88657004a002400982a7002e0ecc0038143024e00ec0748134800f005c00484cd0cb6005c32b87d3018617f401d4005802e004c002922d000e018c029807d003601a431382451cc2007c058802726ee166c06a857900da02fc30280aa804f150c0a780a523d20f1200dc005000e01f4009922d00c6005c004801b01f6007c89280a90052166c2bc80270af611240d6402787e21bf200dc00500260c5c31480b522820f02003c00501720e9c0038005002648b418b801b010e4554203401b802e195c052890b0016030c9948142800f001400b8657002648b400d8009062e0a9c1d9800700f6051c330822b10fa0a7411f83c08037004c00b80c500190016009805d0036003c006802f004e005c32b801b02ae0012007c5f3001e005a017c027002e06cc03e80f900c601240a781910b42166c0d585790afa03540368449001a18c488c861b0cbe038c1549184804f181400d401f80c6133407d401b800e004c02e8009045a03e400b86570212040448580a5007647a401380df2581006602e8012802f005c65c8012802f05dc07a8019007e03d400d8017017205da00bc017001203d4011810502da34c200bc01b00d217cc05480170019006e0978019001a006c0048e41003e008c0b6401f803e006c009922d0bfa01c200fc12f001a006400d80091c82089c00980a90fa603c48db831707120a1c93f8b4e80370034009801b00823d4200dc183002f041c9a7829101e9004e00d8013002e05dc0b5868901e9005e00980170046011a00bc01b002600bc00b801f004600e200fc03700260e3c37685790046065a00bc00d003e18c4092834f00620e3c1ca80491cee3e0c08b833110721a040268617079e345c00b874f0ede33f433e8b8d03421b9a018c6e90cfa39da00fc00d007a00d41c7902704e24464376818d0892007a017c07d0046043c009905515fa0452009c023001a0114009802f026e00c407d402f805e00240b78042805f010c31880450066004c017813701f604e4197862723fa0a1c7bb865c805f18c4017865a808b004c021810f0266003431880450cb6453c261804f0296169c2f885790eed01167c78008806700cc00981330086058c0a68d31045a0542019c00d22b2010a009c023008a00cc05c80128067003402280430066016402d85b3033d016e02280430c6222aa02cc00d266a02a2019c00d0036037c021804501fa008c019827100de035488c844902e21bb2022c01b0086011407c807522120532022c0690012010c02c800c8087006c0bb801b014e00c407a40378046046200dc01b0c02070200dc0230036046c0a680370036016c07e810f00860114099405b8036008c08d805b0299011e08d810f008e3c5c0a6401b8046006c03e811500f2042402dc601037501161f8818680870f9c03484e50369006e300801b001100fe78b8120806f0554344402f8c0a013a014c5fd029d00962f98605028e003a00fc5790101003e89280a8800f0d240044005820e0644080400393a200141f381c119ae27442e9860121be00140078007007e044c017803713a200941ff801f0f6202a4021853513ba12dc32980d7077e352400687d3011a029409f8003026e00cc02d8028808701140214003800a000c2bc890903610116002803f022600bc00180230a7606bc2bc8909011d010e01f80050086019c0524043800a000c01f800f003e02a435b8007027e010c00281130006024a01bc005007e003c0018007005e13d40a3801f0152044c01186b70fa6192c030905700863ebc48485950361007e28388fc801f001402f80a513a200bc0918007007e044c032800f1be2007c51b81110089007e01f800500be0624052400f800a00fc02f80a50312001401f802f00be0294032814713a20f9c096813d001e14ec00285070af2007c47e800d08f205ea007c02f00ca27441ff853b001e00dc338812904f643345a887e3044901968e29333077e062202fc05d000a00bc0918007028e044c001806101123d940a04007800a42c405280070006003403280770c020514089805f032501de002802f0c0201940038003013e499c0a384f52162029401f80679ea640a40b98f9e80cb017400286010006020a02dc44d01423c2473381a51e0901160ad8147037e05047be81b71f3d00fe002805b13a210242078353008a42c4300803f0c4e0c84020c5f3050e066201fc00500b62744204840f0c02000c0de8103123a0ffc0178507007e034487191ff018e019c35787d3131209ac374403f800a) (ReplayFast.packedGroup 5 0x14cc8488f47019e03bc137818b050a1f9403f400d80060064288809507ca062a002c0430da6001c0088001004e4b6402080030032003425a84b7035a3c1c07380dd000a003c141805a800b001402680bc801b004400080071f76003400a401b80821de4848853a802b40247fe83b51f31004e009801100020024003802721c2000c00a801b003e32240a78c5a803f00440008007004e438400980150006006c1c98f9709ea0064011801f00162b0462a85951a22047c809822714d638fc848401f80260054003802700220004870801b0032008c0a780c90182320a00dc3932021005600180070032002459f8b45002a2c9a009c027000e00b4008800121c2000c0038025007a053c00990108023006400480070022000c00b8027003e006c015800b0072005401a403987260054599402b802e06440038011003e00ac009802c8057005c0c880070022007c001801907262cfc01d8b268037006c02c819107262d1200fc01f002200e200fc01700b9006e0178191007d004600b84c30032011436c923b00a20bdc00d800325c210440088055008e148a00dc05105ee000c00b8007008a015c26180230056011c02587b307c6012404c801f0d06006a028c0172476000c011805122da4a0c0154051a32e12540b0805300a20212015c05f0056056474d405fa036068c750401180223a840d3901e802305640088e9c80bb402c0089010809311440c7819113fd0016002814f0091016e0069008809b0124051804c8027004c5ae4005815a001202cc01301e5015e938800480a7015c002404f802609da026c01315e10126009812a808f41ec002404591060012021c8570009010635d8004807f004c5e8403d8026043a01cc013075100de0098bda806b004c5e7403380262a7a018c01317ad00be0098be0805b004c584402980262932012c01317a5008600d8a04802b028c4394001800a183400285fb000a40a480e81a502d23a7c80c828320060054301827b05022afc0008fb9204a008401287db005a403c17a82ed20563fa49b185df0dfd0096002901d2052069474f860302d2406402a8e0900460d6c00186bb00e646a420b4021802600bc1ad84a92052069474f82832006000416880251f3e00847a98903063a0ebc0f48f7c8043004c254820b05a201ac326900f005200843af865a805f004c81481a51d3e0a0c801800105a21f6c8e1802d201e1f740e883ac805b0b44014d1c30fba075c7cf4015800a40a40d28e9f0c120a0c779900305023ee413d8001041600543af9128804f20f40024025800a005c001883d2052007e0ca80890015006e002801b107a002a00dc0070026))) (q (ReplayFast.packedGroup 3 0x3224017801318b500560b080b30109003e0089125001e001402b8003000e0064008800109ea008c00a80131906028c43e8c8c802b00845608c55023e16c4535872d18bd004e00c8007000a015c00880010046053c7d081ff0026406c00d80a302c226d2009d23b000613d4247801b02c2013c8b681ce801f001402b8003000e004400084f50032008c01e9125004a00dc019814f0146047c7d0901b0052006c0b083df009d001600880190012004c0028003004e00f4892800d807e00ec0184005802200040038005004e4382002c0110002006400480070046000c020802700864b643698005003a4b8400d8167001a) (q (ReplayFast.packedGroup 2 0xf2000c013001e001402b80030032008c0038011000213d400480150192002c63f917d0146173c53b8f79044e02dc05d40158026000c004800700220054128865a802b003c0028057000e006400480450022000427a86d90ff6053c7d081fd03fe00ec4d98a19092a0052009c00f0006001402b8009000e) (ReplayFast.packedGroup 0 0x2e001402b80190012000c0078001001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37912 : (runProg 6 (evenMask 217) (s37912,get4 s37912 0) p37912).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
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
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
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
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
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
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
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
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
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
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h8 h28 h30 h46 h54 h58 h61 h63 h64 h80 h84 h92 h93 h94 h99 h107 h108 h110 h116 h117 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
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
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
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
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s37912 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4068 u93 93),(R (R Z7691 u28 28) u92 92),(R u1 Z3 1)⟩,⟨(R Z779 u8 8),Z5010,(R Z779 u8 8),(R Z779 u8 8)⟩,⟨Z1749,Z5684,Z1749,Z1749⟩,⟨(R u116 (R u84 Z2705 84) 116),(R (R (R Z6544 u28 28) u92 92) u99 99),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u84 Z183 84),Z4362,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5303 u117 117),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z5839 u117 117),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2946 57),Z6761,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4631,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1203 u8 8) u20 20),Z5436,(R (R Z1203 u8 8) u20 20),(R (R Z1203 u8 8) u20 20)⟩,⟨Z2083,(R Z6074 u99 99),Z2083,Z2083⟩,⟨Z3319,(R Z7009 u99 99),Z3319,Z3319⟩⟩,⟨⟨(R (R Z593 u80 80) u92 92),Z4826,(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R Z5547 u93 93) u117 117),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u107 Z2428 107),(R Z6320 u80 80),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3610,(R (R Z7361 u28 28) u92 92),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4191,(R (R (R Z7751 u28 28) u92 92) u99 99),(R u65 Z23 65)⟩,⟨(R u65 Z854 65),Z5049,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1789 u43 43),Z5705,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u126 Z2812 126),Z6580,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z267,(R Z4416 u93 93),Z267,Z267⟩,⟨(R (R Z1073 u93 93) u117 117),Z5350,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1981 7),(R Z5864 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2962 121),(R (R (R Z6844 u28 28) u92 92) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z456,Z4675,Z456,Z456⟩,⟨Z1224,Z5466,Z1224,Z1224⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R Z6132 u28 28) u92 92),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3375,(R (R (R Z7072 u28 28) u80 80) u92 92),Z3375,Z3375⟩⟩,⟨⟨Z625,Z4862,Z625,Z625⟩,⟨Z1574,(R Z5578 u93 93),Z1574,Z1574⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z6368,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,⟨Z3690,(R (R (R (R Z7449 u28 28) u80 80) u92 92) u108 108),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4243,Z7786,(R u1 Z39 1)⟩,⟨(R u84 Z901 84),(R (R Z5231 u93 93) u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1857,Z5763,Z1857,Z1857⟩,⟨(R u63 Z2840 63),(R Z6636 u99 99),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u7 Z314 7),Z4458,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1121,Z5379,Z1121,Z1121⟩,⟨(R Z2024 u99 99),Z5986,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u121 Z3059 121),(R (R Z6891 u28 28) u92 92),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z483,Z4739,Z483,Z483⟩,⟨(R u121 Z1276 121),Z5497,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2254,Z6200,Z2254,Z2254⟩,⟨Z3425,(R Z7167 u108 108),Z3425,Z3425⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z4923 u93 93),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R Z5613 u117 117),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨(R u121 Z2548 121),Z6428,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3854,(R Z7535 u108 108),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4307,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z943,Z5266,Z943,Z943⟩,⟨Z1908,(R Z5784 u117 117),Z1908,Z1908⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R Z6700 u108 108),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z331 71),Z4535,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1149 7),(R Z5413 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2064,Z6020,Z2064,Z2064⟩,⟨(R u63 Z3229 63),(R (R Z6972 u28 28) u92 92),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u107 Z529 107),Z4792,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1360,(R Z5524 u93 93),Z1360,Z1360⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6264,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3500,(R Z7295 u80 80),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z722 7),(R Z4971 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1703 65),Z5644,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2634 u52 52) u179 179),Z6492,(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩,⟨Z4002,Z7604,Z4002,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4076,(R (R Z7733 u28 28) u92 92),(R u1 Z9 1)⟩,⟨Z811,Z5029,Z811,Z811⟩,⟨Z1755,(R Z5689 u117 117),Z1755,Z1755⟩,⟨(R u116 (R u84 Z2710 84) 116),(R (R Z6552 u28 28) u92 92),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨Z189,(R Z4372 u93 93),Z189,Z189⟩,⟨Z1024,(R Z5308 u117 117),Z1024,Z1024⟩,⟨Z1957,Z5844,Z1957,Z1957⟩,⟨(R u121 Z2950 121),Z6776,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4636 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1208 u8 8) u20 20),Z5440,(R (R Z1208 u8 8) u20 20),(R (R Z1208 u8 8) u20 20)⟩,⟨(R u121 Z2115 121),(R Z6086 u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3323,(R Z7023 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R (R (R Z597 u80 80) u92 92) u108 108),Z4839,(R (R (R Z597 u80 80) u92 92) u108 108),(R (R (R Z597 u80 80) u92 92) u108 108)⟩,⟨Z1553,(R Z5560 u93 93),Z1553,Z1553⟩,⟨(R u107 Z2434 107),(R Z6328 u80 80),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3635,Z7369,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4200 u93 93),(R (R (R Z7759 u28 28) u92 92) u108 108),(R u65 Z27 65)⟩,⟨Z869,Z5201,Z869,Z869⟩,⟨Z1819,Z5715,Z1819,Z1819⟩,⟨(R u126 Z2818 126),Z6592,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z271 u8 8),Z4431,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1077,Z5357,Z1077,Z1077⟩,⟨(R u7 Z1990 7),Z5956,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6849 u99 99),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z462,Z4686,Z462,Z462⟩,⟨Z1232,Z5471,Z1232,Z1232⟩,⟨(R (R Z2185 u108 108) u110 110),(R Z6144 u99 99),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3382,Z7089,Z3382,Z3382⟩⟩,⟨⟨(R Z646 u93 93),Z4881,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5584 u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),Z6380,(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,⟨Z3725,(R (R Z7457 u80 80) u108 108),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4262,(R Z7791 u108 108),(R u1 Z43 1)⟩,⟨(R u84 Z905 84),Z5239,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1871,Z5768,Z1871,Z1871⟩,⟨Z2858,(R Z6650 u99 99),Z2858,Z2858⟩⟩,⟨⟨(R u71 Z318 71),Z4464,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1127 u94 94),Z5395,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2041,Z5994,Z2041,Z2041⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),Z6920,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z487,Z4748,Z487,Z487⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5504 u117 117),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2258,Z6216,Z2258,Z2258⟩,⟨Z3441,(R (R Z7198 u80 80) u108 108),Z3441,Z3441⟩⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),Z4935,(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R (R (R Z1658 u80 80) u92 92) u94 94),Z5627,(R (R (R Z1658 u80 80) u92 92) u94 94),(R (R (R Z1658 u80 80) u92 92) u94 94)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z6448,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,⟨Z3898,(R (R Z7568 u28 28) u92 92),Z3898,Z3898⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4318,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z948 84),Z5272,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1921 u117 117),Z5820,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u116 Z2911 116),Z6731,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u71 Z363 71),Z4545,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1165 71),(R Z5420 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2070,Z6036,Z2070,Z2070⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),Z6979,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z546,Z4797,Z546,Z546⟩,⟨Z1381,(R (R Z5528 u93 93) u117 117),Z1381,Z1381⟩,⟨Z2334,(R Z6280 u108 108),Z2334,Z2334⟩,⟨Z3506,(R (R Z7322 u28 28) u92 92),Z3506,Z3506⟩⟩,⟨⟨(R u71 Z745 71),Z4979,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1718,Z5650,Z1718,Z1718⟩,⟨(R u116 Z2646 116),Z6504,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z4024,(R (R Z7647 u28 28) u92 92),Z4024,Z4024⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4091,(R (R (R Z7737 u28 28) u92 92) u108 108),(R u1 Z15 1)⟩,⟨(R u1 Z828 1),Z5034,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1759,(R Z5694 u117 117),Z1759,Z1759⟩,⟨Z2731,(R (R Z6560 u28 28) u92 92),Z2731,Z2731⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4399 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1032,(R Z5328 u93 93),Z1032,Z1032⟩,⟨Z1966,Z5850,Z1966,Z1966⟩,⟨(R u121 Z2954 121),(R (R Z6808 u28 28) u92 92),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4654,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1213 84),Z5448,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6104,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3351,(R Z7038 u80 80),Z3351,Z3351⟩⟩,⟨⟨Z603,(R Z4845 u117 117),Z603,Z603⟩,⟨Z1558,(R Z5564 u93 93),Z1558,Z1558⟩,⟨Z2454,(R Z6340 u80 80),Z2454,Z2454⟩,⟨Z3645,(R (R (R Z7413 u28 28) u80 80) u92 92),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4216,(R (R Z7767 u28 28) u92 92),(R u65 Z31 65)⟩,⟨(R Z885 u20 20),Z5210,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1825,Z5733,Z1825,Z1825⟩,⟨(R u63 Z2827 63),Z6608,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z290,Z4441,Z290,Z290⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5361,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1996 7),Z5968,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6855,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z473,Z4699,Z473,Z473⟩,⟨(R u57 Z1244 57),Z5486,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u107 Z2234 107),Z6172,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3388,(R (R (R Z7130 u28 28) u92 92) u99 99),Z3388,Z3388⟩⟩,⟨⟨(R Z651 u93 93),Z4887,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5594 u117 117),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u57 Z2509 57),Z6404,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3732,(R (R Z7485 u80 80) u108 108),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4284,(R Z7808 u108 108),(R u65 Z63 65)⟩,⟨Z910,Z5248,Z910,Z910⟩,⟨Z1888,Z5774,Z1888,Z1888⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6660 u108 108),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z322 71),Z4494,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1135 7),Z5400,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2052 u8 8),(R Z6002 u99 99),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6928 u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z491,Z4774,Z491,Z491⟩,⟨Z1322,(R Z5511 u93 93),Z1322,Z1322⟩,⟨Z2262,(R Z6236 u80 80),Z2262,Z2262⟩,⟨Z3469,(R (R Z7248 u28 28) u92 92),Z3469,Z3469⟩⟩,⟨⟨Z705,(R Z4952 u93 93),Z705,Z705⟩,⟨(R u1 Z1668 1),Z5633,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 Z2598 116),Z6460,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3976,(R (R (R Z7590 u28 28) u92 92) u99 99),Z3976,Z3976⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4324,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z997 84),Z5287,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1925,Z5826,Z1925,Z1925⟩,⟨(R u116 Z2921 116),(R Z6741 u99 99),(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4576 u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1172 71),(R Z5425 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2074,Z6048,Z2074,Z2074⟩,⟨(R u126 Z3302 126),(R (R Z6995 u28 28) u92 92),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z551,(R Z4813 u93 93),Z551,Z551⟩,⟨(R Z1390 u92 92),(R Z5535 u93 93),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2344 u110 110),(R Z6296 u80 80),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3525,(R Z7339 u108 108),Z3525,Z3525⟩⟩,⟨⟨(R u71 Z751 71),Z4988,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1729,Z5661,Z1729,Z1729⟩,⟨(R u116 Z2695 116),Z6516,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z4038,Z7652,Z4038,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4098,(R (R Z7743 u28 28) u92 92),(R u65 Z19 65)⟩,⟨(R u65 Z847 65),Z5042,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1763,Z5699,Z1763,Z1763⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6572,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4411 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1046,Z5340,Z1046,Z1046⟩,⟨(R Z1974 u110 110),(R Z5857 u117 117),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2958 121),(R (R Z6839 u28 28) u92 92),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z447,Z4663,Z447,Z447⟩,⟨(R u84 Z1220 84),Z5458,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2136,Z6120,Z2136,Z2136⟩,⟨Z3357,(R (R Z7058 u28 28) u92 92),Z3357,Z3357⟩⟩,⟨⟨Z618,Z4856,Z618,Z618⟩,⟨Z1564,(R Z5570 u93 93),Z1564,Z1564⟩,⟨Z2472,Z6360,Z2472,Z2472⟩,⟨Z3661,(R (R (R Z7445 u28 28) u80 80) u92 92),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z35,Z4235,Z7775,Z35⟩,⟨(R u84 Z894 84),(R Z5223 u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1833,(R Z5743 u117 117),Z1833,Z1833⟩,⟨(R u63 Z2833 63),Z6620,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z295,Z4450,Z295,Z295⟩,⟨Z1105,Z5371,Z1105,Z1105⟩,⟨(R u71 Z2013 71),Z5976,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6871,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z479,(R Z4715 u117 117),Z479,Z479⟩,⟨(R u57 Z1254 57),Z5492,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R u107 (R Z2239 u99 99) 107) u108 108),Z6188,(R (R u107 (R Z2239 u99 99) 107) u108 108),(R (R u107 (R Z2239 u99 99) 107) u108 108)⟩,⟨Z3415,(R Z7153 u99 99),Z3415,Z3415⟩⟩,⟨⟨Z657,Z4895,Z657,Z657⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5606,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2535 121),Z6416,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3757,(R (R Z7526 u28 28) u92 92),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4299 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z938 u20 20),Z5255,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1897,(R Z5779 u117 117),Z1897,Z1897⟩,⟨Z2888,(R Z6676 u108 108),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z327 71),Z4502,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1143 7),Z5406,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2057,Z6010,Z2057,Z2057⟩,⟨(R u126 Z3201 126),(R Z6937 u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z515 u43 43),Z4786,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5516 u93 93),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2295,Z6252,Z2295,Z2295⟩,⟨Z3475,(R Z7273 u99 99),Z3475,Z3475⟩⟩,⟨⟨(R u7 Z714 7),Z4961,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1678 1),(R Z5639 u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2626,Z6476,Z2626,Z2626⟩,⟨Z3990,(R (R Z7594 u28 28) u92 92),Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4344,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5295,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z5832 u117 117),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2939 57),(R Z6749 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4584,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1182,(R Z5429 u93 93),Z1182,Z1182⟩,⟨Z2079,(R (R Z6064 u28 28) u92 92),Z2079,Z2079⟩,⟨(R u126 Z3306 126),Z7003,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z559,(R Z4819 u93 93),Z559,Z559⟩,⟨Z1458,(R Z5540 u93 93),Z1458,Z1458⟩,⟨Z2401,(R (R (R Z6310 u28 28) u80 80) u92 92),Z2401,Z2401⟩,⟨Z3548,(R (R (R Z7355 u28 28) u92 92) u99 99),Z3548,Z3548⟩⟩,⟨⟨Z770,(R Z4998 u117 117),Z770,Z770⟩,⟨Z1740,Z5667,Z1740,Z1740⟩,⟨(R u116 (R u84 Z2699 84) 116),(R (R Z6534 u28 28) u92 92),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z4058,Z7659,Z4058,Z4058⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4069,(R (R Z7692 u28 28) u92 92),(R u1 Z5 1)⟩,⟨(R Z780 u8 8),Z5013,(R Z780 u8 8),(R Z780 u8 8)⟩,⟨Z1750,Z5685,Z1750,Z1750⟩,⟨(R u116 (R u84 Z2707 84) 116),(R (R Z6546 u28 28) u92 92),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u84 Z184 84),Z4364,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5304,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1951,Z5840,Z1951,Z1951⟩,⟨(R u57 Z2947 57),Z6763,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4632,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1205 u8 8) u20 20),Z5437,(R (R Z1205 u8 8) u20 20),(R (R Z1205 u8 8) u20 20)⟩,⟨(R u57 Z2089 57),(R Z6076 u99 99),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3320,(R Z7012 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),Z4835,(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5548 u93 93),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2429,(R (R Z6322 u80 80) u99 99),Z2429,Z2429⟩,⟨Z3613,Z7364,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4195,(R (R (R Z7753 u28 28) u92 92) u99 99),(R u65 Z24 65)⟩,⟨(R u65 Z856 65),(R Z5052 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1790 u43 43),Z5709,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u126 Z2813 126),Z6584,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z268 u8 8),Z4421,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5352,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1984 7),Z5866,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2963 121),(R (R Z6845 u28 28) u92 92),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z458,(R Z4679 u117 117),Z458,Z458⟩,⟨(R u84 Z1225 84),Z5467,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6136,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3376,(R Z7073 u80 80),Z3376,Z3376⟩⟩,⟨⟨Z629,Z4863,Z629,Z629⟩,⟨Z1584,(R Z5579 u93 93),Z1584,Z1584⟩,⟨Z2488,Z6370,Z2488,Z2488⟩,⟨Z3691,(R (R (R Z7450 u28 28) u80 80) u92 92),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4248,(R Z7787 u108 108),(R u1 Z40 1)⟩,⟨(R u84 Z902 84),(R Z5233 u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u116 Z1860 116),(R Z5764 u117 117),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u63 Z2842 63),(R (R Z6638 u99 99) u108 108),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u7 Z315 7),Z4459,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1123 u94 94),Z5380,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2030,Z5988,Z2030,Z2030⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6892,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z484,Z4741,Z484,Z484⟩,⟨(R u121 Z1277 121),(R Z5499 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2255,(R Z6206 u99 99),Z2255,Z2255⟩,⟨Z3427,Z7176,Z3427,Z3427⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z4925,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1654 u92 92) u94 94),Z5614,(R (R Z1654 u92 92) u94 94),(R (R Z1654 u92 92) u94 94)⟩,⟨(R Z2556 u117 117),Z6432,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3866,Z7538,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z88,Z4308,Z88,Z88⟩,⟨(R u84 Z944 84),Z5269,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1918 u117 117),Z5786,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u116 Z2905 116),Z6708,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4539 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1158 71),Z5415,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2067,Z6026,Z2067,Z2067⟩,⟨(R u63 Z3230 63),Z6973,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u107 Z535 107),Z4794,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5525 u93 93),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6268 u99 99),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3501,(R (R (R Z7297 u28 28) u80 80) u92 92),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4975 u93 93) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1704 65),Z5645,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2635 u52 52) u179 179),(R (R Z6494 u28 28) u92 92),(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩,⟨Z4010,(R Z7613 u99 99),Z4010,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4082,(R (R (R Z7734 u28 28) u92 92) u99 99),(R u1 Z12 1)⟩,⟨(R u1 Z814 1),Z5031,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1756,Z5690,Z1756,Z1756⟩,⟨(R u116 (R u84 Z2711 84) 116),(R (R (R Z6554 u28 28) u92 92) u108 108),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨Z194,(R Z4390 u93 93),Z194,Z194⟩,⟨Z1025,Z5310,Z1025,Z1025⟩,⟨Z1960,Z5845,Z1960,Z1960⟩,⟨(R u121 Z2951 121),(R (R (R Z6783 u28 28) u80 80) u92 92),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4640,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1209 84),Z5441,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2117 121),(R Z6088 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3325,Z7026,Z3325,Z3325⟩⟩,⟨⟨(R (R (R Z598 u80 80) u92 92) u108 108),Z4842,(R (R (R Z598 u80 80) u92 92) u108 108),(R (R (R Z598 u80 80) u92 92) u108 108)⟩,⟨Z1554,(R Z5561 u93 93),Z1554,Z1554⟩,⟨(R u107 Z2438 107),(R Z6332 u80 80),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3641,(R Z7370 u99 99),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4205,(R (R Z7762 u28 28) u92 92),(R u65 Z28 65)⟩,⟨Z873,(R Z5204 u117 117),Z873,Z873⟩,⟨Z1820,Z5725,Z1820,Z1820⟩,⟨(R Z2821 u117 117),Z6600,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z287,Z4432,Z287,Z287⟩,⟨Z1079,Z5358,Z1079,Z1079⟩,⟨(R u7 Z1992 7),Z5958,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6851,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z469,Z4687,Z469,Z469⟩,⟨Z1235,Z5481,Z1235,Z1235⟩,⟨(R Z2187 u110 110),Z6148,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3384,(R (R Z7097 u28 28) u92 92),Z3384,Z3384⟩⟩,⟨⟨Z647,Z4883,Z647,Z647⟩,⟨(R (R Z1602 u93 93) u127 127),Z5588,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R Z2504 u80 80) u110 110),Z6384,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3726,(R Z7458 u80 80),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4263,(R Z7793 u108 108),(R u1 Z44 1)⟩,⟨Z907,(R Z5243 u117 117),Z907,Z907⟩,⟨Z1876,Z5769,Z1876,Z1876⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6652 u99 99),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z319 71),Z4474,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1128 u94 94),Z5397,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2042,Z5996,Z2042,Z2042⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R Z6922 u28 28) u92 92),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z488,Z4749,Z488,Z488⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5506,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2259,(R Z6220 u108 108),Z2259,Z2259⟩,⟨Z3443,(R Z7201 u80 80),Z3443,Z3443⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z4944,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1659,Z5629,Z1659,Z1659⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z6452,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,⟨Z3914,(R (R Z7578 u28 28) u92 92),Z3914,Z3914⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4319,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z950 84),Z5274,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1922 u117 117),Z5821,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2914,(R Z6733 u80 80),Z2914,Z2914⟩⟩,⟨⟨(R u71 Z364 71),Z4560,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1167 71),(R Z5421 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2071,Z6040,Z2071,Z2071⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),Z6981,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z547,(R Z4799 u93 93),Z547,Z547⟩,⟨Z1384,(R Z5529 u93 93),Z1384,Z1384⟩,⟨Z2336,Z6284,Z2336,Z2336⟩,⟨Z3517,(R (R Z7333 u28 28) u92 92),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z746 71),Z4983,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1723,Z5656,Z1723,Z1723⟩,⟨(R Z2665 u99 99),(R Z6506 u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z4026,(R (R (R Z7648 u28 28) u92 92) u108 108),Z4026,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4092,(R (R Z7738 u28 28) u92 92),(R u1 Z16 1)⟩,⟨(R u1 Z830 1),Z5037,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1760,Z5695,Z1760,Z1760⟩,⟨Z2735,(R (R Z6566 u28 28) u92 92),Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4405 u93 93) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1038,(R Z5332 u93 93),Z1038,Z1038⟩,⟨Z1969,(R Z5853 u117 117),Z1969,Z1969⟩,⟨(R u121 Z2955 121),Z6813,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z440,Z4655,Z440,Z440⟩,⟨(R u84 Z1215 84),Z5451,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6108,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3352,(R (R Z7043 u28 28) u92 92),Z3352,Z3352⟩⟩,⟨⟨Z606,Z4846,Z606,Z606⟩,⟨(R u63 Z1560 63),(R Z5566 u93 93),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2459,(R Z6348 u80 80),Z2459,Z2459⟩,⟨Z3647,(R (R (R Z7424 u28 28) u80 80) u92 92),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4224,(R Z7769 u99 99),(R u65 Z32 65)⟩,⟨(R Z887 u20 20),(R Z5218 u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1827,Z5736,Z1827,Z1827⟩,⟨Z2829,Z6612,Z2829,Z2829⟩⟩,⟨⟨Z291,Z4443,Z291,Z291⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5366,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1997 7),(R Z5970 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3020 57),Z6858,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z476,Z4702,Z476,Z476⟩,⟨(R u57 Z1245 57),Z5488,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R u107 (R Z2236 u99 99) 107) u108 108),(R Z6176 u80 80),(R (R u107 (R Z2236 u99 99) 107) u108 108),(R (R u107 (R Z2236 u99 99) 107) u108 108)⟩,⟨Z3390,(R (R (R Z7133 u28 28) u92 92) u108 108),Z3390,Z3390⟩⟩,⟨⟨Z652,Z4889,Z652,Z652⟩,⟨Z1606,Z5595,Z1606,Z1606⟩,⟨(R u57 Z2512 57),Z6408,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3752,(R (R Z7491 u28 28) u92 92),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4291,(R Z7812 u108 108),(R u65 Z64 65)⟩,⟨Z915,Z5251,Z915,Z915⟩,⟨Z1893,(R Z5775 u117 117),Z1893,Z1893⟩,⟨(R Z2876 u127 127),Z6664,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z324 71),Z4495,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1137 7),Z5401,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2053 u8 8),(R Z6004 u99 99),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u126 Z3195 126),Z6929,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z492,Z4776,Z492,Z492⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5513 u93 93),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R Z2263 u43 43),Z6240,(R Z2263 u43 43),(R Z2263 u43 43)⟩,⟨Z3470,(R (R Z7252 u28 28) u92 92),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z707 7),Z4953,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1672 1),Z5635,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2602 116),Z6464,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3982,(R (R Z7591 u28 28) u92 92),Z3982,Z3982⟩⟩⟩,⟨⟨⟨Z141,Z4328,Z141,Z141⟩,⟨(R u84 Z999 84),Z5290,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1928,(R Z5828 u117 117),Z1928,Z1928⟩,⟨(R u116 Z2923 116),Z6743,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R Z386 u80 80),Z4581,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u71 Z1174 71),(R Z5426 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2076,Z6052,Z2076,Z2076⟩,⟨(R u126 Z3303 126),(R (R Z6996 u28 28) u92 92),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z553,(R Z4814 u93 93),Z553,Z553⟩,⟨(R Z1391 u92 92),(R Z5536 u93 93),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2345 u110 110),(R Z6300 u80 80),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3545,Z7340,Z3545,Z3545⟩⟩,⟨⟨Z761,Z4989,Z761,Z761⟩,⟨Z1734,Z5664,Z1734,Z1734⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6520 u108 108),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z4042,Z7654,Z4042,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4108 u117 117),(R (R (R Z7744 u28 28) u92 92) u108 108),(R u65 Z20 65)⟩,⟨(R u65 Z849 65),Z5045,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1764,Z5700,Z1764,Z1764⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z6574 u99 99),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4412 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1047,Z5344,Z1047,Z1047⟩,⟨(R Z1975 u110 110),(R Z5858 u117 117),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2959 121),(R (R Z6840 u28 28) u92 92),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z452,Z4664,Z452,Z452⟩,⟨(R u84 Z1221 84),Z5459,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2151,Z6124,Z2151,Z2151⟩,⟨Z3359,Z7059,Z3359,Z3359⟩⟩,⟨⟨Z620,Z4857,Z620,Z620⟩,⟨Z1565,(R Z5574 u93 93),Z1565,Z1565⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R Z6362 u28 28) u92 92),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,⟨Z3663,(R (R (R (R Z7446 u28 28) u80 80) u92 92) u99 99),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4236,(R Z7777 u99 99),(R u1 Z36 1)⟩,⟨Z895,(R Z5227 u93 93),Z895,Z895⟩,⟨Z1836,Z5745,Z1836,Z1836⟩,⟨(R u63 Z2834 63),Z6628,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨Z296,Z4451,Z296,Z296⟩,⟨Z1108,Z5374,Z1108,Z1108⟩,⟨(R u71 Z2018 71),Z5978,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6874 u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z480,(R Z4716 u117 117),Z480,Z480⟩,⟨(R u121 Z1265 121),Z5494,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R u107 (R Z2240 u99 99) 107) u108 108),Z6192,(R (R u107 (R Z2240 u99 99) 107) u108 108),(R (R u107 (R Z2240 u99 99) 107) u108 108)⟩,⟨Z3420,(R (R Z7154 u99 99) u108 108),Z3420,Z3420⟩⟩,⟨⟨Z663,Z4896,Z663,Z663⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5610,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2541 121),Z6420,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3820,(R (R (R Z7527 u28 28) u92 92) u108 108),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4303,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z940 u20 20),Z5256,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1898,Z5780,Z1898,Z1898⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),Z6680,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z328 71),Z4506,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1145 7),(R Z5408 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2058,Z6012,Z2058,Z2058⟩,⟨(R u126 Z3204 126),(R Z6955 u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z518 u43 43),Z4787,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1341,(R (R Z5517 u93 93) u117 117),Z1341,Z1341⟩,⟨Z2306,(R (R Z6254 u28 28) u92 92),Z2306,Z2306⟩,⟨Z3488,(R (R Z7274 u99 99) u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u7 Z716 7),(R Z4962 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),Z5640,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2630,(R Z6478 u108 108),Z2630,Z2630⟩,⟨Z3992,(R (R Z7596 u28 28) u92 92),Z3992,Z3992⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z4350,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5296,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R (R Z1946 u46 46) u166 166),(R Z5833 u117 117),(R (R Z1946 u46 46) u166 166),(R (R Z1946 u46 46) u166 166)⟩,⟨(R u57 Z2940 57),(R (R Z6754 u28 28) u92 92),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4623,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1184,Z5431,Z1184,Z1184⟩,⟨Z2080,Z6066,Z2080,Z2080⟩,⟨(R Z3315 u127 127),Z7004,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z561,(R Z4821 u93 93),Z561,Z561⟩,⟨Z1459,(R Z5544 u93 93),Z1459,Z1459⟩,⟨(R u63 Z2404 63),(R (R (R Z6312 u28 28) u80 80) u92 92),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3550,(R (R Z7356 u28 28) u92 92),Z3550,Z3550⟩⟩,⟨⟨Z771,Z5000,Z771,Z771⟩,⟨Z1743,(R Z5668 u117 117),Z1743,Z1743⟩,⟨(R u116 (R u84 Z2701 84) 116),(R (R Z6536 u28 28) u92 92),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z4060,(R Z7663 u108 108),Z4060,Z4060⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4071,(R (R (R Z7693 u28 28) u92 92) u108 108),(R u1 Z6 1)⟩,⟨(R Z782 u8 8),Z5018,(R Z782 u8 8),(R Z782 u8 8)⟩,⟨Z1752,Z5687,Z1752,Z1752⟩,⟨(R u116 (R u84 Z2708 84) 116),(R (R Z6548 u28 28) u92 92),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨Z185,(R Z4369 u93 93),Z185,Z185⟩,⟨(R (R u84 Z1017 84) u92 92),Z5305,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1954,Z5841,Z1954,Z1954⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z6769 u28 28) u92 92),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4633 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1206 u8 8),Z5438,(R Z1206 u8 8),(R Z1206 u8 8)⟩,⟨(R u57 Z2102 57),Z6080,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3321,(R Z7016 u99 99),Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z595 u80 80) u92 92) u108 108),Z4836,(R (R (R Z595 u80 80) u92 92) u108 108),(R (R (R Z595 u80 80) u92 92) u108 108)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5549 u93 93),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2431,(R (R Z6324 u80 80) u99 99),Z2431,Z2431⟩,⟨Z3632,(R Z7366 u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4196,(R (R Z7754 u28 28) u92 92),(R u65 Z25 65)⟩,⟨Z859,Z5054,Z859,Z859⟩,⟨(R Z1791 u43 43),Z5710,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u126 Z2815 126),(R Z6586 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z269 u8 8),Z4422,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5353,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1986 7),(R Z5869 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2964 121),(R (R Z6847 u28 28) u92 92),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z459,Z4683,Z459,Z459⟩,⟨(R u84 Z1226 84),Z5468,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2171,Z6138,Z2171,Z2171⟩,⟨Z3378,(R (R Z7075 u80 80) u99 99),Z3378,Z3378⟩⟩,⟨⟨Z632,Z4865,Z632,Z632⟩,⟨Z1585,(R (R Z5581 u93 93) u117 117),Z1585,Z1585⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z6374 u99 99),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3692,(R (R (R Z7452 u28 28) u80 80) u92 92),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4256,Z7788,(R u1 Z41 1)⟩,⟨(R u84 Z903 84),Z5235,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u116 Z1863 116),Z5765,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u63 Z2843 63),(R (R Z6640 u99 99) u108 108),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u7 Z316 7),Z4460,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1124 u94 94),Z5392,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2035,(R (R Z5990 u28 28) u92 92),Z2035,Z2035⟩,⟨Z3071,(R Z6894 u99 99),Z3071,Z3071⟩⟩,⟨⟨Z485,Z4744,Z485,Z485⟩,⟨(R Z1282 u93 93),Z5500,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2256,(R Z6208 u99 99),Z2256,Z2256⟩,⟨Z3428,(R (R Z7178 u28 28) u92 92),Z3428,Z3428⟩⟩,⟨⟨Z683,Z4932,Z683,Z683⟩,⟨(R (R (R Z1655 u80 80) u92 92) u94 94),Z5615,(R (R (R Z1655 u80 80) u92 92) u94 94),(R (R (R Z1655 u80 80) u92 92) u94 94)⟩,⟨Z2560,(R Z6436 u108 108),Z2560,Z2560⟩,⟨Z3868,(R Z7553 u108 108),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4315 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z945 84),Z5270,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1919,Z5818,Z1919,Z1919⟩,⟨(R u116 Z2909 116),(R (R Z6721 u28 28) u92 92),(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4540 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1161 71),(R Z5418 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2068,Z6028,Z2068,Z2068⟩,⟨(R u63 Z3231 63),Z6976,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4795 u117 117),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5526 u93 93),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6272,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3503,(R Z7298 u80 80),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z725 7),(R Z4976 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1706 u99 99),(R Z5647 u117 117),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u116 Z2640 116),(R (R Z6496 u28 28) u92 92),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z4020,(R Z7639 u108 108),Z4020,Z4020⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4083,(R (R Z7735 u28 28) u92 92),(R u1 Z13 1)⟩,⟨(R u1 Z817 1),(R Z5032 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1757,Z5691,Z1757,Z1757⟩,⟨(R u116 (R u84 Z2712 84) 116),(R (R (R Z6556 u28 28) u92 92) u108 108),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4392 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1027,Z5319,Z1027,Z1027⟩,⟨Z1962,(R Z5847 u117 117),Z1962,Z1962⟩,⟨(R u121 Z2952 121),(R (R Z6789 u80 80) u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4643,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1210,Z5444,Z1210,Z1210⟩,⟨(R u121 Z2119 121),Z6092,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3326,(R Z7027 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z599,Z4843,Z599,Z599⟩,⟨Z1555,(R (R Z5562 u93 93) u117 117),Z1555,Z1555⟩,⟨(R u107 Z2440 107),(R (R Z6334 u80 80) u108 108),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3642,(R Z7373 u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4208,(R (R (R Z7763 u28 28) u92 92) u108 108),(R u65 Z29 65)⟩,⟨Z882,Z5206,Z882,Z882⟩,⟨Z1822,Z5730,Z1822,Z1822⟩,⟨Z2825,(R Z6602 u99 99),Z2825,Z2825⟩⟩,⟨⟨Z288,Z4439,Z288,Z288⟩,⟨Z1082,(R Z5359 u117 117),Z1082,Z1082⟩,⟨(R u7 Z1993 7),Z5960,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6852 u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z470,Z4688,Z470,Z470⟩,⟨(R u57 Z1239 57),Z5483,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2188 u108 108) u110 110),Z6152,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3385,Z7112,Z3385,Z3385⟩⟩,⟨⟨(R Z649 u93 93),Z4884,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5591,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),(R Z6386 u108 108),(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,⟨Z3727,(R Z7460 u80 80),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4264,Z7795,(R u1 Z45 1)⟩,⟨Z908,Z5244,Z908,Z908⟩,⟨Z1879,Z5771,Z1879,Z1879⟩,⟨(R (R Z2873 u117 117) u127 127),Z6656,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z320 71),Z4490,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1129,Z5398,Z1129,Z1129⟩,⟨Z2044,Z5998,Z2044,Z2044⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),Z6923,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z489,(R Z4770 u93 93),Z489,Z489⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5509 u93 93),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2260,Z6224,Z2260,Z2260⟩,⟨Z3445,(R (R Z7217 u28 28) u92 92),Z3445,Z3445⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4948 u117 117),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u1 Z1663 1),Z5630,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z6454 u28 28) u92 92),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z3955,(R (R Z7588 u28 28) u92 92),Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4320,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z952 84),Z5275,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1923 u117 117),Z5823,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u116 Z2916 116),(R (R Z6738 u28 28) u92 92),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u71 Z366 71),Z4562,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1169 71),(R Z5423 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2072,(R Z6042 u80 80),Z2072,Z2072⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R Z6988 u108 108),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z548,Z4800,Z548,Z548⟩,⟨(R Z1388 u92 92),(R Z5530 u93 93),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2339,Z6292,Z2339,Z2339⟩,⟨Z3519,Z7334,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z748 71),Z4984,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1724,Z5658,Z1724,Z1724⟩,⟨(R u116 Z2693 116),(R Z6508 u99 99),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z4030,(R (R Z7649 u28 28) u92 92),Z4030,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4095,(R (R Z7740 u28 28) u92 92),(R u1 Z17 1)⟩,⟨(R u65 Z843 65),Z5039,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1761,Z5696,Z1761,Z1761⟩,⟨Z2738,(R (R Z6568 u28 28) u92 92),Z2738,Z2738⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4407 u93 93) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1041,(R Z5333 u93 93),Z1041,Z1041⟩,⟨(R Z1971 u110 110),Z5854,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2956 121),(R Z6814 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z443,(R Z4659 u117 117),Z443,Z443⟩,⟨Z1217,Z5452,Z1217,Z1217⟩,⟨(R u121 Z2126 121),(R Z6112 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3353,(R Z7046 u99 99),Z3353,Z3353⟩⟩,⟨⟨Z609,Z4847,Z609,Z609⟩,⟨(R u63 Z1562 63),(R Z5567 u93 93),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2461,Z6352,Z2461,Z2461⟩,⟨Z3649,(R Z7425 u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4227,Z7771,(R u65 Z33 65)⟩,⟨(R u84 Z891 84),Z5220,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1829,(R Z5739 u117 117),Z1829,Z1829⟩,⟨(R u63 Z2830 63),(R Z6614 u108 108),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z293,Z4444,Z293,Z293⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5369 u117 117),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2007 71),(R Z5972 u80 80),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3022 57),(R Z6859 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z477,Z4703,Z477,Z477⟩,⟨(R u57 Z1248 57),Z5489,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R u107 (R Z2237 u99 99) 107) u108 108),Z6180,(R (R u107 (R Z2237 u99 99) 107) u108 108),(R (R u107 (R Z2237 u99 99) 107) u108 108)⟩,⟨Z3412,(R Z7145 u99 99),Z3412,Z3412⟩⟩,⟨⟨Z653,Z4891,Z653,Z653⟩,⟨Z1614,Z5596,Z1614,Z1614⟩,⟨(R u57 Z2515 57),(R (R Z6410 u28 28) u92 92),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3753,(R Z7508 u108 108),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4294,(R Z7833 u108 108),(R u65 Z65 65)⟩,⟨Z917,Z5252,Z917,Z917⟩,⟨Z1894,Z5776,Z1894,Z1894⟩,⟨(R (R Z2877 u117 117) u127 127),Z6672,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4498 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1139 7),(R Z5404 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2054 u8 8),Z6006,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R u126 Z3197 126),Z6931,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z493,Z4782,Z493,Z493⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5514 u93 93),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R Z2264 u43 43),Z6244,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3471,(R (R (R Z7253 u28 28) u92 92) u108 108),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z710 7),Z4956,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1674 1),Z5636,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2611,(R Z6468 u99 99),Z2611,Z2611⟩,⟨Z3984,(R (R Z7592 u28 28) u92 92),Z3984,Z3984⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z4332,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5292,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1931,Z5829,Z1931,Z1931⟩,⟨Z2924,(R Z6744 u108 108),Z2924,Z2924⟩⟩,⟨⟨Z387,Z4582,Z387,Z387⟩,⟨(R u71 Z1175 71),(R (R Z5427 u93 93) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2077,Z6056,Z2077,Z2077⟩,⟨(R u126 Z3304 126),(R (R (R Z6997 u28 28) u92 92) u108 108),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z555,(R Z4815 u93 93),Z555,Z555⟩,⟨(R Z1392 u92 92),(R Z5537 u93 93),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2346 u110 110),(R Z6304 u80 80),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3546,(R (R Z7343 u28 28) u92 92),Z3546,Z3546⟩⟩,⟨⟨Z762,Z4994,Z762,Z762⟩,⟨Z1735,Z5665,Z1735,Z1735⟩,⟨(R u116 Z2697 116),Z6524,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z4044,Z7655,Z4044,Z4044⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4112,(R (R (R Z7749 u28 28) u92 92) u99 99),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),(R Z5047 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1787 u43 43),(R Z5702 u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z6576 u99 99),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z247,(R Z4413 u93 93),Z247,Z247⟩,⟨Z1049,(R Z5348 u117 117),Z1049,Z1049⟩,⟨(R Z1976 u110 110),Z5860,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2960 121),(R (R (R Z6841 u28 28) u92 92) u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z453,Z4666,Z453,Z453⟩,⟨Z1222,(R Z5460 u117 117),Z1222,Z1222⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6128,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3372,(R Z7061 u99 99),Z3372,Z3372⟩⟩,⟨⟨Z621,Z4860,Z621,Z621⟩,⟨(R u63 Z1566 63),(R Z5575 u93 93),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R Z6364 u28 28) u92 92),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z3670,(R (R (R Z7447 u28 28) u80 80) u92 92),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4239 u117 117),(R (R Z7778 u99 99) u108 108),(R u1 Z37 1)⟩,⟨Z897,(R Z5228 u93 93),Z897,Z897⟩,⟨(R (R Z1839 u52 52) u164 164),(R Z5748 u117 117),(R (R Z1839 u52 52) u164 164),(R (R Z1839 u52 52) u164 164)⟩,⟨(R u63 Z2836 63),(R Z6630 u99 99),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z297,(R Z4455 u117 117),Z297,Z297⟩,⟨Z1112,Z5375,Z1112,Z1112⟩,⟨(R u71 Z2019 71),Z5980,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3048 121),(R Z6880 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z481,Z4722,Z481,Z481⟩,⟨(R u121 Z1270 121),(R Z5495 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u107 (R Z2241 u99 99) 107),(R (R Z6194 u28 28) u92 92),(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3422,(R Z7155 u99 99),Z3422,Z3422⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z4899 u117 117),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5611,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2542 121),(R Z6422 u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3821,Z7531,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4305,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z941 u20 20),Z5258,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1899,Z5781,Z1899,Z1899⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),Z6688,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z329 71),Z4508,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1146 7),Z5410,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2059,(R Z6014 u108 108),Z2059,Z2059⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R (R Z6961 u28 28) u92 92),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R Z519 u43 43),Z4789,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1353,(R Z5518 u93 93),Z1353,Z1353⟩,⟨Z2310,(R (R Z6256 u28 28) u92 92),Z2310,Z2310⟩,⟨Z3489,(R Z7275 u99 99),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z719 7),(R Z4966 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1694 65),Z5641,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2631,(R Z6480 u108 108),Z2631,Z2631⟩,⟨(R Z3996 u93 93),Z7597,(R Z3996 u93 93),(R Z3996 u93 93)⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4356 u117 117),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1008 84),Z5300,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z5835,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2941 57),Z6759,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4624,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1191,Z5433,Z1191,Z1191⟩,⟨Z2081,Z6068,Z2081,Z2081⟩,⟨Z3317,(R Z7005 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z564,(R Z4823 u93 93),Z564,Z564⟩,⟨Z1461,(R Z5545 u93 93),Z1461,Z1461⟩,⟨(R u63 Z2409 63),(R Z6316 u80 80),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3551,(R (R Z7357 u28 28) u92 92),Z3551,Z3551⟩⟩,⟨⟨Z774,Z5005,Z774,Z774⟩,⟨Z1744,Z5669,Z1744,Z1744⟩,⟨(R u116 (R u84 Z2702 84) 116),(R (R Z6538 u28 28) u92 92),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨Z4064,(R (R Z7689 u28 28) u92 92),Z4064,Z4064⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4072,Z7699,(R u1 Z7 1)⟩,⟨(R Z783 u8 8),Z5019,(R Z783 u8 8),(R Z783 u8 8)⟩,⟨Z1753,Z5688,Z1753,Z1753⟩,⟨(R u116 Z2709 116),(R (R Z6550 u28 28) u92 92),(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u84 Z187 84),(R Z4371 u93 93),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1023,(R Z5307 u117 117),Z1023,Z1023⟩,⟨Z1956,(R Z5843 u117 117),Z1956,Z1956⟩,⟨(R u121 Z2949 121),(R Z6775 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4635 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1207 u8 8) u20 20),(R Z5439 u117 117),(R (R Z1207 u8 8) u20 20),(R (R Z1207 u8 8) u20 20)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6084,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3322,(R (R Z7018 u99 99) u108 108),Z3322,Z3322⟩⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z4838,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5559 u93 93),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u107 Z2432 107),(R Z6326 u80 80),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3633,Z7367,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4199 u93 93),(R (R (R Z7755 u28 28) u92 92) u108 108),(R u65 Z26 65)⟩,⟨Z864,Z5196,Z864,Z864⟩,⟨Z1818,(R Z5713 u117 117),Z1818,Z1818⟩,⟨(R u126 Z2816 126),(R Z6588 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z270 u8 8),Z4430,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1076,Z5356,Z1076,Z1076⟩,⟨(R u7 Z1987 7),Z5954,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6848,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z461,Z4684,Z461,Z461⟩,⟨Z1228,Z5470,Z1228,Z1228⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z6142 u99 99),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3380,(R (R Z7078 u80 80) u108 108),Z3380,Z3380⟩⟩,⟨⟨Z638,Z4866,Z638,Z638⟩,⟨(R Z1600 u93 93),(R (R Z5582 u93 93) u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),(R Z6376 u99 99),(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,⟨Z3696,(R Z7456 u80 80),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4259 u93 93),Z7790,(R u1 Z42 1)⟩,⟨(R u84 Z904 84),Z5237,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1866 u99 99) u108 108),Z5766,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2848,(R Z6644 u99 99),Z2848,Z2848⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),Z4462,(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨(R Z1126 u94 94),Z5394,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2036,(R (R Z5992 u28 28) u92 92),Z2036,Z2036⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),Z6901,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z486,Z4746,Z486,Z486⟩,⟨Z1288,Z5501,Z1288,Z1288⟩,⟨Z2257,Z6212,Z2257,Z2257⟩,⟨Z3430,(R (R (R Z7192 u28 28) u80 80) u92 92),Z3430,Z3430⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4934,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R (R Z1656 u80 80) u94 94),Z5625,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2570,Z6440,Z2570,Z2570⟩,⟨Z3895,Z7560,Z3895,Z3895⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4316 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z947 84),Z5271,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1920 u117 117),(R Z5819 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u116 Z2910 116),Z6725,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u71 Z361 71),Z4543,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1163 71),(R Z5419 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2069,Z6032,Z2069,Z2069⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R Z6978 u108 108),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z540,Z4796,Z540,Z540⟩,⟨Z1379,(R Z5527 u93 93),Z1379,Z1379⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6276,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3505,(R (R Z7303 u80 80) u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z742 71),(R Z4977 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1712,(R Z5648 u117 117),Z1712,Z1712⟩,⟨(R u116 Z2644 116),Z6500,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z4022,(R (R Z7646 u28 28) u92 92),Z4022,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4084,(R (R Z7736 u28 28) u92 92),(R u1 Z14 1)⟩,⟨(R u1 Z823 1),Z5033,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1758,Z5693,Z1758,Z1758⟩,⟨(R u116 Z2713 116),(R (R Z6558 u28 28) u92 92),(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4396 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1028,Z5325,Z1028,Z1028⟩,⟨Z1963,(R Z5848 u117 117),Z1963,Z1963⟩,⟨(R u121 Z2953 121),(R Z6792 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4644,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1212,Z5447,Z1212,Z1212⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6100,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3328,Z7030,Z3328,Z3328⟩⟩,⟨⟨Z602,Z4844,Z602,Z602⟩,⟨(R u63 Z1557 63),(R Z5563 u93 93),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2451 u127 127),(R (R Z6336 u80 80) u108 108),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3644,(R (R Z7379 u99 99) u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4212,(R (R (R Z7765 u28 28) u92 92) u108 108),(R u65 Z30 65)⟩,⟨Z884,Z5209,Z884,Z884⟩,⟨Z1823,Z5732,Z1823,Z1823⟩,⟨Z2826,(R Z6604 u99 99),Z2826,Z2826⟩⟩,⟨⟨Z289,Z4440,Z289,Z289⟩,⟨Z1088,Z5360,Z1088,Z1088⟩,⟨(R u7 Z1995 7),Z5964,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3018,Z6853,Z3018,Z3018⟩⟩,⟨⟨Z472,(R Z4695 u117 117),Z472,Z472⟩,⟨(R u57 Z1242 57),Z5485,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2228 107),Z6168,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3386,Z7122,Z3386,Z3386⟩⟩,⟨⟨(R Z650 u93 93),Z4886,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R Z1604 u127 127),Z5592,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2507,Z6400,Z2507,Z2507⟩,⟨Z3729,(R Z7482 u80 80),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4274,(R Z7804 u108 108),(R u65 Z62 65)⟩,⟨Z909,Z5245,Z909,Z909⟩,⟨Z1885,Z5772,Z1885,Z1885⟩,⟨(R Z2874 u117 117),(R Z6658 u108 108),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 Z321 71),Z4492,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1132 7),(R Z5399 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2047,Z6000,Z2047,Z2047⟩,⟨(R (R Z3120 u92 92) u108 108),Z6926,(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨Z490,Z4772,Z490,Z490⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5510 u93 93),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2261,Z6232,Z2261,Z2261⟩,⟨Z3446,(R (R Z7228 u28 28) u92 92),Z3446,Z3446⟩⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z4950,(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R u1 Z1666 1),Z5632,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R Z6456 u28 28) u92 92),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,⟨Z3974,(R (R Z7589 u28 28) u92 92),Z3974,Z3974⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4322,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z969,Z5285,Z969,Z969⟩,⟨Z1924,(R Z5824 u117 117),Z1924,Z1924⟩,⟨Z2920,Z6740,Z2920,Z2920⟩⟩,⟨⟨(R u71 Z367 71),Z4571,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1171 71),(R Z5424 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2073,(R Z6044 u80 80),Z2073,Z2073⟩,⟨(R u126 Z3301 126),(R (R Z6992 u28 28) u92 92),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z550,Z4811,Z550,Z550⟩,⟨(R Z1389 u92 92),(R Z5532 u93 93),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2342 u110 110),(R Z6294 u80 80),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3524,Z7338,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z749 71),(R Z4987 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1726,(R Z5659 u117 117),Z1726,Z1726⟩,⟨(R u116 Z2694 116),Z6512,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨(R Z4036 u117 117),(R (R Z7651 u28 28) u92 92),(R Z4036 u117 117),(R Z4036 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4096,(R (R (R Z7741 u28 28) u92 92) u99 99),(R u1 Z18 1)⟩,⟨(R u65 Z845 65),Z5040,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1762,(R Z5698 u117 117),Z1762,Z1762⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6570,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4408 u93 93) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1044,(R Z5338 u93 93),Z1044,Z1044⟩,⟨(R Z1972 u110 110),Z5855,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2957 121),Z6815,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z446,(R Z4660 u117 117),Z446,Z446⟩,⟨(R u84 Z1219 84),Z5454,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2128 121),Z6116,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3355,(R Z7049 u108 108),Z3355,Z3355⟩⟩,⟨⟨Z615,Z4852,Z615,Z615⟩,⟨(R u63 Z1563 63),(R Z5569 u93 93),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2463,Z6356,Z2463,Z2463⟩,⟨Z3651,(R (R (R Z7444 u28 28) u80 80) u92 92),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4228,(R Z7772 u108 108),(R u65 Z34 65)⟩,⟨(R u84 Z892 84),(R Z5222 u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1831,Z5741,Z1831,Z1831⟩,⟨Z2832,(R Z6616 u108 108),Z2832,Z2832⟩⟩,⟨⟨Z294,Z4447,Z294,Z294⟩,⟨Z1103,Z5370,Z1103,Z1103⟩,⟨(R u71 Z2012 71),Z5974,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6870 u108 108),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z478,(R Z4711 u117 117),Z478,Z478⟩,⟨(R u57 Z1253 57),Z5491,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R u107 Z2238 107) u108 108),Z6184,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3413,(R Z7148 u108 108),Z3413,Z3413⟩⟩,⟨⟨Z654,Z4892,Z654,Z654⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5598,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2518 57),(R (R Z6412 u28 28) u92 92),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3756,(R Z7518 u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4295,(R Z7845 u108 108),(R u65 Z66 65)⟩,⟨Z928,Z5253,Z928,Z928⟩,⟨Z1895,Z5777,Z1895,Z1895⟩,⟨Z2878,(R Z6674 u108 108),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z326 71),(R Z4500 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1141 7),Z5405,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2055 u8 8),Z6008,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u126 Z3200 126),(R (R (R Z6936 u28 28) u80 80) u92 92),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z514,Z4784,Z514,Z514⟩,⟨(R Z1339 u94 94),(R Z5515 u93 93),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2267 u43 43),Z6248,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3472,(R (R Z7254 u28 28) u92 92),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z713 7),Z4958,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1677 1),Z5638,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2613,Z6472,Z2613,Z2613⟩,⟨Z3986,(R (R (R Z7593 u28 28) u92 92) u108 108),Z3986,Z3986⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4340,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u84 Z1002 84),Z5293,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1937,Z5830,Z1937,Z1937⟩,⟨Z2928,Z6745,Z2928,Z2928⟩⟩,⟨⟨(R u1 Z389 1),Z4583,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1177,(R Z5428 u93 93),Z1177,Z1177⟩,⟨Z2078,Z6060,Z2078,Z2078⟩,⟨(R u126 Z3305 126),Z7001,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z557,(R Z4818 u93 93),Z557,Z557⟩,⟨Z1393,(R (R Z5538 u93 93) u117 117),Z1393,Z1393⟩,⟨Z2347,(R Z6308 u80 80),Z2347,Z2347⟩,⟨Z3547,(R (R Z7353 u28 28) u92 92),Z3547,Z3547⟩⟩,⟨⟨Z768,Z4995,Z768,Z768⟩,⟨Z1739,Z5666,Z1739,Z1739⟩,⟨(R u116 Z2698 116),Z6532,(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z4056,(R Z7656 u108 108),Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4116,(R (R (R (R Z7750 u28 28) u92 92) u99 99) u108 108),(R u65 Z22 65)⟩,⟨(R u65 Z853 65),Z5048,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1788,(R Z5703 u117 117),Z1788,Z1788⟩,⟨(R u126 Z2809 126),Z6578,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z264,(R Z4415 u93 93),Z264,Z264⟩,⟨(R Z1072 u117 117),Z5349,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1977,(R Z5863 u117 117),Z1977,Z1977⟩,⟨(R u121 Z2961 121),(R (R Z6843 u28 28) u92 92),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z454,Z4667,Z454,Z454⟩,⟨Z1223,Z5465,Z1223,Z1223⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R Z6130 u28 28) u92 92),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3373,(R Z7064 u108 108),Z3373,Z3373⟩⟩,⟨⟨Z623,Z4861,Z623,Z623⟩,⟨(R u63 Z1571 63),(R (R Z5577 u93 93) u117 117),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z6366,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,⟨Z3689,(R (R (R Z7448 u28 28) u80 80) u92 92),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4240 u117 117),(R Z7781 u99 99),(R u1 Z38 1)⟩,⟨Z899,(R Z5230 u93 93),Z899,Z899⟩,⟨(R u116 Z1856 116),Z5750,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u63 Z2839 63),(R Z6632 u99 99),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z298,(R Z4456 u117 117),Z298,Z298⟩,⟨Z1114,(R Z5378 u117 117),Z1114,Z1114⟩,⟨(R u71 Z2023 71),Z5984,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6882,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z482,Z4723,Z482,Z482⟩,⟨(R u121 Z1271 121),Z5496,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2253,(R (R Z6196 u28 28) u92 92),Z2253,Z2253⟩,⟨Z3424,(R Z7163 u108 108),Z3424,Z3424⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4901,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1641,Z5612,Z1641,Z1641⟩,⟨(R u121 Z2547 121),(R Z6424 u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3823,Z7534,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4306,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z942 u20 20),Z5262,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1902,(R Z5783 u117 117),Z1902,Z1902⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z6698 u108 108),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z330 71),Z4531,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1148 7),(R Z5412 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2061,(R Z6016 u108 108),Z2061,Z2061⟩,⟨(R u63 Z3228 63),Z6965,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u107 Z526 107),Z4791,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1358,(R Z5519 u93 93),Z1358,Z1358⟩,⟨Z2313,Z6260,Z2313,Z2313⟩,⟨Z3498,(R Z7289 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z720 7),(R Z4967 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1695 65),(R Z5643 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2632,Z6484,Z2632,Z2632⟩,⟨Z3997,(R Z7601 u108 108),Z3997,Z3997⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4360,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5301,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z5838,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2945 57),(R Z6760 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z404 1),Z4630,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1197,Z5435,Z1197,Z1197⟩,⟨Z2082,Z6070,Z2082,Z2082⟩,⟨Z3318,Z7008,Z3318,Z3318⟩⟩,⟨⟨Z574,(R Z4824 u93 93),Z574,Z574⟩,⟨Z1464,(R Z5546 u93 93),Z1464,Z1464⟩,⟨(R Z2423 u43 43),(R Z6318 u80 80),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3609,(R (R (R Z7358 u28 28) u92 92) u108 108),Z3609,Z3609⟩⟩,⟨⟨Z777,Z5009,Z777,Z777⟩,⟨Z1746,Z5670,Z1746,Z1746⟩,⟨(R u116 Z2703 116),(R (R (R Z6542 u28 28) u92 92) u99 99),(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨(R Z4067 u93 93),(R (R (R Z7690 u28 28) u92 92) u99 99),(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37912 ok37912)
