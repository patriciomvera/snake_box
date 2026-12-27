import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s31923 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105561572507659) (lf 57349) (lf 57349)) (node (lf 57727112224777) (lf 737338) (lf 57727112224777) (lf 57727112224777)) (node (lf 1008921229322190992) (lf 1103509461987557396) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 136905775325369) (lf 101164465553420) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 81000834017453136398098442) (lf 8412580074508629049372) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 35737416622125) (lf 8486457149184428113996) (lf 35737416622125) (lf 35737416622125)) (node (lf 104576584825608357357961290) (lf 1130514568150859812) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3408153) (lf 972859988789952534) (lf 3408153) (lf 3408153))) (node (node (lf 237589) (lf 136347495383080) (lf 237589) (lf 237589)) (node (lf 35738356162593) (lf 8456454230) (lf 35738356162593) (lf 35738356162593)) (node (lf 13134568226422340206628) (lf 1130522267282505802) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3342667) (lf 104458168549408) (lf 3342667) (lf 3342667))) (node (node (lf 6375858207) (lf 8412634126500250615852) (lf 6375858207) (lf 6375858207)) (node (lf 50032947060803) (lf 1130493675550572552) (lf 50032947060803) (lf 50032947060803)) (node (lf 7315693613) (lf 7674611221371986198536) (lf 7315693613) (lf 7315693613)) (node (lf 3219847) (lf 8560081977201117233194) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597579) (lf 1138774) (lf 1597579) (lf 1597579)) (node (lf 95668988559498) (lf 7822338327135587500096) (lf 95668988559498) (lf 95668988559498)) (node (lf 12544200348022960848916) (lf 1103500666028621846) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 893021) (lf 828747003763834900) (lf 893021) (lf 893021))) (node (node (lf 385035) (lf 954848888949997596) (lf 385035) (lf 385035)) (node (lf 483379) (lf 1117004865827717196) (lf 483379) (lf 483379)) (node (lf 1826911) (lf 1103496269055787046) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 855785094336987158) (lf 3227943) (lf 3227943))) (node (node (lf 5972877333) (lf 1026937269984591912) (lf 5972877333) (lf 5972877333)) (node (lf 1663171) (lf 1026943867054456922) (lf 1663171) (lf 1663171)) (node (lf 15638257891) (lf 1130534363923857512) (lf 15638257891) (lf 15638257891)) (node (lf 3359067) (lf 747687702660694052) (lf 3359067) (lf 3359067))) (node (node (lf 1335331) (lf 94565114265644) (lf 1335331) (lf 1335331)) (node (lf 59928820162635) (lf 1130522262853320712) (lf 59928820162635) (lf 59928820162635)) (node (lf 131407076245678) (lf 936823494653018120) (lf 131407076245678) (lf 131407076245678)) (node (lf 85771235573788) (lf 8191327243009885143088) (lf 85771235573788) (lf 85771235573788)))) (node (node (node (lf 10000375941) (lf 16643981323) (lf 10000375941) (lf 10000375941)) (node (lf 130304007577765) (lf 1026926276613275712) (lf 130304007577765) (lf 130304007577765)) (node (lf 66526963769431) (lf 1130522264061280282) (lf 66526963769431) (lf 66526963769431)) (node (lf 17249018081) (lf 828753600833699860) (lf 17249018081) (lf 17249018081))) (node (node (lf 927837191354318986) (lf 1026906483659063324) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 16577405079) (lf 136353133035596) (lf 16577405079) (lf 16577405079)) (node (lf 14966964382) (lf 1130534359763107882) (lf 14966964382) (lf 14966964382)) (node (lf 3309873) (lf 101165404782618) (lf 3309873) (lf 3309873))) (node (node (lf 85232590957989897477251082) (lf 1117015860944044072) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 15503843529) (lf 8486529217773582450784) (lf 15503843529) (lf 15503843529)) (node (lf 66527500755017) (lf 828744803935240200) (lf 66527500755017) (lf 66527500755017)) (node (lf 3424613) (lf 7674701308757696561188) (lf 3424613) (lf 3424613))) (node (node (lf 1351717) (lf 1116987274044571692) (lf 1351717) (lf 1351717)) (node (lf 6376005711) (lf 1103478675124649996) (lf 6376005711) (lf 6376005711)) (node (lf 2007267) (lf 5534689831825006821388) (lf 2007267) (lf 2007267)) (node (lf 327687) (lf 1044949475108126800) (lf 327687) (lf 327687)))) (node (node (node (lf 109960827576452) (lf 8412490002516081475612) (lf 109960827576452) (lf 109960827576452)) (node (lf 4228243495) (lf 1008916274136924232) (lf 4228243495) (lf 4228243495)) (node (lf 136904298930389) (lf 138002668584992) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211529) (lf 855765297624760340) (lf 3211529) (lf 3211529))) (node (node (lf 14026940553) (lf 10470015004) (lf 14026940553) (lf 14026940553)) (node (lf 34638576050203) (lf 123159530176596) (lf 34638576050203) (lf 34638576050203)) (node (lf 1859683) (lf 138003608961118) (lf 1859683) (lf 1859683)) (node (lf 3277119) (lf 101166210138144) (lf 3277119) (lf 3277119))) (node (node (lf 86322065875085) (lf 94564040261676) (lf 86322065875085) (lf 86322065875085)) (node (lf 57730333745161) (lf 136354877866086) (lf 57730333745161) (lf 57730333745161)) (node (lf 136355080077512) (lf 1071931485487104008) (lf 136355080077512) (lf 136355080077512)) (node (lf 3309935) (lf 855785095410728998) (lf 3309935) (lf 3309935))) (node (node (lf 10846892702916925472774) (lf 112158642372666) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 53331750395977) (lf 1103472078591655956) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007253) (lf 7010438364923710062604) (lf 2007253) (lf 2007253)) (node (lf 116553870163979) (lf 1044949469739221060) (lf 116553870163979) (lf 116553870163979))))) (node (node (node (node (lf 155659) (lf 112159514902604) (lf 155659) (lf 155659)) (node (lf 10920940892388331913224) (lf 123153758814266) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 5839167571) (lf 134700240994326) (lf 5839167571) (lf 5839167571)) (node (lf 136904835801273) (lf 7453340366678639755276) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 112711552868493) (lf 7527172387765978988572) (lf 112711552868493) (lf 112711552868493)) (node (lf 91880723694654925561987088) (lf 954875279644983372) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 104576584825607806998102042) (lf 1130525563267301412) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3195163) (lf 7010501420816051503126) (lf 3195163) (lf 3195163))) (node (node (lf 117108525670547) (lf 12885426216) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115691389105) (lf 1117015860944044118) (lf 106115691389105) (lf 106115691389105)) (node (lf 128108474425509) (lf 1103500669920936016) (lf 128108474425509) (lf 128108474425509)) (node (lf 3260753) (lf 127550328700960) (lf 3260753) (lf 3260753))) (node (node (lf 12819095703) (lf 918828890439909420) (lf 12819095703) (lf 12819095703)) (node (lf 99739700883462732043010058) (lf 1130496974085505032) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906480301) (lf 7969786148149640167432) (lf 15906480301) (lf 15906480301)) (node (lf 3441021) (lf 8560289142783976652842) (lf 3441021) (lf 3441021)))) (node (node (node (lf 873787397950750852) (lf 7114276875) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 24741897609229) (lf 954868679890862144) (lf 24741897609229) (lf 24741897609229)) (node (lf 1098997070630109332) (lf 1130531059885998102) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2105589) (lf 855765297221861396) (lf 2105589) (lf 2105589))) (node (node (lf 647215) (lf 954848890023739420) (lf 647215) (lf 647215)) (node (lf 20669939748) (lf 1008918473831350348) (lf 20669939748) (lf 20669939748)) (node (lf 69825498701911) (lf 1103509463195516966) (lf 69825498701911) (lf 69825498701911)) (node (lf 3408169) (lf 1044936278686892054) (lf 3408169) (lf 3408169))) (node (node (lf 2214764553) (lf 125351037157416) (lf 2214764553) (lf 2214764553)) (node (lf 15235375299) (lf 1117015860944044122) (lf 15235375299) (lf 15235375299)) (node (lf 16577798375) (lf 7453115184498247565320) (lf 16577798375) (lf 16577798375)) (node (lf 3539291) (lf 8560036937906308562980) (lf 3539291) (lf 3539291))) (node (node (lf 3422904355) (lf 9150593961442522431532) (lf 3422904355) (lf 3422904355)) (node (lf 44535388872717) (lf 1103512759717183496) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007735) (lf 7674755336560062316552) (lf 1007735) (lf 1007735)) (node (lf 954848892238331932) (lf 972881985465417790) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 73735) (lf 774704900767809564) (lf 73735) (lf 73735)) (node (lf 1062946280693907620) (lf 136352327729216) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8120901719) (lf 134701180551200) (lf 8120901719) (lf 8120901719)) (node (lf 3195139) (lf 6494019607249497178132) (lf 3195139) (lf 3195139))) (node (node (lf 3288473613) (lf 85770363420700) (lf 3288473613) (lf 3288473613)) (node (lf 12819161239) (lf 1008922871206690900) (lf 12819161239) (lf 12819161239)) (node (lf 53332689952801) (lf 1103496269726875696) (lf 53332689952801) (lf 53332689952801)) (node (lf 3424565) (lf 101165405077530) (lf 3424565) (lf 3424565))) (node (node (lf 85772310036618) (lf 15435874344) (lf 85772310036618) (lf 85772310036618)) (node (lf 15436726472) (lf 1035951068054077536) (lf 15436726472) (lf 15436726472)) (node (lf 66527500738601) (lf 8781325793804024987656) (lf 66527500738601) (lf 66527500738601)) (node (lf 3359079) (lf 936838887815807012) (lf 3359079) (lf 3359079))) (node (node (lf 6778331173) (lf 12885426234) (lf 6778331173) (lf 6778331173)) (node (lf 7449862223) (lf 1130517865075179532) (lf 7449862223) (lf 7449862223)) (node (lf 2023651) (lf 6124985642184786214924) (lf 2023651) (lf 2023651)) (node (lf 94561892663307) (lf 1044957171689521246) (lf 94561892663307) (lf 94561892663307)))) (node (node (node (lf 221195) (lf 900805692213379100) (lf 221195) (lf 221195)) (node (lf 11879702695) (lf 13422510152) (lf 11879702695) (lf 11879702695)) (node (lf 123159866671304) (lf 134705073340448) (lf 123159866671304) (lf 123159866671304)) (node (lf 3195149) (lf 936830091722784788) (lf 3195149) (lf 3195149))) (node (node (lf 1812111379) (lf 954857684640038952) (lf 1812111379) (lf 1812111379)) (node (lf 11585104751532957843482) (lf 9150611997831264501844) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15504023779) (lf 138001460527166) (lf 15504023779) (lf 15504023779)) (node (lf 3440961) (lf 1071950177184858144) (lf 3440961) (lf 3440961))) (node (node (lf 86321998758028) (lf 864785692495446060) (lf 86321998758028) (lf 86321998758028)) (node (lf 15638077641) (lf 1032298) (lf 15638077641) (lf 15638077641)) (node (lf 61030076801099) (lf 828752500516749320) (lf 61030076801099) (lf 61030076801099)) (node (lf 3391859) (lf 972878685722574886) (lf 3391859) (lf 3391859))) (node (node (lf 11745419427) (lf 116555346772026) (lf 11745419427) (lf 11745419427)) (node (lf 12396644407632502259728) (lf 1130496974890811412) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523800679) (lf 765688905285763084) (lf 8523800679) (lf 8523800679)) (node (lf 6040272907) (lf 8560226109981379395658) (lf 6040272907) (lf 6040272907))))) (node (node (node (node (lf 548899) (lf 116554273030155) (lf 548899) (lf 548899)) (node (lf 58827831861283) (lf 15435874362) (lf 58827831861283) (lf 58827831861283)) (node (lf 14295916691) (lf 1130494776001740822) (lf 14295916691) (lf 14295916691)) (node (lf 9187586568371679461560) (lf 675621310113693716) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 112711552966797) (lf 918820091930968092) (lf 112711552966797) (lf 112711552966797)) (node (lf 106114751783085) (lf 13690912844) (lf 106114751783085) (lf 106114751783085)) (node (lf 6241869853) (lf 1103478676869480486) (lf 6241869853) (lf 6241869853)) (node (lf 3440925) (lf 8560027923010472411158) (lf 3440925) (lf 3440925))) (node (node (lf 116558232961156) (lf 1008918473160097832) (lf 116558232961156) (lf 116558232961156)) (node (lf 1153027620231119024) (lf 125352782102614) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1099005867797004452) (lf 1130531063778312272) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3391829) (lf 999917870841004064) (lf 3391829) (lf 3391829))) (node (node (lf 4362346527) (lf 9150539918246993887276) (lf 4362346527) (lf 4362346527)) (node (lf 927853687049044106) (lf 138001058430984) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 69826438324303) (lf 909828288926007304) (lf 69826438324303) (lf 69826438324303)) (node (lf 3359103) (lf 972878686393663536) (lf 3359103) (lf 3359103)))) (node (node (node (lf 4630585349) (lf 8456454155) (lf 4630585349) (lf 4630585349)) (node (lf 11068532859376786243596) (lf 105561572687936) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12618104422856315822162) (lf 1130494776270176282) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 69826975227999) (lf 1044916484389994516) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1433745) (lf 85767947468828) (lf 1433745) (lf 1433745)) (node (lf 12819308723) (lf 1026932872340865100) (lf 12819308723) (lf 12819308723)) (node (lf 69825364451359) (lf 1130507971483648042) (lf 69825364451359) (lf 69825364451359)) (node (lf 3309867) (lf 8560145016600784257046) (lf 3309867) (lf 3309867))) (node (node (lf 1261056275651919880) (lf 123151745499176) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 55531042054213) (lf 1117018059967332442) (lf 55531042054213) (lf 55531042054213)) (node (lf 16577847527) (lf 6493920521460625080328) (lf 16577847527) (lf 16577847527)) (node (lf 3375457) (lf 7674638258362913259556) (lf 3375457) (lf 3375457))) (node (node (lf 12013838499) (lf 1026915281496997932) (lf 12013838499) (lf 12013838499)) (node (lf 130306155323533) (lf 1130484879725854732) (lf 130306155323533) (lf 130306155323533)) (node (lf 1007699) (lf 8560226073697495678984) (lf 1007699) (lf 1007699)) (node (lf 85769020735495) (lf 122058139484228) (lf 85769020735495) (lf 85769020735495)))) (node (node (node (lf 1140924421) (lf 85767947091996) (lf 1140924421) (lf 1140924421)) (node (lf 1433647) (lf 918844281186779208) (lf 1433647) (lf 1433647)) (node (lf 66526426865737) (lf 138000118136864) (lf 66526426865737) (lf 66526426865737)) (node (lf 3285391) (lf 855785094202769428) (lf 3285391) (lf 3285391))) (node (node (lf 5435957257) (lf 9150593952646429409308) (lf 5435957257) (lf 5435957257)) (node (lf 1107989974287270038) (lf 14227783764) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 12986944728738600517664) (lf 1103509463866605616) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3359035) (lf 8560226083593100328986) (lf 3359035) (lf 3359035))) (node (node (lf 18143888236557) (lf 8456585256) (lf 18143888236557) (lf 18143888236557)) (node (lf 57729796874309) (lf 1117015861346893920) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282196222757367775272) (lf 8559982879317617229832) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3309929) (lf 8191327236412815376420) (lf 3309929) (lf 3309929))) (node (node (lf 125905692565637) (lf 109958276907066) (lf 125905692565637) (lf 125905692565637)) (node (lf 16040730831) (lf 1103464382010146836) (lf 16040730831) (lf 16040730831)) (node (lf 2056403) (lf 7010429357724455305228) (lf 2056403) (lf 2056403)) (node (lf 94567328858156) (lf 7969930293024530235454) (lf 94567328858156) (lf 94567328858156)))) (node (node (node (lf 1269899) (lf 1008892084880883740) (lf 1269899) (lf 1269899)) (node (lf 12819226795) (lf 125357748158536) (lf 12819226795) (lf 12819226795)) (node (lf 1117015867454554312) (lf 138004682096672) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3162383) (lf 8191291198819703324692) (lf 3162383) (lf 3162383))) (node (node (lf 12013707411) (lf 1026915279751708712) (lf 12013707411) (lf 12013707411)) (node (lf 11732417495893935505438) (lf 116556689129556) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15504007331) (lf 1103509464806129726) (lf 15504007331) (lf 15504007331)) (node (lf 3178821) (lf 999895880608120864) (lf 3178821) (lf 3178821))) (node (node (lf 2214846487) (lf 9150449846254446313516) (lf 2214846487) (lf 2214846487)) (node (lf 15638012041) (lf 1103463281693196296) (lf 15638012041) (lf 15638012041)) (node (lf 109412288176133265261609034) (lf 8560027915313891016712) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3375481) (lf 7674701309857208188966) (lf 3375481) (lf 3375481))) (node (node (lf 26940786663461) (lf 6040502330) (lf 26940786663461) (lf 26940786663461)) (node (lf 123709085573321) (lf 138001058529300) (lf 123709085573321) (lf 123709085573321)) (node (lf 2040055) (lf 8560027917512914272268) (lf 2040055) (lf 2040055)) (node (lf 9329000506) (lf 8191327260602071187536) (lf 9329000506) (lf 9329000506))))) (node (node (node (node (lf 1335429) (lf 6040502283) (lf 1335429) (lf 1335429)) (node (lf 90068884532267569981440010) (lf 1032250) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48933972254741) (lf 138001058545686) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007723) (lf 7674521155976508391444) (lf 1007723) (lf 1007723))) (node (node (lf 7527046286980976582794) (lf 112160655638556) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318457409680) (lf 1026932871938129996) (lf 97318457409680) (lf 97318457409680)) (node (lf 6241820749) (lf 1130507971215212582) (lf 6241820749) (lf 6241820749)) (node (lf 3277089) (lf 8781415873493153955862) (lf 3277089) (lf 3277089))) (node (node (lf 10671546515) (lf 1117004865827602472) (lf 10671546515) (lf 10671546515)) (node (lf 1597507) (lf 8456585302) (lf 1597507) (lf 1597507)) (node (lf 61029942616103) (lf 1103512765085892696) (lf 61029942616103) (lf 61029942616103)) (node (lf 3539285) (lf 1071984262045827104) (lf 3539285) (lf 3539285))) (node (node (lf 53330676293661) (lf 1116987273641639980) (lf 53330676293661) (lf 53330676293661)) (node (lf 113263322349706) (lf 1130514566271811592) (lf 113263322349706) (lf 113263322349706)) (node (lf 13503584176538449985582) (lf 1044936277747367944) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3506559) (lf 8560145030894435418160) (lf 3506559) (lf 3506559)))) (node (node (node (lf 4630814725) (lf 15301640203) (lf 4630814725) (lf 4630814725)) (node (lf 95119232770189) (lf 8412724209487914467392) (lf 95119232770189) (lf 95119232770189)) (node (lf 48934106603593) (lf 1130507970409906202) (lf 48934106603593) (lf 48934106603593)) (node (lf 14093884496544902529118) (lf 828752501322055700) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1695883) (lf 10469687324) (lf 1695883) (lf 1695883)) (node (lf 12819308695) (lf 126457528238156) (lf 12819308695) (lf 12819308695)) (node (lf 15034212558) (lf 1130522265135022122) (lf 15034212558) (lf 15034212558)) (node (lf 3178801) (lf 8560289131788860375062) (lf 3178801) (lf 3178801))) (node (node (lf 50031738724379) (lf 8456454184) (lf 50031738724379) (lf 50031738724379)) (node (lf 97926681115941660810297348) (lf 8456585306) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1908841) (lf 8559955857719852957704) (lf 1908841) (lf 1908841)) (node (lf 3514795) (lf 936849888569327652) (lf 3514795) (lf 3514795))) (node (node (lf 15235080355) (lf 1116987273641803820) (lf 15235080355) (lf 15235080355)) (node (lf 129756131049612) (lf 1130493675819008012) (lf 129756131049612) (lf 129756131049612)) (node (lf 679987) (lf 8781623031379431981064) (lf 679987) (lf 679987)) (node (lf 85770362912779) (lf 1044946176573243466) (lf 85770362912779) (lf 85770362912779)))) (node (node (node (lf 4899282953) (lf 10469310492) (lf 4899282953) (lf 4899282953)) (node (lf 7449485359) (lf 954873077937373256) (lf 7449485359) (lf 7449485359)) (node (lf 6510288969) (lf 138001460477984) (lf 6510288969) (lf 6510288969)) (node (lf 3449251) (lf 972878684514615316) (lf 3449251) (lf 3449251))) (node (node (lf 9731940489) (lf 126454307012636) (lf 9731940489) (lf 9731940489)) (node (lf 16711688377) (lf 14227816532) (lf 16711688377) (lf 16711688377)) (node (lf 123709958062288) (lf 138002266783818) (lf 123709958062288) (lf 123709958062288)) (node (lf 3506491) (lf 936838887815544864) (lf 3506491) (lf 3506491))) (node (node (lf 10478164982626875818004) (lf 864785690750566444) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 57729259970569) (lf 136354743648356) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835899593) (lf 101164196823048) (lf 136904835899593) (lf 136904835899593)) (node (lf 3457387) (lf 828759099599880230) (lf 3457387) (lf 3457387))) (node (node (lf 125355399856260) (lf 1008918473160097850) (lf 125355399856260) (lf 125355399856260)) (node (lf 1827023) (lf 1130488178797658132) (lf 1827023) (lf 1827023)) (node (lf 1728691) (lf 7969660049559096819724) (lf 1728691) (lf 1728691)) (node (lf 94566456066059) (lf 936859778536783940) (lf 94566456066059) (lf 94566456066059)))) (node (node (node (lf 42334217805837) (lf 85770363158556) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040583343) (lf 13422805064) (lf 16040583343) (lf 16040583343)) (node (lf 52232909905995) (lf 1103478676735262756) (lf 52232909905995) (lf 52232909905995)) (node (lf 3293455) (lf 738672804677025814) (lf 3293455) (lf 3293455))) (node (node (lf 14161207443) (lf 94566456066088) (lf 14161207443) (lf 14161207443)) (node (lf 12953575599) (lf 125351037190230) (lf 12953575599) (lf 12953575599)) (node (lf 59930430971941) (lf 138003608223812) (lf 59930430971941) (lf 59930430971941)) (node (lf 3490121) (lf 118759604551712) (lf 3490121) (lf 3490121))) (node (node (lf 4228112411) (lf 900814491930394668) (lf 4228112411) (lf 4228112411)) (node (lf 128107668906121) (lf 1130488177992351752) (lf 128107668906121) (lf 128107668906121)) (node (lf 7315742821) (lf 7674593206973476683784) (lf 7315742821) (lf 7315742821)) (node (lf 3473785) (lf 7969930279830390702118) (lf 3473785) (lf 3473785))) (node (node (lf 57727649128487) (lf 8456421434) (lf 57727649128487) (lf 57727649128487)) (node (lf 123709085524113) (lf 1103496267847827476) (lf 123709085524113) (lf 123709085524113)) (node (lf 206716307161192) (lf 8560054939110678544396) (lf 206716307161192) (lf 206716307161192)) (node (lf 954868683447631936) (lf 8560289168072744091736) (lf 954868683447631936) (lf 954868683447631936)))))) (node (node (node (node (node (lf 90117) (lf 918844280247222279) (lf 90117) (lf 90117)) (node (lf 57727649128457) (lf 136347495645242) (lf 57727649128457) (lf 57727649128457)) (node (lf 1008921229322158224) (lf 1130531059751780372) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 141303956185305) (lf 909828289194442764) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 112709673787525) (lf 864776897476165660) (lf 112709673787525) (lf 112709673787525)) (node (lf 35737416622121) (lf 954875278302806092) (lf 35737416622121) (lf 35737416622121)) (node (lf 104576584825608357357961242) (lf 1130517866685792292) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3490073) (lf 1044917583901622294) (lf 3490073) (lf 3490073))) (node (node (lf 5704491029) (lf 105558888153128) (lf 5704491029) (lf 5704491029)) (node (lf 175926223028272) (lf 1035951066443415638) (lf 175926223028272) (lf 175926223028272)) (node (lf 13134550210374361710628) (lf 1130525565817438282) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3178833) (lf 972881979022753824) (lf 3178833) (lf 3178833))) (node (node (lf 10671579287) (lf 918828889097732140) (lf 10671579287) (lf 10671579287)) (node (lf 58829979623499) (lf 1103473177297993736) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315497005) (lf 8781415865796572561416) (lf 7315497005) (lf 7315497005)) (node (lf 3375485) (lf 972878685991010346) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1335443) (lf 8456421387) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 8265060184905422045248) (lf 1417261) (lf 1417261)) (node (lf 12544200349672429617172) (lf 1130522263792844822) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 208915397443676) (lf 738671705165398036) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 253959) (lf 8265096193911231774748) (lf 253959) (lf 253959)) (node (lf 417811) (lf 112158642487372) (lf 417811) (lf 417811)) (node (lf 53332690034775) (lf 1130517866820010022) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260711) (lf 101165136642070) (lf 3260711) (lf 3260711))) (node (node (lf 2214780937) (lf 14227767336) (lf 2214780937) (lf 2214780937)) (node (lf 1728707) (lf 1035951066443415642) (lf 1728707) (lf 1728707)) (node (lf 128108608643239) (lf 5460866824533992112136) (lf 128108608643239) (lf 128108608643239)) (node (lf 3391835) (lf 7674593222366639472676) (lf 3391835) (lf 3391835))) (node (node (lf 2617548835) (lf 11543461932) (lf 2617548835) (lf 2617548835)) (node (lf 44535388921869) (lf 1130525561388253192) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040706222) (lf 972852292208853000) (lf 16040706222) (lf 16040706222)) (node (lf 918820090991050763) (lf 8781623053369664536624) (lf 918820090991050763) (lf 918820090991050763)))) (node (node (node (lf 11074117765) (lf 16644137080) (lf 11074117765) (lf 11074117765)) (node (lf 130304007577741) (lf 126456722931776) (lf 130304007577741) (lf 130304007577741)) (node (lf 6510288983) (lf 1130525562596212762) (lf 6510288983) (lf 6510288983)) (node (lf 17249018049) (lf 7010510426915794632724) (lf 17249018049) (lf 17249018049))) (node (node (lf 1187857) (lf 85769021243420) (lf 1187857) (lf 1187857)) (node (lf 12819259559) (lf 13691240524) (lf 12819259559) (lf 12819259559)) (node (lf 1843297) (lf 1130507971886301232) (lf 1843297) (lf 1843297)) (node (lf 3326257) (lf 936833390257373210) (lf 3326257) (lf 3326257))) (node (node (lf 85232590957989897410068490) (lf 15301640232) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13826064578) (lf 125359358771296) (lf 13826064578) (lf 13826064578)) (node (lf 66527500754985) (lf 7674521149379438624776) (lf 66527500754985) (lf 66527500754985)) (node (lf 3457381) (lf 7969849213937586257956) (lf 3457381) (lf 3457381))) (node (node (lf 6778298403) (lf 105558888153146) (lf 6778298403) (lf 6778298403)) (node (lf 7449747535) (lf 1130500272888872972) (lf 7449747535) (lf 7449747535)) (node (lf 2007251) (lf 5682263784414951669772) (lf 2007251) (lf 2007251)) (node (lf 327691) (lf 999917876880851032) (lf 327691) (lf 327691)))) (node (node (node (lf 13422895236) (lf 774704904928591900) (lf 13422895236) (lf 13422895236)) (node (lf 7449468967) (lf 13422477384) (lf 7449468967) (lf 7449468967)) (node (lf 136903762026697) (lf 134704670638112) (lf 136903762026697) (lf 136903762026697)) (node (lf 3227913) (lf 7674701299961603538964) (lf 3227913) (lf 3227913))) (node (node (lf 14027202705) (lf 94561892663336) (lf 14027202705) (lf 14027202705)) (node (lf 32439015923739) (lf 9150593983432754987092) (lf 32439015923739) (lf 32439015923739)) (node (lf 6913040483) (lf 134705745166440) (lf 6913040483) (lf 6913040483)) (node (lf 3309887) (lf 936839987327189024) (lf 3309887) (lf 3309887))) (node (node (lf 86321998758028) (lf 94565114003500) (lf 86321998758028) (lf 86321998758028)) (node (lf 12101532530700077006856) (lf 15436071014) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 61030211084363) (lf 6125057697579801018376) (lf 61030211084363) (lf 61030211084363)) (node (lf 3342703) (lf 101166210383910) (lf 3342703) (lf 3342703))) (node (node (lf 88859811084653856798556166) (lf 116554004594746) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 101553310987325458780586000) (lf 1130493676355878932) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523817079) (lf 6272586616372495335436) (lf 8523817079) (lf 8523817079)) (node (lf 116557561364538) (lf 1044953867785797700) (lf 116557561364538) (lf 116557561364538))))) (node (node (node (node (lf 286731) (lf 1008918476045942860) (lf 286731) (lf 286731)) (node (lf 1400875) (lf 15301640250) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 137998775877654) (lf 6107603027) (lf 6107603027)) (node (lf 9445854497302812360920) (lf 7969849200743446724620) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 95118293049477) (lf 900805693421453340) (lf 95118293049477) (lf 95118293049477)) (node (lf 11215841098488869093392) (lf 112156226535500) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6510321755) (lf 1103509463061299236) (lf 6510321755) (lf 6510321755)) (node (lf 3277083) (lf 7674584207470803320854) (lf 3277083) (lf 3277083))) (node (node (lf 117108525670533) (lf 13422362664) (lf 117108525670533) (lf 117108525670533)) (node (lf 141300197744825) (lf 123153758814294) (lf 141300197744825) (lf 141300197744825)) (node (lf 130307766132901) (lf 1103503968455868496) (lf 130307766132901) (lf 130307766132901)) (node (lf 3293521) (lf 936859778536783904) (lf 3293521) (lf 3293521))) (node (node (lf 14966579351) (lf 8412670155297269645356) (lf 14966579351) (lf 14966579351)) (node (lf 99740291179273090748661770) (lf 1103478674856214536) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 130307430383788) (lf 8560081958509419560968) (lf 130307430383788) (lf 130307430383788)) (node (lf 3473789) (lf 101166881472560) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1089541) (lf 9329000538) (lf 1089541) (lf 1089541)) (node (lf 26941055082509) (lf 116561118134336) (lf 26941055082509) (lf 26941055082509)) (node (lf 134154714497172) (lf 1130534358420930582) (lf 134154714497172) (lf 134154714497172)) (node (lf 2105581) (lf 909808493555613716) (lf 2105581) (lf 2105581))) (node (node (lf 81605370723245044590002182) (lf 116558702215196) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 20669939732) (lf 123158993305676) (lf 20669939732) (lf 20669939732)) (node (lf 52232909938767) (lf 1130534359494672422) (lf 52232909938767) (lf 52232909938767)) (node (lf 3457321) (lf 1071957876451164182) (lf 3457321) (lf 3457321))) (node (node (lf 5972959253) (lf 704552) (lf 5972959253) (lf 5972959253)) (node (lf 55530505150531) (lf 123153758814298) (lf 55530505150531) (lf 55530505150531)) (node (lf 15638257831) (lf 7674476113383164837896) (lf 15638257831) (lf 15638257831)) (node (lf 3178845) (lf 8560054952304818077732) (lf 3178845) (lf 3178845))) (node (node (lf 6644129827) (lf 1026915280154820652) (lf 6644129827) (lf 6644129827)) (node (lf 59928820162573) (lf 1130534357481406472) (lf 59928820162573) (lf 59928820162573)) (node (lf 974947) (lf 8560199052099731406856) (lf 974947) (lf 974947)) (node (lf 85771235803164) (lf 111063023042628) (lf 85771235803164) (lf 85771235803164)))) (node (node (node (lf 188423) (lf 85765799608348) (lf 188423) (lf 188423)) (node (lf 1062946280693907596) (lf 12885934144) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 53332287332425) (lf 137999715434528) (lf 53332287332425) (lf 53332287332425)) (node (lf 3219847) (lf 7453250299084138692628) (lf 3219847) (lf 3219847))) (node (node (lf 5435957261) (lf 8412724189696705167388) (lf 5435957261) (lf 5435957261)) (node (lf 16577454231) (lf 1026937269984608340) (lf 16577454231) (lf 16577454231)) (node (lf 53332555800657) (lf 1130517867491098672) (lf 53332555800657) (lf 53332555800657)) (node (lf 3473717) (lf 936849887898239002) (lf 3473717) (lf 3473717))) (node (node (lf 86871821664394) (lf 126452293746728) (lf 86871821664394) (lf 86871821664394)) (node (lf 15436726466) (lf 15033253984) (lf 15436726466) (lf 15436726466)) (node (lf 57731139051561) (lf 828747002958528520) (lf 57731139051561) (lf 57731139051561)) (node (lf 3408231) (lf 1044925280483311652) (lf 3408231) (lf 3408231))) (node (node (lf 6778363941) (lf 1116998268757737530) (lf 6778363941) (lf 6778363941)) (node (lf 14027448523) (lf 1130525561656688652) (lf 14027448523) (lf 14027448523)) (node (lf 2023635) (lf 6272559594774731063308) (lf 2023635) (lf 2023635)) (node (lf 954857684640038923) (lf 1071984267011932264) (lf 954857684640038923) (lf 954857684640038923)))) (node (node (node (lf 352267) (lf 918820090991296540) (lf 352267) (lf 352267)) (node (lf 12819243183) (lf 109959619231816) (lf 12819243183) (lf 12819243183)) (node (lf 136354476007636) (lf 138003608223776) (lf 136354476007636) (lf 136354476007636)) (node (lf 3244301) (lf 1044916484390289428) (lf 3244301) (lf 3244301))) (node (node (lf 1812127763) (lf 94563771711528) (lf 1812127763) (lf 1812127763)) (node (lf 11585104749883086422042) (lf 126458065109076) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15369789635) (lf 1130514569895690302) (lf 15369789635) (lf 15369789635)) (node (lf 3506497) (lf 855780690384781344) (lf 3506497) (lf 3506497))) (node (node (lf 10537304204) (lf 8412580083304722071596) (lf 10537304204) (lf 10537304204)) (node (lf 14027399305) (lf 16644030584) (lf 14027399305) (lf 14027399305)) (node (lf 61030076801067) (lf 7674584199774221926408) (lf 61030076801067) (lf 61030076801067)) (node (lf 3424627) (lf 999900283486847014) (lf 3424627) (lf 3424627))) (node (node (lf 15503515811) (lf 14227767354) (lf 15503515811) (lf 15503515811)) (node (lf 12396644407632368042000) (lf 1103478675661520916) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8523800663) (lf 101164465258508) (lf 8523800663) (lf 8523800663)) (node (lf 9328869434) (lf 8560289160376162697290) (lf 9328869434) (lf 9328869434))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008922874092453972) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90067113590792198824411146) (lf 868410) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1744981) (lf 1130496975025029142) (lf 1744981) (lf 1744981)) (node (lf 9445854496202495295672) (lf 6051207677487115059220) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 6346382602072256233604) (lf 8265060165114212745244) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 106114751766673) (lf 1117004865827684428) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510321749) (lf 1130500274633703462) (lf 6510321749) (lf 6510321749)) (node (lf 3490077) (lf 828753600967917590) (lf 3490077) (lf 3490077))) (node (node (lf 116558702747780) (lf 1026932871938015272) (lf 116558702747780) (lf 116558702747780)) (node (lf 140750441922744) (lf 15435874390) (lf 140750441922744) (lf 140750441922744)) (node (lf 1099008066820260004) (lf 1130534362313244752) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3424597) (lf 1071975465952673824) (lf 3424597) (lf 3424597))) (node (node (lf 2214830097) (lf 1008900880974135340) (lf 2214830097) (lf 2214830097)) (node (lf 927853687049044106) (lf 1130507969201946632) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 69826438291535) (lf 936849886690279432) (lf 69826438291535) (lf 69826438291535)) (node (lf 3383707) (lf 1044936280431722544) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1409392645) (lf 9329164378) (lf 1409392645) (lf 1409392645)) (node (lf 97318390292645) (lf 1008911876090445888) (lf 97318390292645) (lf 97318390292645)) (node (lf 103367511432038939215151126) (lf 1130496975293464602) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826975227967) (lf 1071938082556870676) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1695889) (lf 1008892084881113116) (lf 1695889) (lf 1695889)) (node (lf 12416606375) (lf 125358016593996) (lf 12416606375) (lf 12416606375)) (node (lf 69825364418639) (lf 138000118349866) (lf 69825364418639) (lf 69825364418639)) (node (lf 3391789) (lf 1044917583901917206) (lf 3391789) (lf 3391789))) (node (node (lf 1261056276323008520) (lf 125351037190184) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 55531042086981) (lf 15435874394) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040911015) (lf 828743704423596040) (lf 16040911015) (lf 16040911015)) (node (lf 3408225) (lf 7969786163542802956324) (lf 3408225) (lf 3408225))) (node (node (lf 15235063971) (lf 126455380754476) (lf 15235063971) (lf 15235063971)) (node (lf 129756332400842) (lf 1130485979237498892) (lf 129756332400842) (lf 129756332400842)) (node (lf 1007667) (lf 8781587002582412951560) (lf 1007667) (lf 1007667)) (node (lf 10469212167) (lf 127555697705028) (lf 10469212167) (lf 10469212167)))) (node (node (node (lf 2751537157) (lf 1008892084880736284) (lf 2751537157) (lf 2751537157)) (node (lf 3288719403) (lf 8265060189303468556360) (lf 3288719403) (lf 3288719403)) (node (lf 5973385289) (lf 138000520839200) (lf 5973385289) (lf 5973385289)) (node (lf 3293443) (lf 101165002424340) (lf 3293443) (lf 3293443))) (node (node (lf 3288604689) (lf 1008892086894460956) (lf 3288604689) (lf 3288604689)) (node (lf 1107986675349635222) (lf 1117009263874195540) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 12986944728738600452128) (lf 1130531061630828592) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3391803) (lf 747687700647411744) (lf 3391803) (lf 3391803))) (node (node (lf 51129505521691) (lf 16643981352) (lf 51129505521691) (lf 51129505521691)) (node (lf 44535120437257) (lf 126459138850916) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835916005) (lf 738665108095631368) (lf 136904835916005) (lf 136904835916005)) (node (lf 3342697) (lf 8560289139485441769508) (lf 3342697) (lf 3342697))) (node (node (lf 94569074278532) (lf 13422362682) (lf 94569074278532) (lf 94569074278532)) (node (lf 1695947) (lf 1130485979774369812) (lf 1695947) (lf 1695947)) (node (lf 2056371) (lf 666609715228344332) (lf 2056371) (lf 2056371)) (node (lf 11543085063) (lf 8560226103384309628990) (lf 11543085063) (lf 11543085063)))) (node (node (node (lf 1400971) (lf 1035913683047759900) (lf 1400971) (lf 1400971)) (node (lf 16040452267) (lf 126457259802696) (lf 16040452267) (lf 16040452267)) (node (lf 52233044189259) (lf 1103473179177041956) (lf 52233044189259) (lf 52233044189259)) (node (lf 3211535) (lf 8560226080294565445652) (lf 3211535) (lf 3211535))) (node (node (lf 14161191059) (lf 94565113888808) (lf 14161191059) (lf 14161191059)) (node (lf 96114251527134608856825886) (lf 136353669906516) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1035953273856082082) (lf 1130531062570352702) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3195205) (lf 104465953177632) (lf 3195205) (lf 3195205))) (node (node (lf 4228128799) (lf 864785694911365164) (lf 4228128799) (lf 4228128799)) (node (lf 128107668971721) (lf 1130484879457419272) (lf 128107668971721) (lf 128107668971721)) (node (lf 109412288167125515646877738) (lf 8781388844198808289288) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3408249) (lf 7969849215037097885734) (lf 3408249) (lf 3408249))) (node (node (lf 22542605918217) (lf 123151745466426) (lf 22542605918217) (lf 22542605918217)) (node (lf 123709085556937) (lf 1130507970007253012) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023655) (lf 828753600296828940) (lf 2023655) (lf 2023655)) (node (lf 475147) (lf 8560262142076933308496) (lf 475147) (lf 475147))))) (node (node (node (node (lf 1597573) (lf 123154631229526) (lf 1597573) (lf 1597573)) (node (lf 783720904639398026) (lf 7822320312737077985344) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12544200349672429731908) (lf 1130507970141470742) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1007707) (lf 7969669061156398088212) (lf 1007707) (lf 1007707))) (node (node (lf 7527046286980775231620) (lf 9150503880653881835548) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105564995960976) (lf 1035940071327088716) (lf 105564995960976) (lf 105564995960976)) (node (lf 6241820701) (lf 134701315031078) (lf 6241820701) (lf 6241820701)) (node (lf 3293473) (lf 7010555464011580047382) (lf 3293473) (lf 3293473))) (node (node (lf 10604437650) (lf 116554004594728) (lf 10604437650) (lf 10604437650)) (node (lf 5033730115) (lf 16643981398) (lf 5033730115) (lf 5033730115)) (node (lf 61029808365607) (lf 1130534362850115672) (lf 61029808365607) (lf 61029808365607)) (node (lf 3359063) (lf 6494001601647080685604) (lf 3359063) (lf 3359063))) (node (node (lf 4362346513) (lf 94566456410156) (lf 4362346513) (lf 4362346513)) (node (lf 1679437) (lf 1103496267042521096) (lf 1679437) (lf 1679437)) (node (lf 13503584176538181550126) (lf 1071957875511640072) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3539327) (lf 972874282441408560) (lf 3539327) (lf 3539327)))) (node (node (node (lf 9463472261) (lf 15435874315) (lf 9463472261) (lf 9463472261)) (node (lf 130303739125925) (lf 123158187999296) (lf 130303739125925) (lf 130303739125925)) (node (lf 66526426882133) (lf 137999044608026) (lf 66526426882133) (lf 66526426882133)) (node (lf 14093884496544902529086) (lf 7010501419716539875348) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1433759) (lf 1116978477548617756) (lf 1433759) (lf 1433759)) (node (lf 16577454265) (lf 13691076684) (lf 16577454265) (lf 16577454265)) (node (lf 15034212510) (lf 1130525563669954602) (lf 15034212510) (lf 15034212510)) (node (lf 3211569) (lf 8781650060673777647638) (lf 3211569) (lf 3211569))) (node (node (lf 50031738740763) (lf 1026943867054456872) (lf 50031738740763) (lf 50031738740763)) (node (lf 97926681115943860034904068) (lf 16643981402) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 66527500755045) (lf 675614713043927048) (lf 66527500755045) (lf 66527500755045)) (node (lf 3539297) (lf 972878685588357156) (lf 3539297) (lf 3539297))) (node (node (lf 12013887651) (lf 94566456573996) (lf 12013887651) (lf 12013887651)) (node (lf 129756332400780) (lf 1103473177566429196) (lf 129756332400780) (lf 129756332400780)) (node (lf 13651140118577370775602) (lf 8560289124092278980616) (lf 13651140118577370775602) (lf 13651140118577370775602)) (node (lf 94560953106439) (lf 1071967774337515594) (lf 94560953106439) (lf 94560953106439)))) (node (node (node (lf 79791760605864921497911300) (lf 1116978477548240924) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3154468903) (lf 8265096218100487585864) (lf 3154468903) (lf 3154468903)) (node (lf 8120967257) (lf 16844881952) (lf 8120967257) (lf 8120967257)) (node (lf 3514795) (lf 999900282278887444) (lf 3514795) (lf 3514795))) (node (node (lf 11879456909) (lf 10469851164) (lf 11879456909) (lf 11879456909)) (node (lf 16644571321) (lf 1117009263874228308) (lf 16644571321) (lf 16644571321)) (node (lf 140752589668568) (lf 138002669437008) (lf 140752589668568) (lf 140752589668568)) (node (lf 3522875) (lf 972867685371379744) (lf 3522875) (lf 3522875))) (node (node (lf 10478164982626875817996) (lf 900814488306401324) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 57730333810761) (lf 15301853284) (lf 57730333810761) (lf 57730333810761)) (node (lf 136355080093924) (lf 936823494652723208) (lf 136355080093924) (lf 136355080093924)) (node (lf 3539307) (lf 7674638259462424887334) (lf 3539307) (lf 3539307))) (node (node (lf 1026915284114751620) (lf 112157300195386) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1958095) (lf 134700106776596) (lf 1958095) (lf 1958095)) (node (lf 9224480056518695862450) (lf 8191020978444014092300) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 105562444922938) (lf 1044946171204288580) (lf 105562444922938) (lf 105562444922938)))) (node (node (node (lf 80999653353768227677749252) (lf 7527136358968959959068) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8781505959783715651750) (lf 954875277229064268) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232909905947) (lf 1130500274499485732) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326223) (lf 792716001010778134) (lf 3326223) (lf 3326223))) (node (node (lf 12013756563) (lf 6040272936) (lf 12013756563) (lf 12013756563)) (node (lf 12953575583) (lf 7114276950) (lf 12953575583) (lf 12953575583)) (node (lf 57731139018789) (lf 134705744511044) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162443) (lf 122058139484192) (lf 3162443) (lf 3162443))) (node (node (lf 6375596059) (lf 7822338316140471222316) (lf 6375596059) (lf 6375596059)) (node (lf 1044953874766045320) (lf 134699301470216) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 7315742797) (lf 7969741112153366380552) (lf 7315742797) (lf 7315742797)) (node (lf 3506553) (lf 8560226090190170095654) (lf 3506553) (lf 3506553))) (node (node (lf 57727112241161) (lf 123151745499194) (lf 57727112241161) (lf 57727112241161)) (node (lf 1008921229322191048) (lf 1130517865612050452) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 206716307161176) (lf 828759097855049740) (lf 206716307161176) (lf 206716307161176)) (node (lf 105562445103168) (lf 8781695136252470034526) (lf 105562445103168) (lf 105562445103168)))))) (node (node (node (node (node (lf 286725) (lf 112155958018059) (lf 286725) (lf 286725)) (node (lf 10920940892388331929636) (lf 8456454202) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1008921229187940496) (lf 1130534358286712852) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 141303956185273) (lf 936849886958714892) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 95118293082253) (lf 105563585773596) (lf 95118293082253) (lf 95118293082253)) (node (lf 35737416605737) (lf 116561923440716) (lf 35737416605737) (lf 35737416605737)) (node (lf 104576584825608357357895706) (lf 1103500666968145956) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3522841) (lf 1071939182068498454) (lf 3522841) (lf 3522841))) (node (node (lf 696341) (lf 105559156588584) (lf 696341) (lf 696341)) (node (lf 175926223028256) (lf 123152416637014) (lf 175926223028256) (lf 175926223028256)) (node (lf 13134568224772871192612) (lf 1130531063375659082) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3211601) (lf 1044939574134423584) (lf 3211601) (lf 3211601))) (node (node (lf 12819095707) (lf 112161729380396) (lf 12819095707) (lf 12819095707)) (node (lf 58829979639883) (lf 1130494775062216712) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906676941) (lf 828759097586614280) (lf 15906676941) (lf 15906676941)) (node (lf 3391869) (lf 1044936280029069354) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1597587) (lf 123154631229530) (lf 1597587) (lf 1597587)) (node (lf 26941055131685) (lf 112163071557696) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311307530389) (lf 1130525562327777302) (lf 119311307530389) (lf 119311307530389)) (node (lf 2105595) (lf 765693303332274196) (lf 2105595) (lf 2105595))) (node (node (lf 385055) (lf 8412670146501176623132) (lf 385055) (lf 385055)) (node (lf 1466531) (lf 8412724216084984234060) (lf 1466531) (lf 1466531)) (node (lf 53332690034767) (lf 1130522264866586662) (lf 53332690034767) (lf 53332690034767)) (node (lf 3309863) (lf 936849887629803542) (lf 3309863) (lf 3309863))) (node (node (lf 5972959255) (lf 1117009263874179112) (lf 5972959255) (lf 5972959255)) (node (lf 1859779) (lf 123152416637018) (lf 1859779) (lf 1859779)) (node (lf 16040927463) (lf 828739306377019400) (lf 16040927463) (lf 16040927463)) (node (lf 3440987) (lf 7969741127546529169444) (lf 3440987) (lf 3440987))) (node (node (lf 2885984291) (lf 8412724198492798189612) (lf 2885984291) (lf 2885984291)) (node (lf 51132458688581) (lf 1103509461182251016) (lf 51132458688581) (lf 51132458688581)) (node (lf 131407076245678) (lf 999873890375729160) (lf 131407076245678) (lf 131407076245678)) (node (lf 954848888546885639) (lf 8781695110963702595632) (lf 954848888546885639) (lf 954848888546885639)))) (node (node (node (lf 11074183301) (lf 1032203) (lf 11074183301) (lf 11074183301)) (node (lf 130303739076749) (lf 12885770304) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526426882121) (lf 1130531060154433562) (lf 66526426882121) (lf 66526426882121)) (node (lf 17248821441) (lf 7674593213570546450452) (lf 17248821441) (lf 17248821441))) (node (node (lf 1140957193) (lf 10469720092) (lf 1140957193) (lf 1140957193)) (node (lf 12819259543) (lf 1117004866230616140) (lf 12819259543) (lf 12819259543)) (node (lf 53332690018385) (lf 134701986119728) (lf 53332690018385) (lf 53332690018385)) (node (lf 3375413) (lf 828753601236353050) (lf 3375413) (lf 3375413))) (node (node (lf 711654513434574986) (lf 1117018059967332392) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 126457663258818) (lf 9150612004428334268512) (lf 126457663258818) (lf 126457663258818)) (node (lf 57731273269289) (lf 7969669054559328321544) (lf 57731273269289) (lf 57731273269289)) (node (lf 3506533) (lf 8191210142822503530532) (lf 3506533) (lf 3506533))) (node (node (lf 3020234789) (lf 105559156588602) (lf 3020234789) (lf 3020234789)) (node (lf 6375989323) (lf 1130507969470382092) (lf 6375989323) (lf 6375989323)) (node (lf 2007219) (lf 666609712812425228) (lf 2007219) (lf 2007219)) (node (lf 1138728) (lf 1044953873154637912) (lf 1138728) (lf 1138728)))) (node (node (node (lf 13422952585) (lf 774704906270769180) (lf 13422952585) (lf 13422952585)) (node (lf 7449600047) (lf 1117002666804428872) (lf 7449600047) (lf 7449600047)) (node (lf 136904298930377) (lf 118755510911008) (lf 136904298930377) (lf 136904298930377)) (node (lf 3293449) (lf 7969849205141493235732) (lf 3293449) (lf 3293449))) (node (node (lf 936845489248239752) (lf 864785690750451752) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 11585104751532957909034) (lf 1008922873220038740) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7181475939) (lf 138004280049768) (lf 7181475939) (lf 7181475939)) (node (lf 3350935) (lf 1044926379994693664) (lf 3350935) (lf 3350935))) (node (node (lf 10537353364) (lf 11543199788) (lf 10537353364) (lf 10537353364)) (node (lf 99135754527527676485861384) (lf 1117019159881777254) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 61030211084331) (lf 6272631650169745866760) (lf 61030211084331) (lf 61030211084331)) (node (lf 3482023) (lf 909828290939273254) (lf 3482023) (lf 3482023))) (node (node (lf 10847144907794660253702) (lf 116554273030202) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12396576851988690042896) (lf 1103473178103300116) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8121147495) (lf 828747003226963980) (lf 8121147495) (lf 8121147495)) (node (lf 5771837451) (lf 1044957166320730180) (lf 5771837451) (lf 5771837451))))) (node (node (node (node (lf 286739) (lf 13690830859) (lf 286739) (lf 286739)) (node (lf 58827831877675) (lf 1117018059967332410) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107619411) (lf 1103472078725873686) (lf 6107619411) (lf 6107619411)) (node (lf 9445854497302812360888) (lf 8560145011103226118156) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 112710479093893) (lf 109961632350236) (lf 112710479093893) (lf 112710479093893)) (node (lf 11215908654132681342992) (lf 1008918473160179788) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6241869909) (lf 1130534359360454692) (lf 6241869909) (lf 6241869909)) (node (lf 3293467) (lf 7969732112650693017622) (lf 3293467) (lf 3293467))) (node (node (lf 85771907383428) (lf 112155958018088) (lf 85771907383428) (lf 85771907383428)) (node (lf 141300197695665) (lf 15301640278) (lf 141300197695665) (lf 141300197695665)) (node (lf 1099008067021611234) (lf 1130525566220091472) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3342673) (lf 999913472794427424) (lf 3342673) (lf 3342673))) (node (node (lf 14966841503) (lf 954857686116761644) (lf 14966841503) (lf 14966841503)) (node (lf 99740291233317385855918090) (lf 1130500272620437512) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1957999) (lf 8781442887394336833544) (lf 1957999) (lf 1957999)) (node (lf 3506557) (lf 909828291610361904) (lf 3506557) (lf 3506557)))) (node (node (node (lf 872488965) (lf 737287) (lf 872488965) (lf 872488965)) (node (lf 11068532859376786292772) (lf 954868682575216704) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 134154915848340) (lf 137999044313114) (lf 134154915848340) (lf 134154915848340)) (node (lf 2007277) (lf 936830091722489876) (lf 2007277) (lf 2007277))) (node (node (lf 1187979) (lf 9150539909450900865052) (lf 1187979) (lf 1187979)) (node (lf 169328146415636) (lf 9150593979034708475980) (lf 169328146415636) (lf 169328146415636)) (node (lf 69825364451415) (lf 1130500274902138922) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195179) (lf 7674701301061115166742) (lf 3195179) (lf 3195179))) (node (node (lf 5972860937) (lf 136347495612456) (lf 5972860937) (lf 5972860937)) (node (lf 46734412161093) (lf 125351439925338) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911075) (lf 5534689829625983565832) (lf 16040911075) (lf 16040911075)) (node (lf 3277151) (lf 828759099465662500) (lf 3277151) (lf 3277151))) (node (node (lf 11208532131) (lf 125355869110316) (lf 11208532131) (lf 11208532131)) (node (lf 114912724082829) (lf 1103463281961631756) (lf 114912724082829) (lf 114912724082829)) (node (lf 974931) (lf 7969930263337716285448) (lf 974931) (lf 974931)) (node (lf 85767946993675) (lf 114361557975108) (lf 85767946993675) (lf 85767946993675)))) (node (node (node (lf 319495) (lf 918820090991149084) (lf 319495) (lf 319495)) (node (lf 1062944631225090188) (lf 1116998269160849472) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 66526963769429) (lf 134701314785312) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227907) (lf 7010555462912068419604) (lf 3227907) (lf 3227907))) (node (node (lf 2214731785) (lf 1008892085552283676) (lf 2214731785) (lf 2214731785)) (node (lf 855785096216887446) (lf 1035944469373567060) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 53332287299617) (lf 1103500667773452336) (lf 53332287299617) (lf 53332287299617)) (node (lf 3506485) (lf 936833390257668122) (lf 3506485) (lf 3506485))) (node (node (lf 1286173) (lf 868392) (lf 1286173) (lf 1286173)) (node (lf 1646665) (lf 136354475212896) (lf 1646665) (lf 1646665)) (node (lf 66527500509225) (lf 693629113969360904) (lf 66527500509225) (lf 66527500509225)) (node (lf 3457383) (lf 7969930278730879074340) (lf 3457383) (lf 3457383))) (node (node (lf 6778298373) (lf 105561572507706) (lf 6778298373) (lf 6778298373)) (node (lf 1712335) (lf 1103509461450686476) (lf 1712335) (lf 1712335)) (node (lf 2023603) (lf 6493920523659648335884) (lf 2023603) (lf 2023603)) (node (lf 94563771711499) (lf 972881979022803006) (lf 94563771711499) (lf 94563771711499)))) (node (node (node (lf 614411) (lf 954848888547131420) (lf 614411) (lf 614411)) (node (lf 16040468655) (lf 123158724870216) (lf 16040468655) (lf 16040468655)) (node (lf 136354006204616) (lf 134705744511008) (lf 136354006204616) (lf 136354006204616)) (node (lf 3293453) (lf 7674755343157132083220) (lf 3293453) (lf 3293453))) (node (node (lf 10134659219) (lf 94564040146984) (lf 10134659219) (lf 10134659219)) (node (lf 1564735) (lf 14227947604) (lf 1564735) (lf 1564735)) (node (lf 15369789603) (lf 1130517868430622782) (lf 15369789603) (lf 15369789603)) (node (lf 3522881) (lf 936845484885409824) (lf 3522881) (lf 3522881))) (node (node (lf 1302559) (lf 864785693569187884) (lf 1302559) (lf 1302559)) (node (lf 15638143177) (lf 1103458883646619656) (lf 15638143177) (lf 15638143177)) (node (lf 61030076604459) (lf 7969732104954111623176) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539315) (lf 1044936279760633894) (lf 3539315) (lf 3539315))) (node (node (lf 15503581351) (lf 1117009263874179130) (lf 15503581351) (lf 15503581351)) (node (lf 114912858317001) (lf 1130500273425743892) (lf 114912858317001) (lf 114912858317001)) (node (lf 7986798679) (lf 909804095509102604) (lf 7986798679) (lf 7986798679)) (node (lf 123154631229498) (lf 8781650089261079969866) (lf 123154631229498) (lf 123154631229498))))) (node (node (node (node (lf 1138821) (lf 14227767307) (lf 1138821) (lf 1138821)) (node (lf 90068884478223274941366282) (lf 8456585274) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51132995624981) (lf 1130500273559961622) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056315) (lf 828744804740546580) (lf 2056315) (lf 2056315))) (node (node (lf 7526974222789667537028) (lf 8486421093999130017820) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 864788446912544912) (lf 112158642454604) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510321741) (lf 134702523793446) (lf 6510321741) (lf 6510321741)) (node (lf 3522845) (lf 7010510428015306260502) (lf 3522845) (lf 3522845))) (node (node (lf 1237015) (lf 112157300195368) (lf 1237015) (lf 1237015)) (node (lf 140750441922736) (lf 126452293746774) (lf 140750441922736) (lf 140750441922736)) (node (lf 1099008067021611172) (lf 1103503968992739416) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3473749) (lf 1044957166320730144) (lf 3473749) (lf 3473749))) (node (node (lf 4362346525) (lf 1035922479141011500) (lf 4362346525) (lf 4362346525)) (node (lf 113263389532298) (lf 134699301765128) (lf 113263389532298) (lf 113263389532298)) (node (lf 13503584176538450182190) (lf 972878683709308936) (lf 13503584176538450182190) (lf 13503584176538450182190)) (node (lf 3408255) (lf 1071957878195994672) (lf 3408255) (lf 3408255)))) (node (node (node (lf 2483134469) (lf 15033171979) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292621) (lf 12885639232) (lf 97318390292621) (lf 97318390292621)) (node (lf 1777753) (lf 1130500273828397082) (lf 1777753) (lf 1777753)) (node (lf 69826975096895) (lf 6272631656766815633428) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1302667) (lf 1026906483659030556) (lf 1302667) (lf 1302667)) (node (lf 12416606359) (lf 9150611993433217990732) (lf 12416606359) (lf 12416606359)) (node (lf 105784551419033653416149022) (lf 1130514568553513002) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3440941) (lf 8560226081394077073430) (lf 3440941) (lf 3440941))) (node (node (lf 1269787) (lf 7114276904) (lf 1269787) (lf 1269787)) (node (lf 97926090784102505085681668) (lf 868442) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577781927) (lf 7674512142180183867400) (lf 16577781927) (lf 16577781927)) (node (lf 3440993) (lf 8560081973902582349860) (lf 3440993) (lf 3440993))) (node (node (lf 11476983971) (lf 1035922480751755308) (lf 11476983971) (lf 11476983971)) (node (lf 114362968260748) (lf 1130488178260787212) (lf 114362968260748) (lf 114362968260748)) (node (lf 811091) (lf 8191327221019652587528) (lf 811091) (lf 811091)) (node (lf 10469212171) (lf 936859785516154954) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 2751602697) (lf 1026906483658653724) (lf 2751602697) (lf 2751602697)) (node (lf 3288719399) (lf 8412634141893413404744) (lf 3288719399) (lf 3288719399)) (node (lf 8120901717) (lf 16443179040) (lf 8120901717) (lf 8120901717)) (node (lf 3318163) (lf 909828289731313684) (lf 3318163) (lf 3318163))) (node (node (lf 5436088337) (lf 1026906484061798428) (lf 5436088337) (lf 5436088337)) (node (lf 1107989974287171734) (lf 1008922871206723668) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 12986944727638820388896) (lf 1130534360165761072) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3440955) (lf 101166075904032) (lf 3440955) (lf 3440955))) (node (node (lf 15944730714125) (lf 1032232) (lf 15944730714125) (lf 15944730714125)) (node (lf 57730333745221) (lf 15301689444) (lf 57730333745221) (lf 57730333745221)) (node (lf 128108608659657) (lf 747672307484590088) (lf 128108608659657) (lf 128108608659657)) (node (lf 3391851) (lf 8781695104366632828964) (lf 3391851) (lf 3391851))) (node (node (lf 125355869642914) (lf 954875276826345530) (lf 125355869642914) (lf 125355869642914)) (node (lf 14966972619) (lf 1103466581033435156) (lf 14966972619) (lf 14966972619)) (node (lf 1859795) (lf 7453151215494289850380) (lf 1859795) (lf 1859795)) (node (lf 11543085067) (lf 8560262132181328658494) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 1663115) (lf 85769020981276) (lf 1663115) (lf 1663115)) (node (lf 12819226791) (lf 13422641224) (lf 12819226791) (lf 12819226791)) (node (lf 52233044189211) (lf 1130494776941264932) (lf 52233044189211) (lf 52233044189211)) (node (lf 3244303) (lf 8781587009179482718228) (lf 3244303) (lf 3244303))) (node (node (lf 10403111059) (lf 11543085096) (lf 10403111059) (lf 10403111059)) (node (lf 11732696719620923834398) (lf 14228111444) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1876069) (lf 1130534361105285182) (lf 1876069) (lf 1876069)) (node (lf 3227973) (lf 12348588064) (lf 3227973) (lf 3227973))) (node (node (lf 6375612447) (lf 900814489246040108) (lf 6375612447) (lf 6375612447)) (node (lf 119311039013001) (lf 1103464381204840456) (lf 119311039013001) (lf 119311039013001)) (node (lf 109412288176132714901618730) (lf 6494001586253917896712) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3424633) (lf 8191210143922015158310) (lf 3424633) (lf 3424633))) (node (node (lf 57727112241189) (lf 704570) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912724066449) (lf 134700107071508) (lf 114912724066449) (lf 114912724066449)) (node (lf 2039929) (lf 7453232280287582666764) (lf 2039929) (lf 2039929)) (node (lf 1138746) (lf 8560289163674697580624) (lf 1138746) (lf 1138746))))) (node (node (node (node (lf 1204363) (lf 7114244107) (lf 1204363) (lf 1204363)) (node (lf 95669055742090) (lf 900825484362317888) (lf 95669055742090) (lf 95669055742090)) (node (lf 12544200349672429731860) (lf 1130514567211335702) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1007675) (lf 8559964871516177481748) (lf 1007675) (lf 1007675))) (node (node (lf 253969) (lf 918820094346887196) (lf 253969) (lf 253969)) (node (lf 105564995944592) (lf 112157300310092) (lf 105564995944592) (lf 105564995944592)) (node (lf 6241755165) (lf 137999849914406) (lf 6241755165) (lf 6241755165)) (node (lf 3162407) (lf 7674638250666331865110) (lf 3162407) (lf 3162407))) (node (node (lf 2214780949) (lf 116554273030184) (lf 2214780949) (lf 2214780949)) (node (lf 5570650179) (lf 1032278) (lf 5570650179) (lf 5570650179)) (node (lf 65428391780391) (lf 1130534363252768862) (lf 65428391780391) (lf 65428391780391)) (node (lf 3424599) (lf 828753601907441700) (lf 3424599) (lf 3424599))) (node (node (lf 6510092321) (lf 1008900880974168108) (lf 6510092321) (lf 6510092321)) (node (lf 44535388921925) (lf 1130517864806744072) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040902862) (lf 7969849198544423469064) (lf 16040902862) (lf 16040902862)) (node (lf 774704900767711243) (lf 7969930285327948841008) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 10000343173) (lf 868363) (lf 10000343173) (lf 10000343173)) (node (lf 130303739125901) (lf 1008911878103760960) (lf 130303739125901) (lf 130303739125901)) (node (lf 5973401685) (lf 1130514567479771162) (lf 5973401685) (lf 5973401685)) (node (lf 14093884496544902398014) (lf 7674584206371291693076) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1695903) (lf 85770363387932) (lf 1695903) (lf 1695903)) (node (lf 12416508055) (lf 1117004865827848268) (lf 12416508055) (lf 12416508055)) (node (lf 123160269275294) (lf 1103509463463952426) (lf 123160269275294) (lf 123160269275294)) (node (lf 3244337) (lf 738675003700281370) (lf 3244337) (lf 3244337))) (node (node (lf 85231410240267290920763402) (lf 1035951066443415592) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13893181635) (lf 1032282) (lf 13893181635) (lf 13893181635)) (node (lf 57731273498697) (lf 6051207670890045292552) (lf 57731273498697) (lf 57731273498697)) (node (lf 3375461) (lf 1044936279626416164) (lf 3375461) (lf 3375461))) (node (node (lf 15235113123) (lf 136350985551916) (lf 15235113123) (lf 15235113123)) (node (lf 1695823) (lf 1130494775330652172) (lf 1695823) (lf 1695823)) (node (lf 2023669) (lf 8781650052977196253192) (lf 2023669) (lf 2023669)) (node (lf 94560953106443) (lf 972891881070067792) (lf 94560953106443) (lf 94560953106443)))) (node (node (node (lf 9664798852) (lf 7527046286976412385308) (lf 9664798852) (lf 9664798852)) (node (lf 4228243499) (lf 116561655005256) (lf 4228243499) (lf 4228243499)) (node (lf 8120901705) (lf 138002265882656) (lf 8120901705) (lf 8120901705)) (node (lf 3383707) (lf 1044936278552674324) (lf 3383707) (lf 3383707))) (node (node (lf 14026940557) (lf 85770363551772) (lf 14026940557) (lf 14026940557)) (node (lf 34638576115755) (lf 8412724220483030745172) (lf 34638576115755) (lf 34638576115755)) (node (lf 140752589668560) (lf 118759604838488) (lf 140752589668560) (lf 140752589668560)) (node (lf 3211583) (lf 999889283538255904) (lf 3211583) (lf 3211583))) (node (node (lf 10478164980977407000588) (lf 918828887084318764) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 48933703852041) (lf 1117018060370149476) (lf 48933703852041) (lf 48933703852041)) (node (lf 128108541542600) (lf 972852292208558088) (lf 128108541542600) (lf 128108541542600)) (node (lf 3162479) (lf 7969786164642314584102) (lf 3162479) (lf 3162479))) (node (node (lf 125355869642884) (lf 13690830906) (lf 125355869642884) (lf 125355869642884)) (node (lf 16040845519) (lf 81372115107860) (lf 16040845519) (lf 16040845519)) (node (lf 2040053) (lf 8559955859918876213260) (lf 2040053) (lf 2040053)) (node (lf 109955995090955) (lf 972891874627551300) (lf 109955995090955) (lf 109955995090955)))) (node (node (node (lf 81000833945388945089052676) (lf 7822284264148849655836) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1450033) (lf 8265096220299510841420) (lf 1450033) (lf 1450033)) (node (lf 52232909840411) (lf 138001058660388) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227927) (lf 101165136347158) (lf 3227927) (lf 3227927))) (node (node (lf 14161240211) (lf 7114014760) (lf 14161240211) (lf 14161240211)) (node (lf 105565935485086) (lf 737366) (lf 105565935485086) (lf 105565935485086)) (node (lf 59930162274341) (lf 138004682096708) (lf 59930162274341) (lf 59930162274341)) (node (lf 3195211) (lf 127555697704992) (lf 3195211) (lf 3195211))) (node (node (lf 4228112407) (lf 918828888023990316) (lf 4228112407) (lf 4228112407)) (node (lf 1663051) (lf 137997836353544) (lf 1663051) (lf 1663051)) (node (lf 7315742765) (lf 8191102041038283653128) (lf 7315742765) (lf 7315742765)) (node (lf 3539321) (lf 8560289140584953397286) (lf 3539321) (lf 3539321))) (node (node (lf 26940786647049) (lf 125351037190202) (lf 26940786647049) (lf 26940786647049)) (node (lf 8265082710607389065360) (lf 1103500665894404116) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 206716307046488) (lf 7453277316283856453644) (lf 206716307046488) (lf 206716307046488)) (lf 12885426187))))) (node (node (node (node (node (lf 548869) (lf 112156226453515) (lf 548869) (lf 548869)) (node (lf 10920940888539839889416) (lf 15033172026) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1728595) (lf 1130488178931875862) (lf 1728595) (lf 1728595)) (node (lf 141303956054201) (lf 1044936278015803404) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 112710479126669) (lf 864776898818342940) (lf 112710479126669) (lf 112710479126669)) (node (lf 35737416572945) (lf 9150539935839179931724) (lf 35737416572945) (lf 35737416572945)) (node (lf 104576584816600607743361050) (lf 1130522264732368932) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3162395) (lf 828752501456273430) (lf 3162395) (lf 3162395))) (node (node (lf 5704491029) (lf 1026926274868150312) (lf 5704491029) (lf 5704491029)) (node (lf 175926222913568) (lf 15033172054) (lf 175926222913568) (lf 175926222913568)) (node (lf 13134568226422339960868) (lf 1130534361910591562) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3244369) (lf 122052099473440) (lf 3244369) (lf 3244369))) (node (node (lf 14966579355) (lf 9150503889449974857772) (lf 14966579355) (lf 14966579355)) (node (lf 58829979607107) (lf 1103475376321282056) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906676909) (lf 7674638242969750470664) (lf 15906676909) (lf 15906676909)) (node (lf 3416479) (lf 7969903260431649685546) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597603) (lf 125351037190155) (lf 1597603) (lf 1597603)) (node (lf 26941055131661) (lf 918839885556187200) (lf 26941055131661) (lf 26941055131661)) (node (lf 134154915848402) (lf 1103509462121775126) (lf 134154915848402) (lf 134154915848402)) (node (lf 2056429) (lf 101165002129428) (lf 2056429) (lf 2056429))) (node (node (lf 647199) (lf 8486457122796149047324) (lf 647199) (lf 647199)) (node (lf 1466515) (lf 8486511192379956658252) (lf 1466515) (lf 1466515)) (node (lf 69825498701915) (lf 1130525563401519142) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326247) (lf 999900282413105174) (lf 3326247) (lf 3326247))) (node (node (lf 5972877321) (lf 123151745466408) (lf 5972877321) (lf 5972877321)) (node (lf 14161633475) (lf 15033172058) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777063) (lf 630578719186059272) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490139) (lf 8191102056431446442020) (lf 3490139) (lf 3490139))) (node (node (lf 2886000675) (lf 123156845821996) (lf 2886000675) (lf 2886000675)) (node (lf 42336231399437) (lf 1130531058946473992) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407076245678) (lf 1044909887320522760) (lf 131407076245678) (lf 131407076245678)) (node (lf 954848888546885643) (lf 936853188446388286) (lf 954848888546885643) (lf 954848888546885643)))) (node (node (node (lf 738671712145571973) (lf 1138814) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 792728653582860428) (lf 105561572851776) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5973401673) (lf 1130534358689366042) (lf 5973401673) (lf 5973401673)) (node (lf 3187075) (lf 7969741118750436147220) (lf 3187075) (lf 3187075))) (node (node (lf 2214731789) (lf 1116978477548650524) (lf 2214731789) (lf 2214731789)) (node (lf 12013854871) (lf 116554273046612) (lf 12013854871) (lf 12013854871)) (node (lf 53332690018337) (lf 1130514568956166192) (lf 53332690018337) (lf 53332690018337)) (node (lf 3391797) (lf 7453250302382673575962) (lf 3391797) (lf 3391797))) (node (node (lf 86871888846986) (lf 125352782102568) (lf 86871888846986) (lf 86871888846986)) (node (lf 15436677314) (lf 126458870415456) (lf 15436677314) (lf 15436677314)) (node (lf 66527500738633) (lf 8559964864919107715080) (lf 66527500738633) (lf 66527500738633)) (node (lf 3539301) (lf 8560145024297365651492) (lf 3539301) (lf 3539301))) (node (node (lf 55528357437477) (lf 105560230330426) (lf 55528357437477) (lf 55528357437477)) (node (lf 7449731147) (lf 1130514566540247052) (lf 7449731147) (lf 7449731147)) (node (lf 2056439) (lf 6051198665889813790732) (lf 2056439) (lf 2056439)) (node (lf 136348770959400) (lf 1071975470918910040) (lf 136348770959400) (lf 136348770959400)))) (node (node (node (lf 106507) (lf 864776894657544220) (lf 106507) (lf 106507)) (node (lf 11879702699) (lf 109958277054536) (lf 11879702699) (lf 11879702699)) (node (lf 1117015867454554312) (lf 138003205521440) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3178765) (lf 8560145015501272629268) (lf 3178765) (lf 3178765))) (node (node (lf 1204243) (lf 918828887084204072) (lf 1204243) (lf 1204243)) (node (lf 11585104751532957909018) (lf 125358553464916) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7181492323) (lf 138004682702958) (lf 7181492323) (lf 7181492323)) (node (lf 3408193) (lf 909820588183601184) (lf 3408193) (lf 3408193))) (node (node (lf 10537353356) (lf 1116987273641410604) (lf 10537353356) (lf 10537353356)) (node (lf 14564335817) (lf 16643981418) (lf 14564335817) (lf 14564335817)) (node (lf 59930564976683) (lf 6493992579054663139336) (lf 59930564976683) (lf 59930564976683)) (node (lf 3359091) (lf 936849888703545382) (lf 3359091) (lf 3359091))) (node (node (lf 10847144907794593103878) (lf 1035944469373550650) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12396644407632502292496) (lf 1130494775867523092) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8121147479) (lf 7453178237092054122508) (lf 8121147479) (lf 8121147479)) (node (lf 9328836666) (lf 1071984262045827140) (lf 9328836666) (lf 9328836666))))) (node (node (node (node (lf 548883) (lf 1117004867103031372) (lf 548883) (lf 548883)) (node (lf 58827831894059) (lf 125352782102586) (lf 58827831894059) (lf 58827831894059)) (node (lf 14295916739) (lf 1130493676490096662) (lf 14295916739) (lf 14295916739)) (node (lf 9445854497302812229816) (lf 972854491232108556) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 112711552835717) (lf 918820091662532636) (lf 112711552835717) (lf 112711552835717)) (node (lf 11215908654132681310224) (lf 112157300277324) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 6241869901) (lf 1130496976098770982) (lf 6241869901) (lf 6241869901)) (node (lf 3375389) (lf 8191093041535610290198) (lf 3375389) (lf 3375389))) (node (node (lf 116558702747794) (lf 112156226453544) (lf 116558702747794) (lf 116558702747794)) (node (lf 106115624272048) (lf 1117018059967332438) (lf 106115624272048) (lf 106115624272048)) (node (lf 9003074085041039229092) (lf 1103509466014089296) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3375445) (lf 1044949469739221024) (lf 3375445) (lf 3375445))) (node (node (lf 2214846493) (lf 116559775957036) (lf 2214846493) (lf 2214846493)) (node (lf 99740291233317385788735498) (lf 134702523547656) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826438324327) (lf 101164197117960) (lf 69826438324327) (lf 69826438324327)) (node (lf 3539325) (lf 936849889374634032) (lf 3539325) (lf 3539325)))) (node (node (node (lf 2483101701) (lf 737291) (lf 2483101701) (lf 2483101701)) (node (lf 11068532857727317475340) (lf 12885606464) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 52232775720983) (lf 1130493676758532122) (lf 52232775720983) (lf 52232775720983)) (node (lf 140754267570412) (lf 972858889278324756) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 1302673) (lf 954848891365916700) (lf 1302673) (lf 1302673)) (node (lf 20669825044) (lf 1008918475173527628) (lf 20669825044) (lf 20669825044)) (node (lf 69825364451407) (lf 138001058709546) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244331) (lf 7969849206241004863510) (lf 3244331) (lf 3244331))) (node (node (lf 5972959241) (lf 8456421416) (lf 5972959241) (lf 5972959241)) (node (lf 55530505183301) (lf 15301640282) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007335) (lf 666607513789169672) (lf 15504007335) (lf 15504007335)) (node (lf 3318163) (lf 792723698934480932) (lf 3318163) (lf 3318163))) (node (node (lf 11476967587) (lf 9150611975841031946284) (lf 11476967587) (lf 11476967587)) (node (lf 130305886871693) (lf 666609718919331852) (lf 130305886871693) (lf 130305886871693)) (node (lf 974899) (lf 8191291192222633558024) (lf 974899) (lf 974899)) (node (lf 85771235835932) (lf 118759604551748) (lf 85771235835932) (lf 85771235835932)))) (node (node (node (lf 1122313) (lf 85767678656540) (lf 1122313) (lf 1122313)) (node (lf 1062946280693858444) (lf 7822338331533634011208) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6510288981) (lf 137999849668640) (lf 6510288981) (lf 6510288981)) (node (lf 3252619) (lf 7674638249566820237332) (lf 3252619) (lf 3252619))) (node (node (lf 3288473609) (lf 123155772080156) (lf 3288473609) (lf 3288473609)) (node (lf 1107989974287270054) (lf 116555346788436) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 12986944728738600517712) (lf 1130525564072607792) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522869) (lf 1044919782925172762) (lf 3522869) (lf 3522869))) (node (node (lf 18143888236565) (lf 136347495776296) (lf 18143888236565) (lf 18143888236565)) (node (lf 48933703852101) (lf 15033417824) (lf 48933703852101) (lf 48933703852101)) (node (lf 13282128667113555558440) (lf 7674539163777948139528) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3506535) (lf 8560226089090658467876) (lf 3506535) (lf 3506535))) (node (node (lf 125905692565667) (lf 109957203165242) (lf 125905692565667) (lf 125905692565667)) (node (lf 14966989007) (lf 1130534357749841932) (lf 14966989007) (lf 14966989007)) (node (lf 2056419) (lf 828743704692031500) (lf 2056419) (lf 2056419)) (node (lf 94564040146955) (lf 1044939574134472766) (lf 94564040146955) (lf 94564040146955)))) (node (node (node (lf 1155211) (lf 85767947239452) (lf 1155211) (lf 1155211)) (node (lf 11745452199) (lf 9150593976835685220424) (lf 11745452199) (lf 11745452199)) (node (lf 136354476007624) (lf 138004279394336) (lf 136354476007624) (lf 136354476007624)) (node (lf 3326221) (lf 7969930269934786052116) (lf 3326221) (lf 3326221))) (node (node (lf 10403094675) (lf 1008900880973791272) (lf 10403094675) (lf 10403094675)) (node (lf 69823350956091) (lf 1117009263874359380) (lf 69823350956091) (lf 69823350956091)) (node (lf 15504007363) (lf 1130525565012131902) (lf 15504007363) (lf 15504007363)) (node (lf 3547567) (lf 972874282441244704) (lf 3547567) (lf 3547567))) (node (node (lf 2214846491) (lf 105564659515436) (lf 2214846491) (lf 2214846491)) (node (lf 14564270217) (lf 1130480481410842632) (lf 14564270217) (lf 14564270217)) (node (lf 58830516477995) (lf 8191093033839028895752) (lf 58830516477995) (lf 58830516477995)) (node (lf 3252619) (lf 1071957877524906022) (lf 3252619) (lf 3252619))) (node (node (lf 126455515504802) (lf 116556688949306) (lf 126455515504802) (lf 126455515504802)) (node (lf 123709085573325) (lf 134702523645972) (lf 123709085573325) (lf 123709085573325)) (node (lf 16712130791) (lf 7453223273088327909388) (lf 16712130791) (lf 16712130791)) (node (lf 7114014727) (lf 8781695125257353756746) (lf 7114014727) (lf 7114014727))))) (node (node (node (node (lf 1204357) (lf 6040502279) (lf 1204357) (lf 1204357)) (node (lf 90068884532267570048622602) (lf 16643981370) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 51133264076869) (lf 134702523662358) (lf 51133264076869) (lf 51133264076869)) (node (lf 1040507) (lf 7010438369321756573716) (lf 1040507) (lf 1040507))) (node (node (lf 7527046280383705464964) (lf 918820093004709916) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105564995961004) (lf 1008918473160212556) (lf 105564995961004) (lf 105564995961004)) (node (lf 6510321693) (lf 138001058676774) (lf 6510321693) (lf 6510321693)) (node (lf 3178785) (lf 8560036930209727168534) (lf 3178785) (lf 3178785))) (node (node (lf 10256777031044682629126) (lf 13690830888) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 140750441873584) (lf 868438) (lf 140750441873584) (lf 140750441873584)) (node (lf 1892455) (lf 1103509466550960216) (lf 1892455) (lf 1892455)) (node (lf 3490133) (lf 1071978764487606304) (lf 3490133) (lf 3490133))) (node (node (lf 6509830173) (lf 11543429164) (lf 6509830173) (lf 6509830173)) (node (lf 112163810721930) (lf 137997836648456) (lf 112163810721930) (lf 112163810721930)) (node (lf 13503516619794991923246) (lf 999900281473581064) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3441023) (lf 7969849220534656024624) (lf 3441023) (lf 3441023)))) (node (node (node (lf 4630618117) (lf 1117015860944044039) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577771) (lf 105561572720704) (lf 130304007577771) (lf 130304007577771)) (node (lf 53332287348821) (lf 138001058578458) (lf 53332287348821) (lf 53332287348821)) (node (lf 69826438225983) (lf 6493992585651732906004) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1433739) (lf 85769021210652) (lf 1433739) (lf 1433739)) (node (lf 12819308711) (lf 1026932873683042380) (lf 12819308711) (lf 12819308711)) (node (lf 105785658228184424664121374) (lf 1130517867088445482) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3457325) (lf 8781623039076013375510) (lf 3457325) (lf 3457325))) (node (node (lf 50029725442067) (lf 737320) (lf 50029725442067) (lf 50029725442067)) (node (lf 97926681079912863791333380) (lf 136347495776346) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266394278) (lf 7969660047360073564168) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490145) (lf 8781442902787499622436) (lf 3490145) (lf 3490145))) (node (node (lf 12013854883) (lf 11543593004) (lf 12013854883) (lf 12013854883)) (node (lf 1062963875027697804) (lf 137998104789004) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 811059) (lf 8560262102494514708488) (lf 811059) (lf 811059)) (node (lf 10470121500) (lf 972888582535184458) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 40134926016521) (lf 1035913683047612444) (lf 40134926016521) (lf 40134926016521)) (node (lf 4228259887) (lf 112163608428616) (lf 4228259887) (lf 4228259887)) (node (lf 66526963769417) (lf 16845832224) (lf 66526963769417) (lf 66526963769417)) (node (lf 3350935) (lf 936849887495585812) (lf 3350935) (lf 3350935))) (node (node (lf 5436219409) (lf 125354795368476) (lf 5436219409) (lf 5436219409)) (node (lf 1107989973884518550) (lf 1026937269984641108) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1153045214564909264) (lf 138001461477438) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3473723) (lf 909817289648668704) (lf 3473723) (lf 3473723))) (node (node (lf 18143888187405) (lf 136347898544168) (lf 18143888187405) (lf 18143888187405)) (node (lf 48933166948361) (lf 1117018059967381604) (lf 48933166948361) (lf 48933166948361)) (node (lf 136904835915977) (lf 792708304429383688) (lf 136904835915977) (lf 136904835915977)) (node (lf 3441003) (lf 828755801064947750) (lf 3441003) (lf 3441003))) (node (node (lf 1026915284114751620) (lf 112156226453562) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040714443) (lf 693635714730115092) (lf 16040714443) (lf 16040714443)) (node (lf 1859763) (lf 7674512144379207122956) (lf 1859763) (lf 1859763)) (node (lf 1116987274916986924) (lf 8560289153779092930622) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 1155085) (lf 10469457948) (lf 1155085) (lf 1155085)) (node (lf 16040452263) (lf 136352864600136) (lf 16040452263) (lf 16040452263)) (node (lf 51133398212635) (lf 1130496975964553252) (lf 51133398212635) (lf 51133398212635)) (node (lf 3260687) (lf 8781623037976501747732) (lf 3260687) (lf 3260687))) (node (node (lf 12013723795) (lf 1116987273641295912) (lf 12013723795) (lf 12013723795)) (node (lf 11732696719070832476190) (lf 123151745499222) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 59930430971973) (lf 134704670638148) (lf 59930430971973) (lf 59930430971973)) (node (lf 3408201) (lf 114361557975072) (lf 3408201) (lf 3408201))) (node (node (lf 2080595991) (lf 109962706092076) (lf 2080595991) (lf 2080595991)) (node (lf 128107132035209) (lf 1130485978969063432) (lf 128107132035209) (lf 128107132035209)) (node (lf 1941613) (lf 828753600028393480) (lf 1941613) (lf 1941613)) (node (lf 3449251) (lf 8560145025396877279270) (lf 3449251) (lf 3449251))) (node (node (lf 26940786663433) (lf 136347495612474) (lf 26940786663433) (lf 26940786663433)) (node (lf 123709085556881) (lf 1130514567077117972) (lf 123709085556881) (lf 123709085556881)) (node (lf 1693419988264484952) (lf 7453250294686092181516) (lf 1693419988264484952) (lf 1693419988264484952)) (node (lf 136348770959418) (lf 8781695128555888640080) (lf 136348770959418) (lf 136348770959418))))) (node (node (node (node (lf 1335435) (lf 704523) (lf 1335435) (lf 1335435)) (node (lf 94569476931722) (lf 109964048269376) (lf 94569476931722) (lf 94569476931722)) (node (lf 12544182333624451366932) (lf 1130517865746268182) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1007709) (lf 6272586620770541846548) (lf 1007709) (lf 1007709))) (node (node (lf 385041) (lf 954848888681562140) (lf 385041) (lf 385041)) (node (lf 1466419) (lf 13690945612) (lf 1466419) (lf 1466419)) (node (lf 105180088500219139439820828) (lf 1130514568285077542) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3211559) (lf 7969786155846221561878) (lf 3211559) (lf 3211559))) (node (node (lf 1543675913) (lf 1008922871206674472) (lf 1543675913) (lf 1543675913)) (node (lf 6644392003) (lf 136347898544214) (lf 6644392003) (lf 6644392003)) (node (lf 13208400242012188368994) (lf 1103512766159634536) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3490135) (lf 7010510435711887654948) (lf 3490135) (lf 3490135))) (node (node (lf 87046201075363972919820304) (lf 1026915279752085548) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 51132727140427) (lf 1103500665089097736) (lf 51132727140427) (lf 51132727140427)) (node (lf 16040902830) (lf 909801896486141960) (lf 16040902830) (lf 16040902830)) (node (lf 85765799510027) (lf 8560226095687728234544) (lf 85765799510027) (lf 85765799510027)))) (node (node (node (lf 11074084997) (lf 8456585227) (lf 11074084997) (lf 11074084997)) (node (lf 97318390243469) (lf 125357211287616) (lf 97318390243469) (lf 97318390243469)) (node (lf 53332287348809) (lf 1130517866014703642) (lf 53332287348809) (lf 53332287348809)) (node (lf 14093884496544365527102) (lf 7969732111551181389844) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1695919) (lf 1008892084881145884) (lf 1695919) (lf 1695919)) (node (lf 16577405095) (lf 112158642618444) (lf 16577405095) (lf 16577405095)) (node (lf 123160269275294) (lf 1130531061228175402) (lf 123160269275294) (lf 123160269275294)) (node (lf 3260721) (lf 765696601867157530) (lf 3260721) (lf 3260721))) (node (node (lf 85232590831888008332066826) (lf 15033172008) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15503794371) (lf 136347898544218) (lf 15503794371) (lf 15503794371)) (node (lf 57731273498665) (lf 6493929528659879837704) (lf 57731273498665) (lf 57731273498665)) (node (lf 3391845) (lf 1071957877390688292) (lf 3391845) (lf 3391845))) (node (node (lf 8338730055520019054755) (lf 11543756844) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436465227) (lf 1130496974353940492) (lf 5436465227) (lf 5436465227)) (node (lf 2056437) (lf 8781695088973470040072) (lf 2056437) (lf 2056437)) (node (lf 94567328481320) (lf 999913478834339920) (lf 94567328481320) (lf 94567328481320)))) (node (node (node (lf 109960827576452) (lf 774704903854850076) (lf 109960827576452) (lf 109960827576452)) (node (lf 7449468971) (lf 9150539933640156676168) (lf 7449468971) (lf 7449468971)) (node (lf 123709622493385) (lf 134704133701664) (lf 123709622493385) (lf 123709622493385)) (node (lf 3178761) (lf 1071957876316946452) (lf 3178761) (lf 3178761))) (node (node (lf 11879456905) (lf 136349911810076) (lf 11879456905) (lf 11879456905)) (node (lf 34638576115739) (lf 8486511196778003169364) (lf 34638576115739) (lf 34638576115739)) (node (lf 140752589619408) (lf 138003206307928) (lf 140752589619408) (lf 140752589619408)) (node (lf 3244351) (lf 1044925280483049504) (lf 3244351) (lf 3244351))) (node (node (lf 10478164982626875768844) (lf 954857684640153644) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 57729796874249) (lf 15435907174) (lf 57729796874249) (lf 57729796874249)) (node (lf 136355080093896) (lf 1044909887320227848) (lf 136355080093896) (lf 136355080093896)) (node (lf 3285391) (lf 8560081975002093977638) (lf 3285391) (lf 3285391))) (node (node (lf 1368103) (lf 1117004865827602490) (lf 1368103) (lf 1368103)) (node (lf 1712209) (lf 137998641659924) (lf 1712209) (lf 1712209)) (node (lf 2007269) (lf 8781316788803793485836) (lf 2007269) (lf 2007269)) (node (lf 112159514787898) (lf 999913472794427460) (lf 112159514787898) (lf 112159514787898)))) (node (node (node (lf 81000834017446539126980612) (lf 864776896402423836) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941189365801) (lf 8412670172889455689804) (lf 26941189365801) (lf 26941189365801)) (node (lf 50033349713947) (lf 1130507971080994852) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277079) (lf 936831191234117654) (lf 3277079) (lf 3277079))) (node (node (lf 1220629) (lf 475176) (lf 1220629) (lf 1220629)) (node (lf 1581121) (lf 136347495645270) (lf 1581121) (lf 1581121)) (node (lf 13134568226422340206660) (lf 1130517869235929162) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3260747) (lf 130854232637472) (lf 3260747) (lf 3260747))) (node (node (lf 6375596055) (lf 8265060173910305767468) (lf 6375596055) (lf 6375596055)) (node (lf 50033081294923) (lf 1103472077786349576) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315693645) (lf 8560036922513145774088) (lf 7315693645) (lf 7315693645)) (node (lf 3187075) (lf 828759099868315690) (lf 3187075) (lf 3187075))) (node (node (lf 57727649128485) (lf 7114276922) (lf 57727649128485) (lf 57727649128485)) (node (lf 941365585509941392) (lf 1130525562193559572) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 136905775456441) (lf 8560081960708442816524) (lf 136905775456441) (lf 136905775456441)) (lf 105561572507655))))))
set_option maxRecDepth 524288 in
private def p31923 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x63468e909f219f02ac33a90cd8c9e1a8485750cb8d0e31c404480cd217d432637f8c8d1956068c343806f0422189c13e824904e2088401188ed188e01a486490c701a631c2864c2710d0e01bc04483bd213e03040c68d1ca18f095402690c58156423e33a864f0d42078237fcc71218a423c5d5469d8dfe1a72862c6870086022402e508f8246423a861c28920860782471c77f0d391a1e34380b511c51a1e10890c118e2189c343824d11c606246158123023a430a471c211218209ac47150c3980a2eac022905091c7238c17e50b18f021a22343cbcf0422430463880c7216209ac0338223046608846468023004e00d44768c4702a201ec33386470d0e430c17e80bd031a06241cc8d1d1856341c075847d027d430e10888e32183189c125824f00e609c485240898422189c05680af01620bf41498089049642d612790a5835e0882044c211015e02c417e829319aa0bfc05980ad0446189404480dd01b20e546898c71062e2eac68390b1056e01240368cab04aa07dc8524ce78f0219ca108c21119cd426e312909aa14f02ac8538696a14701c40a347d1a14605440378bce84231f441088cd506120bf4057829484231efc6608211044a32341138bcf18e242d45d582b9024630aa85ac04312f3036402e48ed830a26523e8c0b10f7e3304108826b19aa08946468227179e0ae4615804318e2048c02e8baa8cff19fc3af86a28dff1dfc32f42118dfe339c1848cd5042225e40ea8c8d03e20adc65546ff8dfe1f4417e46ff91da1bfa3e8c21112f209d41358cab19aa07c40ea8c8c8dff1f4485980af031a06240c28d1d1856311c07586ff136940e61cd838891db06340c28d1d188e23ae23e89b491c70c2467347bf80e642d23ddc3ad0729194603a90388c7f1954352421191f223b4108818d11d63472108c8f311c61efc85a8cc1041e08444bc89ad0af213943dd87bd11da23e485982ed0ca20bf4058827504d632ac66a81e10d42193c33a863f015603240678bcf217f2eac85ec03b00b918fe30a909f070a18fc2b887950eab1e1c3aa465199ce0bfc47988e30f7e42d4660820f0f761ef447690b3061231c466a90a501a6344c85583bd213e0e143288d1d1a0e12f41fb8394a17709ac06d8298a1731a9485bc0ab0caa19e285ac271043907560ea801903b942ce63890b182da05bc0b88c47185642b603890ac8147029405190af834e0782847d08f185542b607a814aa1570a24854c0ab0d72429e3bf8670a14b035c14486b90c8e19c405583bf1369194606982890d721afc32386510ce21a64055909f1a3a12f4261819f029a428c0a38c468dff311c63890a3213e01a423e885f027e059c0b2868b0082025c328839b0dfe0e2418d8cfca14705340a78151180a2f3c850c0410125427e1e289b5a096341a475c4ad11d525e631385cf0b7e14344da89790c12339a84ec275212b06b40f749b5936a42544de509b8162037c18b82fca133189c2e785bf007e144a84ac2ed0c2a25e421a8539137e424e2f1863b201617da4bcc6270b9e16fc286909512f2424c2a986270b9e16fc1a38513212f006c01381d2a12b25e44de5093936a15644de465d8f22197468dc7830c4526d631385cf0b7e14324bcd08f12f12656038814a92f3424468d85cf0b8e0bb461589791a4214dc4ca842f1a3a06344cdc3d9098126564ca854311d525e630a8539201a26ec4cd89790aaa26d427385e50bf21d263b8865d0e92147a4cdcd1b088a266a806c5e32019424615b8ce6a11f0ae4673508d817a0bf2213c5e1084d419e83386d0836f06dc0dc85daa117177423185570c15422620e87170bf6196e32d877aa10f17843175085892e065c2685083810e0eea840c13902b141fe2f1906aa0bb4174368507d8ee61b1e3c386c68cb31dd432c86e9060541ee323870307c941e62f68430a0ef02fc25f50758be2177432182d90c1d41ce39b865b0dd60c12838c1b1005141be0ce8304a0db1c443c38732a0d7185c31e46c98d920c1432c86e8a0d31e44833c7930d89419615581b38c4606cc364476b8ed616ea831c6910e271ddc38947218e421e4c34746838cb61a0a830c70f20bf1e4c390505d8f261dc238dc7930e35416e34890598eee1b22279c023004a13ca82bc26f043541562c283b2a0a717dc39ac4cf080b1dd43bb873487f70fec05984049f37177c21344398872102420d4e0f9c1e08ac7cd505181be0172827c37900c541361908390a09701d41e9832107314126076810c8c2719043095047821a008c0ec50458516410e34e877f0d71410629085290bb540fe05c8028a07b188c3a081b38eee1e220d8c1b10366176a81dc3d3068540e61ea8398a06f0dd402f50358bde1842819c4a709a540c61bb8060a05f037c030502d8efe1c0a815c26d0b490e4603a83d3072140a631284de89772e6423e8ba2897312ec05e84b8a0470f348115027879a0dac1a25025879a0dac1a1502386d6100a810c62306061e143c386e6a03f123c30d83830af6120480ec6230e42406e3c98782a03317e428090178ee61cfe3c3873ea02b17442e190138b1218ba808c0f301fa0592807c3f107f20302806c5f90c76402e3b890098f261e42803c5e7089217ea801d003200b2b8421d8b06a00711042268ad0a003103c20880289fff16bc1544ffd8916186c251840d0901) (ReplayFast.packedGroup 6 0x18f28aac2a10551454e67583c719e94546038821f043a008c05d8994a29f068410f50ad830642b28a6c07101de05840a4514b8246047c5ef514184f244fe1e885a2a2671e4c3c8907e99cb339447a512f986615b461e4ce584fa435c0518c9703e207dc0fc8c7d17223394897909b815e426a897c03f225b0dc403044bb89762de2258c13b0962310a892c3dd0b45448e1e880c0a243094c12a8c8ea1fb00f487e5119878a4492051c0a304fa329288bc2790b45431e07788eca14306b40e948f3815e02d485047bd8f7a23cc5d8814f176923ce0ab815117b11ef65ef8c2d02aa2eda051c7bd014623cc13c87bf04fa16fc2e890fd002e00ec01e803f225e23b415c81670856034c88b90bf03e2431a88bcbe3023a303a863c7bf218e2124474810317d143f602e80b30b451ef605188f30f7e447c3de801711da42fc15c90fd218e07dc89a8b7d16ee0114881c11d16e51ef615c87bf0f7a23b485f88f304f2447c05190fd218e07dc0fc8ba70a4a167a87ecb8921cf44c462850c784f2069c81490c68f7b23cc13c87bd208702f42d147bd804623cc13c911f0146095402682fd05fe074c89a87bd215640a61de85a2814723cc13c82550f7e05b404e8ce705fa0ae417f8d1100e226540a38023002e03bc0b581d312f244d482180a291e7193c873816d215a23cc1d687bf19ce15b482589a198ba05c460e48f38c9e2684479896303e204ec81450e785723442814c96305da1854707c2a12245344688c8c0702de302a673c16d18a205bc0b88c33215a304a5dcd04b2205193e13e86468c9708540558ce70d59191e1d68ca5009a096432780d30c9644b4814806d015619c432386b90e062ee2643d133222e2efa5dcc0d3194a0eb412c90d70c4e173c2e385bf190e017403180af016203641b882fd218214dc28682ff0f7e439c14781d5226607c45dc4c87994a435c1d68017007600f4476816b190e44842e785c706e20dac29b8c3f1a22146487e4c878076430401f80d321ae0eb42e785c722420d341b8836f07d20f9429b84cd073a439c7078c86a243426400d90d70b9e171c03280af016202cc17e834505b2158429b50298c96193c1d68ca5009a096486b904b0caa40a40328063015e02c406c803f05fa2f1c89082ff00ce437a814c3df2096173c2e3837106de14dc68290291a0207e428c84cd1279413e01f904ea25b0f0c1e38654a1b306342604655a09633fc070836b00c9192e32783ad194a0ae489f864b078e44b2325c3ad194a0ae4327913f16ee034c026825922822e2403580ab219e19cc33c864b0caa1ab43b081f9174e09648a5828520962e642b685970a2e436416c81250abe0db45d0514b834e01ac10a856d225945060398271043a088486082390046068489a88ed218e01a45bc513f81a607dc89f807304e2087411090c10046009c4769141227a01a48a4c123180d45061de83c3078e0f241cc8cff1a0603740c680c0a27f450489f9147878e412c8a2c1231839450e8258cb4a28301ac898513f83ee034c86791318246304a867c04d04b2433a327cca5075a44c488f8b7d03ee193c89dd04b18b9193e026825900da0f1c05586750c9e1a8489d8c51227b01cc13882210342431a89dc04d04b242ba89cc76f0d4144de6098be9023e2e22890d121190144d60f881f7170144ce115822718ed44c60268259225e017405780b101b2038417e90c1176e318417f87bf00ce437c1138c50a25f005c01d803f007a23b48608bb702ce312c5ef8c2d02aa08ac0f888488cc71dbc331512da0962e62652c2b921ae30446278123023a04945c28be7194a44ae01e836f00c544a62b68c9ea24f0f1c892d04b193d19f602580ab0cfa045a891c2a920ce0b9a368c7930da1448611182250f7e32d288fc0d3019e2df288ec2a9223741f42fc511982e205dc61646bb8d5a1aec1455117844a2ee2334c7810cd14456854828aa03716ec311901b0ecd197632e863ca227266c686511181ba443e0218092a20f01b4883804d0312266c65d817b221b443405551078186035c06780c9196e2e248838bbea21b19d432786a103c9442e34f91098f021ab2883c03b00bf0dac02f5105809a43c2881cc9f173243c40679044a20319c43bf8666a1ff01bc01d8092a1fb2ccc508813911b143ee02f90f9807600f40b447bb87961eea32bc0ab0cae19ea87bc675015543d60d08220a1e70ae467050f1834e078a3ddc06f0f7543be0118220a1db09c411050eb878e43a68258cc6a1cf26cc4db858f137d435e15b82750c4a0c5c17e82c9015e306462b90d7023a017401e8bf0a1cb412c61e50e3929a083447f50e1807e40c286fc0d70786434a86ec07b051219a435dc7810d75436e01e805ca1b3292c522858f148519f633e876f0ce9435e5c890d58246315a869c0ab0cf20a34360c6550d8143468688c4302fe301a868c17702f63092865c56d183942fe034806b186542ce02181d2a12330cc0bb8c128dff0adc657468b8ebe1a2a343c1b504410eb684880888423069403583ad19fa341c01c831b0025022637f8c8d0d0e0224655821103e642fa108d0b30421432617f90c2a087410c14442118dfe323465581a3009a1a1c03780890422432466a826b046a3304035825b219643440f086a10ede19d406083bd015543461088687046a330412d806b009a)) (q (ReplayFast.packedGroup 6 0x1d7c37082f105ea18dc81686750ede1a8405f859f0a2e079c0d38c77186540b68d78c468b7f06bc2df4c77816602fc1e88299046640b465b4be38bea028c0f9805500922f8c625812302e6303c85680ed185e46dc64482db05fe31dc05e811a98ef01a463b86e30e5e19e405583c9072e427a63bc2f105ea0b8431b8c77191a46f613385a2a37702fc201502d80d205cc26483c1205946de0c5811aa35f0b84660517f875221aa87ec17900d246da37ac76f0de90ce60d7824a840b099c64740a3a1fa325c8de915d01da326419c80a3040a09741288c8f00e6088400c91ae840b028c5de90fd067230c464b81dd00a601542fa80490c4a32648ae8c4f040a470413fc31505b508160a880ed00ce325c13f80ab0ce219dc3bf875f0cce1b8403d8223023602d405d821d191e08a411382e1040a0bda19cd0ad237509fe13f8c9902f205f48bf427fa18e30c40bb82b91821028e87e8c97229a30c4051833902ee05e460882b91931028e8df8c9303fa095c13f912118ea326411c80a2a37f094406d8c9d191e097464c91b986120a6a64ec06f046a087219cd0fd229a30c4034804100de325c0ee805300aa01642fa80490ba6171c16d82ff237a326416b91b901da04442098c9d237e072419c86f30f0219cc05591c1877a449c655839784da168a19cc33906760c6418d839b072e327a8dfc0db04fa01bc63a8205047e0bd40ea80970dbe13d41cd876f0dea0cea8dec2b92377313c0918c10a373189418a51b785e204f4371872f0d1946d688080aaa367010c11c91ad835e074a8cac673015540b605583e9205a19c28bfcc31215a30428a4c073232d16fe0398233043d07762a481fb0402080c0ee85bf21fb2f9c0948c4e8b7f16fc15e914897db2fb408f8c1498fb047c87e45bf97e204a462b41dd8a7216fc2e985cf0b8e189c0ee8071215a431c8a682d7232e31f48bc9195235931f62df85cf0c4e143c1268c7c83bb14e40ee804f0b7e173c313850d2365308e8bf8c22a367282c5ad917f236345542f186878d9e1a1c2fd50a1808a428263ec1d5181e048c62541dd81da16fc2e7862718fa0af463a8c93008a04340b3823f0a1a077263ec5bf0b9e189c64b8c7d008a06b48d651af82ce04328d6c50d03b146ae06680c518a6312c6208bb6a1ab435460c51a985c2084a8d3c185234b09ac17e51a38b463352614c0bb185146860358212840b45c410286ab0ef1051e0388269052a02bc06d8147233f2654077816aa32b42b42e985c7004606b447682d6a3070a14183517980e2005c0228043230523561428a44907f0bbc181469b84ce0882343c6ef0ef91296024818f215a01c44a685d30b8e235417f9195017605b40c2818705ae1a1c02a9179167220fc8cf812902462f4c8b58c25182603bc12e814905ea0534371872f0cf21a6c05584a5033d467e0248c5918d6314412e82f50dc61cbc33c80ab078a44ea8bcc185030e02f405d917918b231ac31b919d8b4631c28bcc1850176048c8bc916aa32b452c0c751918f2a45a63c386d2a297265407790ad2293452c5e990fd8252302a46ac18f215a174c2e388d505a20b4c0c2827505f923560c7894d009e42b403885bf0ba6173c2e3862722fe308c46a90fd0252048c5e99169182a453407782d7029609a40578687052a09340d680450c8e076429c850ca1fb42b403885d30b8e314c605811f17be431c07782d7029609a4614c0af05352356027917f1846080c323919518dd191e09191951851063e4a69191186a30b40c78b7903ee30dc61882bd2291063e6169191186a23545ec8625007a01744bc80b102ce43f446d8195031e291418b86470629464646a8bd92322466e01e9050a3232de48c88c07024630b28c8c8d517b203b48c891998176046a8c8c8d517b203b44a69191186207cc6178045021a059c8c6c0db2319465630482daa3230af461b46b18e1a1b94337466d8d621cbc336516f81b608fc14a510f86d20d22620c06f01b608fc88748d5986e464461788d501fe31045bc916f007e25e402e87bd016202bc44188dd10ea0bf41778c38a3271dd437446578cae1c32620c8d5129a0b6c08f812d180e310415e8609186207ec6225191929a30dc8c88b7903e630c415e811f180d464607f85bf0ba245bc2159190a2df05a487c897891ab46545bc8c3701fe2534312810122de30bc0e488d5186a07c46189099856e0c5246ac0df02ca017484c88d4a2df46545bc8c3701fe45bc8c95197836a09bc11051938c4a464c8288314a32b04a4616519381fe16fc2e88043085605a48c8c101020a22a28c7c6b100261cbc3295179a15a45e28c6c23f0531462e2fc91898c461dcc3c38784a30f1b2c355c7650d55461600b803b230705ac0a450a7a14e067a8c0c75f0ced45fe8bf8c0b025e2dda8bfc127024a2df2611cc2318ce048c5d0517d815e436a8bdc26d227d45e605e8187184a18dc8bbc5a3185545d62058455091a422232dc65b0e2d45ce0f88c7ea2e3178c2fc47238f0e1c8a8b7cbd9185a047415c8c068eeb1ddc3ba516d8cf202aa8b5cc39215a306a8b4cc07218e2f4a8b3d0ad186d459638f87390f311c463c38710a2c70a841555161873233aa8afc221196125b64b189bb05de25b28aec5d30b8e0b5a8adc309186d456610c86af0ede1a8487891578a2e167231ec5eb0952) (ReplayFast.packedGroup 6 0x12405586730f021ab410c90c58ada46ba85bc1df188601a40b680bd017602d40248221004e06840d783991912340c0f9802f078e42da633cbd900a206243128c67062a471c8ce91d1218a313c64c8c9f192618dc8e651d3860228da862c0bb23a643140fb81f30675474e3128189062a02ec05a81a1034643f4110833b0c6e314465a91cd860211f451b50c5879205b4024806921894676312805103120c541e481df02da30c461c8c2d186a18dc0fb8301100246728e3c0510312319c1e481df02da01ac8e68c31187230b461a81f706024672633c3c917b2077c63384a51862471c825912ea38f077c0b680bd017602d40248221193a16fc01381a1176a30bc033802d03e642de055868da17219c428b877f0cbe1a32633c3c917b205b40248069015619d43b786a1239a42dc6278be303e6319a85bc3c917b205b40248069015647348e886770ebe1cb4338877f0cce01440c480bb016a474c31b91c708fa32d410e8c9d044642dc5e351d380d202ec05a8cb1043a327411190b71789471e0b680bd015e12dc26184c70992474c65c91c7196d474e0ef80bb193a059c0cb88c8a3a302f405d80b506fa0e640138221228547361e48bd902da012403480ab0cee1d7c37086730f021bf4356868900a2062482591c180d20f240b6861510d245dc64c90fd19d611f42b689ff042a2ce41c6838f05c618c48e651778c6e305617082f690d321a462c4c078ada27fa5ecc0510312472c0ef80bb019a033c06280d1185a31646358c7118a62edc6308c9d0f763144434cc5d05c215b423e89fe80a3472c02881df02da02ec05a8049180e30446128069238221a48bb8c130442009c0d78c0f03e645e46158263239e42e406780c517b230528e7c0bd0a2e0d2a85cd0b903c545de02880bd017645dc0288c1104b6472c61288692382077c603806902da012430a904b183a11f42b68b3913fe18c41718c0b019a02ac33987810d121ab437e8215071a0e3c8e6c583001e0c7418f901b02a604fa8e5c5d30b8e06348e1c18b05ad470605d80b50342069c1108c1280a3174c2e38115239601428dcc3c72275014602891c0a35715b4658519d84c6012406780ab0ce21dfc35c828e80a3048c6118c6b2386077c6168051015e02ec0fb8c572372314a611c18d18b11a361a2834d00b5194e3c387690b7501468e18123017a02ec02882632339014602480eb2096317423e83c500d204540b680bd009e319c352872f0cf2194c34680ab027e447c06880511846053463091ab06ce068c1a183190025472e17682d6a393088c10951c786ce100a8e1c123189d270e25689c2a38304548ae42f185c20bc28bcc0bd22bf02ec2d150fd817602d40d081a722bd42de016815100f531f666085bf1919077e2e985c7215a061416b80bd017645248e08bdf21fa077a5efc06b00da450a0efd14903be2f7c0918c5097bf077c0c290ad02da02d402490b718fa048c62c91c317be097401680ef01560524338814d0efe199c03d8223045245e462550b7818a42da8e2c25d04a6330a8e1cbb7229a2f7a85bc135094a02f405d80cd01a231845db87bb216e31728bcc1ad22f2074a8e0c1df030e46fe0918c6aa2ff45fc8d7d04b1a0545fe05e80bb078e31ec68e51618ada340a87ec3c90b46427a87ac265198142de2b6919c98df0c0414741dfa15a061c6128869030a306c0ef8c112292304c12e8c0b019a05b4024806b015619dc3af86e1214a30ac31b82f5060231bc60a50a5817a02ec63dc5330b4d31de26483e898df05b405780bb0c6e0bd417f829a83bf061485685d30b8e077c16b4c67817602d485781e121ea314260cc3c9213d2f8e62885bf18952f6664e8bb290d30f148258c1c8c8f0f14055405380a6191a371c26b059d191e62b85d30b8e04a40918bf11832077607680a3823606241674053814607cc0fb81dd0bea013c029825104c2096c19d86e318fe0c2415c864718951b8e02785bf19620c2415c88690c8f191c611433b98f632b403990a480a7028c0fb85f50c4a014c6298123182a0ae413f40538bea077405181f300a6015402c86e3067631fc62582b917b10cee02485bf10d204a40918bd9215a0ae485f90ad17e645ac02280ed02de044408691b70826059c6778ce900de036c11f809703aa074c1cd84f5004e0cec37987810ce602ac1de83c522c12f66091804f1846306c184864690d3316418482da8dc7077405181f300b2189c37180ff025a04a463e8c6718de312c85685bf02ca30b46288c4105c22edc3de886906e6316c1dd917f18c11b8e2fa82db17c616fc17680a300a6015402c80490ba6171c17f8bd918a22f7c03582d7215a30b40bc82e123820bc48d786e3077a42da5eccbe30146014c02a8059009205cc17f85bf05da174c2e382d7215a31dc8df91c117b205945ff82e1188246dc3de80e721f94706856804501da0444086841302ce01bc06d823f012e07541cd84f5236e310c67c82e106760bc437987810db946fe5f48cbb196703b48db4c77a15a16fc85f817305fe31dc8d78be9008a03b4088810d0826059c659806f01b608fc04b81d503a60e6c27a802706760e643798cb50f020f148ca51af834e46bc17882f505c218dc1cb8c46a35f1b7c371876f0e5e1a8433c81e70156145c1e4902b213d31de2df82ff02e60ef485f80ab0cee))) (q (q (ReplayFast.packedGroup 6 0x33623e8c47d027601a417091e300e6465c1398221034206bc434913f0fa1303e06e824e90d301cc1398221004e0f5c1cc47d1809233fc64f8c8107b603441e0826103e6169c28b90b88dff0f440efc2730b4506ae05581f3005e027e33a866300b5014605d80bd03be06ac06280d100a22ed461f87bb0b464772028c1ab019a014404f82b718ad027e0d580cd018a2edc0688c610f76317404f831b18b5027e0d580cd018a2edc0688c610f763174028914918a245e4638856d019e314c04f81df217e316443482e118d6062c60580eb0dfe312c0d6823f21651bfe024802f034a463c10c41ab80a202f405d81ab209631ec8ee42f3985633d407582e1028506ae0d581df00a2452485f816d017a02ec02486ff031a062c5e991790fa2412c1798c1b0d121e043398c0f0155306e09f814101d60b8460d47d1a2f21bfc0c5818d0356308c3e8904b181f303c8a982e1140a27fc2c8812318e11f466119179017602f402886ff031a2f4c0c581ab03be452485f816d015e012405586730f021a2435686fd0fa2412c65c80eb02860b840918c589973306c60e8387071d308e17986ff80a245246119179017602f45e983ad04be1bfa611d17900a245fc0d581df229242fc0b680490156308c15b818921a9308e33b875f0e5a19cc3c086fd0d5a1a2485f816d017a02bc6118141027e003c64682e119ea412c1c78cea991b19dc3af872d0ce61e0437e8cb12286314465d8cc1071218dc1cd84b7098613242638cb719720d9c1fe4c2382da02bc05a814d11d61f446118c592096053c0a88ceb17e62f142b68041071a0e6c04a4c2385c228144ff904b142b18dc8b047d198e233d43e882e10446050c006821291d732c46288cbb198218dc0cb84b68cf719ec055421789220b8430a856d08fe0e1c0d4ca15042e08641c5863303510a56612847d183908464758d1c8357014405e80bb052a06340c58bd30356412c63d8c0f02460842607cc2b078e30725e9cbd304ba097c63d8cf497a745246588c7b21a506ae0d582950316077c0289149217e05b405e80bb009202ac33987810d121ab48258c7b05e62f4c09e800d01d608648658c2a97a70a54179818d09420b848e442f380a245248718c5083570a540c582f322f206ac108d1b918e106ae028914911e606ac0ef90bf015e01248a3821086ff0c641a68342842305440548137027226d43e88bcf077e0e141bf8223047e344c4ed8217191a0844357876f0c9923ce8a183c719810bce14a818d00a2452417988f31767434c8ec48f3852a062c1798139029a077c0289149217e05b405780b5009202ac33987810d121ab437e88f320962ecc6388c2318ba0e1c2b6838b042e0e6c03c822301322eda5d9c139029a062c0d581df00a2452485f814f02a2048c5e98bb31882303a479c0512292439a14ac29511e642968df8c2491e70a5423e904b228a3172179d0a500a10a56028917f2292478c0ef90bf02da01240c491e505c2097405588f30ce61e0434486ad22f204f400682130432088c14a90c51a390a560ef8051229242fc0b68049015619dc3af86e1035602bc05d847d136a18dc14a82f2a2ff02f405d85a3183245fa479c14d00a245248f1818923ca097417081df217e05b402480ab0ce619dc3c0875f0d5a1b848bc91e71a3a31ac825814f02a2340c5ff8bcb0ada23cc1118216a3cf479412e82e108fa26d431b82f3032a412c43451e599de412c23e8ceaa3c7450c23e8cbaa3b332c412f8cf4a393308c09191d897d331440a78be8981f304c5d98c0f11e606948e451e1815e477e05d8298852b0bfc14a51dd80a245240ef91a3894a44ee8978c46871f15b41c750e380a2452487150f58c6e11f446450d384ba43d266bc2b719c106ae0288cd70356435c66141ab99ae02f405d81ab21d6468a0d5c0512292335c656825d03be30d417090bf02da02f405d80490c2a02ac33987810d121ab437e904b198e0e1c63d8cd50ada28544ff8219042e0e2c319847708fe06a60d581a90b06406a1c3c25d05c2003c0088143070e086266bc0bd0176168c66b805121ae316486980512292435c66b81df0c4a31c46168c51062a0b8489d89c6a1a7335c638804903be014466b90d72292474462c90d318a244ee2b6913aa3b702ac898c6770ebe1b8417b50d3a17e063c628816d05c2434c35687810ce646e405550d3842e0a1447e4cd78c4a014405e80bb0b46435c18a914919ae434c52589c9148a08346608cb10c6e32ec871c18b2261434e8a48301050a438c6584cd780a2452405e80bb0b46435c8e88625062a077c0b6804919ae42fc8698a4b139229142c8902d19e9335e180805119ae048c60d51d999de062c60d51d78ce202aa8eac30105c2256266bc2bd19ad47468e282571961014605e80bb0b4601428e6c3c521c9472e2928cd2a16f0b844fd509f878a2f668258cea80a301440c48bd918cf319c13182651931319e655826119e92f665ec80510312472c0ef816d017602d40248c671956311c6388cf51a3a427c03480ab0cea1dbc35090b7198208840d081af191a46760f981e0a16f077c623806902da012484f80ab0ce61e043568689015e0b840d3821304461f44475814098cf2f6402881892396077c6338ca719de310c85b8cbb05c246748e3c3c7235d467685b8cbb034e077c621806902da) (ReplayFast.packedGroup 6 0x1e0433386890d5a1bf48f48007001e004418e831f028647ac65882e30ada2ce410a838d0c62160c1cf901aa3d704ec10e8bc504460e8c03f51e9871e0e2465883a302762f128ecd04b19d6475618d8ce883570ef409b8069009205e41ed8c67015619cc33b87810ebe1bf4396904b23aa06ac8df91d923c60b841c78a0523cf18dc68151e387be189c8ee8637096e0f841c48aa3228604ec1db51dd9a0632ec1c4813b07462f2a8ecc049026e0f6c1de806902f2319c05586770ebe1cb48ea81ab069a19d43b786a1063200441a3851703cd46fe33987810d5a1a240bc8069136a31f41c391bea3ab05e41de91c9994e32ac31b84b70992313a0d5d04b0ce61e0437e8137239246fc0d591cb8c6e2cf20d5c179077a02fc05c813700d206aa8dfc6730f021bf41de813700d246fc4da41ab8356340c1c78cbaa39319cc3c086890ce21dfc381865f02f20ef45f1c13700d20124003800f00b6050c09f81f305c22f8c0cb83e8a37f0e241ce8cfca16f0f7c31284dd026e34746388c7d099242da8dccbc5027632c25f4c11b02f202fc05c80690046039c0768221028604fc1708be8a31f0f3c060517fa22e16628bbc13502de34441648c58a2b3036c898439980ea0e628a3c949129a163c4aa514584b2098c649513184d20302887cc5102762eda879cbc9027632da871c2e10ada284a0d4c6890d5a1bf40d450cf86a60f8a865c075072a189c134886918460302862c301138d429613485a2a11f012428b90b903ee07ec8e54d05816602fc14c41a985c209740bc80690c2a11fc23b83870ada06a267ac3dd19cb09dc2d14cd787ba0e5a65cc051098132761e784c0826f04dc644c051133531f633a876f0d423304039919719560bb4633804918fa07cc0d181e08c93095c1308c928963014423ac3dd098104de8258475026e0334635413b84ce327209bc13b08ea347468183c7026e33bc3248cbb0ada12c466b8ca6896304ec23a8d1d0c9232ec034813518b6333c0fb8951219e12c447e4c5b80a209ac62d82fc8c9301a40248073232e09c4653822104c606840d78c8903e60784352872f0cf202ac10bc16f18d504de09d84751a3a0f1c034804902f2099405586730f021a2435686fd026e452465d856d05c2085c10c800d027904de09d84751a3a0f1c03481790092099405586730f021ab46538137197615b417081a7043104de23a8ca7027634741e3806902f2012413280ab026e333c0fb807304ca0e0605586750ede1a8488a8223043e06840f0413780e619cc3c086490ce21dfc333847500d201241338c9d043a08845e58223034200b423d807b070204dc0094ca5994a325a434c07510d1308e06d83ba90d30f2c07180c08b330eb467a451d89ea075a23ad04b08e911ee016807e88eb11f409d8c1902f601a4683847b08ea32d44348ceb04ea09ac2cc851c90d311f423a8cb508f6094409d8d07183205ec034804905c218dc4348269198e033c8ed4869827611f4683863708ea32d4170847b04a230640bd80690092327c0d3851b0156012417b86df0ede1a8402a81e08a3718dc170817b226111d609d8c1900d205ec23d8251009211f41338cc7019e02dc8cb8c9f1a0e09c46758637017e11d428d85170a32443c682451b815619e439787610b3511ee09d847d1a0e11ec65a825f183205ec03480490a3602ac2ccc0cd18b9146e09d847d1a0e11ec4348cb4895f02cc14d447b827611f46838c1902f601a423d84af0d1911ee06780c5198e32745e34475827611f4683847508f630640bd806919fe0344611851b196a32e4675827504d6147664f8cc703ee433a28dcc1900d205ec67f80d10092094405586790e5e1d8405b8d070c2a09c48cb826719d6327c663863703ee166450c859b222a0b7c28e851b0afa406a611c47d19fe034409d8d07183205ec0348049211e1a3465a825f015621a633a86770ede1d7c35086e119ca308c67582c910d1282667f862509ba31742648a0899cb097c0288c9f214a33ac67282fca14b097c0bd91768d1b012403991970442327c01381a1035e098c64080ab03e600bc346508f88fa33fc068813b1a0e30640bd806900a201242578cb504be02ac33a876f0d4232e48f282fd19ca327c15b8cd899cb012485781f719b20c246634cb988fa308e68382e10c6e2862257c0b9027611f46838c1902f601a402491970442327c0d081af04c6320405581f3211d04ee82584af027601a40248d0319720f44672825104da09dc13c8273199e329c6778cbb019e069c0fb817918460e148ac4c2387a201246114ce5a27e32e62578d0300d2012468680d1077e1f4405f825104da09dc13c8273199e329c6778cbb03ee069c0bc8c2298b70c2467041ab8092465c1108ca7035e09840d58c88895f1f4423e817b027601a4825827304ee09b412880bf009232d46638c9f019e07dc0d3859d0a2e42e42578a18813f027c0554c23a2ae42e260dc22723a9303e3138073043a088406081af181d1f461ed85a2827704ec85287d1183609e48f24c1b9846306a625c22519c9306e23e813b10d30a540918c5c827704ec60d886921e633ba434c06905c232ec039919704e621a41108ca71a0606840d78261191207cc625913f1a19312e02480d1077e42e428b83db0b4d306e3e891e504f211f460d8c2387ae168a60dcceb0572)) (q (ReplayFast.packedGroup 6 0x315c8e58b3d14020bbc14781f71912329a62bd0cb18ce01a402480ab0ce21dfc32f91ab195607dc002805b06a633f2002c005237d2ece8658137205a45245d98c1f02f2315a60fc5991962412c60f4c5780d2012405586770ebe1cb48a490cb026e04d41ec8a6b18ae20ca816c3d9035604dc86591ab2096319c05f80b900d201248168599193233ac0fb8b35222a15b4111821d196140b609b90cb07b202fc05c902d044206848df8cab23b3472c65351bf80d2012405586750ede1a840fb81e0a05b432c09b813514d6472c419d02d106546ae00390cb026e330c66a91bf197332e48d551c78c6e166a8dfc007026e0f648d5d1cb199d432e865917787b6445a865d0cb22af0f6c67250cb80a20f6c18f914507b6001c03490cb1932077c12a91211961432e8a28257219645141ed859d0b4609cc64e852506be32fa8a2c00700d2330c0bc83db03be33946568c930c9244860d390d5a11e1672865c2e1106532be0fb90ae993b01a464781f722ae47aa60fcceb180f15b459a4833826e2802415cb3d166a163c59947af98ce4514044431da242096c6494007826e0144003914904d20c741de87af0b46307c2cc83c7180e038c06088330b2220aa60fcc19026e01444cd8a6a980f432c67f47af877a0f0c1df8ce513690c7618e800704d2452409b813500a2301c1648c9d0b460eb48738c1f01c621a4060806f1056059c2b687af18ba05445e34c9d879a307e6308123183d301e18e800704d2452409b8051214a168c64e8c07195e435264ecced0b32038c4348c9d018143566608cb1196e18dc0718833018142961ec83db19b242941028a6b216f0b8431b8a04a14b0f6c1e68d1299b30f3465b4caf85c228143f586370182038c6894c7d87ba0f44686431d800e0c740bc9176863f13040d5431d863a31f4003431d863e001c028831d19ca301c4cd8cee993b1a346754c07a29204dc0288bd3898229ae65d8d1d20960b846038d02863b01a4024831f000e09a45e980ab0ce61e0437e9149026e185464e8a6b19621664825831d19d529ae33b875f0e5a12840039149026e29ac85b4c9d863e4294003431f800e0c7c63ec2b705924352318ca0513f612a44f8431f863e0f640d5431f800e45241ed8bb3026e01a40248615015619cc3c086fd18fa32c42cc904b07b233ac677831d8ada47a44ff8b39071a0c7418f82e30c620e7c1d0901a98fb001c8a483db176601a402480ab0cee1d7c3968137237e315c62d8c7785c2280262dc3d91975315e8a48a6b8c6e281425b82e1099231420d5c17902f633ba003c051000e06ac1de8a6b072e09ac1d68c19078e444c434899b1a0529ae1de84c106fd06ae003813714d606ac1cb83ad04d6014417e830919b6412c0718cd9018201cc415856d195d06ae535800700a204dc31283df098213740d58c4f194e085e2648b26835706ac13582ed042e168c2cc4a6b94d6001c135805105fa0c241e68cda94d70144535899b035529ae00383db075a09ac02882fd0612325c028899b042f28541ef862509ba085c62d4a1580a209ac17e830918ad085e034804904c602ac338877f0e0604dc2648b2b164a163c886805918ed06ae0bd8216800f001c0d583bd072e0e1e8259152835706ac0038ced00a20e1c64e8cee870f06ac0038ced01c6326409b806900a2012430a817b070e0e5c6338599015619cc3c086890d5a1bf48258ceb0d1a03041338cb1034e15b41c789ff167208541c6800f063a0c7c17186310b0604fc24e901a8d1b01cc8d5882a870f06ac0038205879a33b2003c051000e0ef426082051832471c68e4205877a0e5a003cc89035604dc02891d9072e001c6538ca3195618dc0718a05106603041708204800f05e40348049035647641cb8c67015619dc3af872d0ce61e0437e86710efe197c09b904b070e001c17089ff142a2812003d04b02f201a40288a6b000e450c133868c94d7343465d80e32391001e0bc8397026e014431b8833096e130c53580c104ce32dc003834d0805001e261813700d2001c1c4839b080129ae09a80e301b643cc630816700a7054487a400794d601242e785c70632001c1a5805b0a6e155c0298b3e870f05e40348049015619cc3c086fd0d5a1a2409b8d1318fa26d407182e1034e0e1c1c487eb0282084c1cd8079029a088c04c8bcea3b305e40d5813700d2012405c80bf07b6319c05586710efe199c1e68d0d1a2618dc50282e1196e43cc110821d005a0064011822300f604040a6810d17f50bce3c086fc835706ac02882f309814726039826701812f8e03a839485e70f640d5c13700d201240d5837f05e633bc0bd904b19d60e5c6338599015619cc3c086fd23b247a21bfc3c1077e46ba179c179035604dc0348049072e319c05586770ebe1cb48e4904b00d205e402480ab0ce61e0437e813717c60dfc8ee82e1140a479c0bc8069026e19cc3c0868905c2050c073805102360bca8eec6770ebe1cb433987810dfa05e409b806923c631f25f1d04b0ce61e0437e813700d22f8c8ee82e1140a42dc8f3c38f23cd477682586730f021bf409b806918fa472c8ee4be38ce61e0434486710efe1c0c32f817917c547b606d80c0a3d7012405586710efe197c02d8005217106ae09b80690092185405c80bf077a06ac677817b20960f6c6758c670b3202ac33886730efe) (q (ReplayFast.packedGroup 6 0xbc05f80b9011201441cb83cd187d12c685682d6805f02fc05c8089000a01441ec800709624524869802f215a052c01180ef03de145c8a490d3000a001c06883bd094a012429583410c6201ac05586790e5e1d841c3856d238e46ba318ccc1197632fc31b835f14f112c600283d9000e022463380bf017201440178397a15a052c01180ef0442412c00284a5063e0e1c2b6838d983a047c5fb438798560dfe08f8c04863f013c89b402f81a20ef405f80b9000a12940248c47209644bc61e85bf027608740368c2f176a088c055802f0746440403f4181a15a457209bc56d182502a6055907b0ce102661308c8e80af01c4851814b01de015c060408984da1f4202bc0db02d501560028051187232c403890ef0295001e0be8181184a42b46214005800a03340678c53000e00140668a14800f001406780cd18a602a40288137000a033c06280d10112026402a826910d2015c2cc8ceb0ada001c49a405780a204dc00280cf018a0344044809900aa09a443480a901860b844ff87eb22620f3c02b90b722c1015e0288137000a033c06280d10112026406180550fd644c41e78d1d11f6001409b8057139e0fc43184055815204dc00280cf018a0344044809900aa2f142cc8c990f7633ac2b68935015202242cc8137000a033c06280d101322f143dd8ceb0ada015c0fd8a6706d233ca02ac13700aa02a600280cf019a314c00280c5019a443a04ccccb19da344c87982e113fe15b41c6408981120f441cb8005019e014409b80d1013201546614089800a034406280cf026e332c67690f300ab0b8447d800780aa001609b8051000e00141de80a9063e0e1c1d690d70676022489389b511e607dc1bf4387863e00141de9116863f001400381370c4a0c7c258833b070e0b844ff8a050b220c5463886a5860227121c3c005070e12c600284b104ee40a2258c005077a0144258909f098233ba258c05113361a9409b831f05c212c465381f711f51a9600284b1223207dc18f82e1026e23ea258c007000a014487483c510650c7e0028007026e014418f8c1906760e3c1e3899b235d0e3e3128599198201cc8cb8cab062a31c40fb83011209022600280891a260f1c1c6d04b19fd0cee8758cd4863f00140749143078a12c465d40e9877a077a04ccccb195a09cc6074005800e04dc18f800501d20eb486b87af01320cec1bfc049009e23ec49c89350b1e08342b68bb88133001c00280e921ae1ebc1d6831f011204dc034813500a2012404c837f136a323c0fb8939126a163c8a19107212244321bfc00501120c7c1e68099996e09c404c40e9800a09e404480e9227e455c65140e9863e03a4129800504f20224034804903ee42bc352872f0cf202ac0bd8c7d0b4503a618f8089000a09e48a0809980a20bf417f8049196e01cc8cb87bf0442328c11181a103ee09548614005863e0224003813700d2012460380052292474405586730f021a2435686fd01d20dfc63b8ced0b32412c675868d0ada0e3c1c6800f00220e6c09f8215029a088c1138bc501ba02621bfc0e9011200148a4813700a2330465890a517a503a60448c0700d2012418f8007000a45248e880ab0ce61e043568689176603a41bf8cec81d309dc044813700d20b843f5814302820034074814d0426088c1138225227e2fec5e48c8319ca011405980929767452465b837f87a23392002cc07063e04dc03480491766319c05586730cea1e043b786fd0d4200141bf8599209633ac8ea838e86ff04dc63382e113fe412c1bf912919550dfe0248cae800b0224603806900922ecc63380ab0ce21dfc32f831f000e04dc028800519da081464c8cb12096303c0fb8ceb01620dfc674803118ad0dfe05586730f021bf42e785c70a2e14dc85c8369183d00165d98137000a32ac64491d8800b301c03480491766319c18f81f7177a0dfc88680bf0a2e0c7c0fb8069009202ac338877f0cbe001462bc05b069a0d225decbb3063e001c09b8625198232245358637062a474c628437f80e60c7c1bf82209767301c003806907b62ecc8e28c57177a448464c4bbd80d2012405586730f021ab434483db063e001c09b82e10fd6050c0a0800d029a084c1118227044a43545de4c578112301c0348007176647141ed912119452ece1ed8bb303be32c25d9cbb3180e0f6c18f825703be450c6478c9d069a01a402480ab0ce61e0437e83db000e04dc2d1859d0162423c60fc3ff002240e2603c17902de31625decbbd222231d25d9c31f0112328c65b8ced04c201cc139822102f20dfe0d091be863f0224003813700a2332c18f837f19aa435c64990e9079a26d4656856d126a07ec669836900b2299a4dac271181d0dfe18f82ed0112001c665858d07a245fa18fc089000e332c8a283cd1986335409b8cb8811302241e183bf06fe12c44da4089800e04dc18f90d7011224dc19dc1f71949022600390cb063e435c04487af00d201440248c93067602ac0bd88339336333a19dc0490cea1dbc3508833195a01cc1388221067606848ce4833a096331c09b8c06863f432c09b805117660c7c8a48c1f10662f4e8e58bd29067432c18f9149026e307c09a8832863f2ecc028831f2196319c8d5813700d2012462b85991932307c41581f700e6145c88a90b90446453a62bd0cb18ce01a402480ab0ce21dfc35c91ab026e) (ReplayFast.packedGroup 6 0x2efc6288cbb196e0e8c18084c91445003e0028b8905c211d40d44007800e02d405d816d00a630e461e8c3100da01341309179026e311c2df813b043a0f1c6178bb5044600d40a5800f018e30b20a5c3a71875014e003816d017602d400285cf0b8e01a40298b931932013487e831f18ce16648a9814b196246e42df822118fe009c1c0853719e6409c28c81f519da032c85c414b80a60c7c2cc800719d6174c2e3856d02960b5a108cced19d6189c5e283b702ce0e8c0a88896829702bc0c5809880a7174c2e382d7063e014c68380051732001c05d80b50316340c31b814b05c20b7c65a414b9a0600145cc8a0907be1952029c5d30b8e0b5c18f8007015e02ec05a818b06fe0e1c1b590fb0296006401d822100a5052e057806080a7014c170821114d642dc437814b18e1084623e821118d62f2c2b6815110e9014e6608bbf18a2014c65d4387800a2eac25d8ba316fa42dc5c4813b02ce0e160298b6e86ff001c0c5831f06fe0e12052c47d216e02921bfc0bd015e0dfa1c2c62509ba00145d584bb17462e745be863709922caa1bfc5cf0b8e0174032801b06e214dc1a5431fa2f2001a16ecbcb18d634340a883a310d506a631284dd000a12ec5d18b9d16fa13244fd4007800e001418f8b78800f001c002831f1725001e03482dd000e01cc133821d044604ec2df817906fe0c7c0d4438181be006489641a9800a06a45cc437f81c60f34060431f800e01cc13382df85be08820d4c00517560f1c5c2804d03510c76071918e85bf037c0d542dd800e0f6c8de41ab803201720d4c005170a2e745c08b6f04c200d41d180cb001f46d403f4007801e001c09b899b0355001e0d48c3919ae001a0d4ccd7035502660028b9323ca077c1b58061007a00ec87c87bd1185022601d806080af0b7c23f84770c6615a42b1901a801f174c2e3800f05ad014631a82dd072d003e0078089026e266c02b80df00a206a46758c5923ca16642b681df06d643ec04c88c302a22f120efccef18b2189426e8ced09922c920d4c99b026e42fc17081df0352327c62e91af009a306431b8a090a360dac0558099018e2f1a0d4c2e113360f1c2b687ef13fe11f40d48c6b0f0219cc05580c701aa2f2c889836b0131077e170899b01be31c410880a506d643ec04c886f029705445e740a59a3a189426e80a51a2504de89d818e814b0b8485b89fb099231c202bc00517262e645d582e10ada27fc4cd84ba805f00145be80d51739003e65a805719820f1c647804d000a2e2406f8c3300a242fc628802f001e02ac06390bd177d026601d902e801f130433b875f0e5a19cc3c0868919820f1c0028b8901be32ec23e88eb027e003c646402f98a232d466083c7191e0134028802f0156035466c402f98b619cc3c08689005e32c202bc0051712037c13683db0182007408d4055807625e2028c05104ba096c64c4051813232c2017c47d17d10016028802f00aa029413a82c9000a052c688813707aa015a0a5c0a521ae00ba002c02f014a014413a82b705fa189418b814b005e029402882750592452402b8005026e0f741d6414b805e0294164914900aa434467a8630814b412c0178051014a01c40a5802321da0294856802f03be0eb4002c055000a1294673856d1341077e0288475026f42b402a8137024605fc6354137981605d461240a5826e015404e80a5005e00140288049186230d40fb81df00e61efc138822104460bf40d090c883bf00bc8bb863080ab412c18f802f00aa0adc0028c3680ab00bc2e985c703be0c748568055234e0c24169431d819a001461641df805e01442e985c703be094417e837f00e242b40a582d300460c24110831d21cd0dfe017805104a20bf40028c3104aa456c61a41df83be0c7e028914a83bf04dc01782ed000a30d461e8c3103be0ef41e3917e83bf07dc0028c3d00da00bc02480ab227a19d48668c32826f00bc00280510ba6171c13582fd0612459c169402f800a00bc8b58c3900e201440a580ef023e2fca017d04b03be00bc8a4863100e201440a580ef215a0e340ef802f229218c40388051029603bc8568005094a452409b804f06fe15b489b402f800a01441ca802f03be319c1c0807100a2052c07790ad071a077c633802f07020014252838704160c7c19d83c7070a0e3a18fd15100e201440a580ef00aa42b45f6847300da0c7a1c3c7af070d0e060028051188e18c461a8c3d186201b41e38381072b266c003438183ee033c0398049070104de09b8c2a863f088c0fb80492229077e1ed8ce507b60e541ed8051098200bc1ed81df00e242b4028814b01de0c7c239cc11023e2f9a18fc02f07b6077c03890ad00a201540a580ef0b4609cc0128649063e0d2c1c681a700d6423c1e28c25023e2ffa0efc649000a014461e8c31098200140ef8c33034e01b461a80cf000e310c8e690d4872f11e4239901a872b001402884c1000d015606680cf18a500be00284a5011200bc2cc80550ada2f6202ac02f00aa099c658402f81120144313802f096245241348057072e18c41ef8075072a308c89844b1a09602242e985c7096219e23d7c07100a2052c07790ad000a12942b6831e870f01c4028814b01de42b41c34679800a01446238c310c6216fc4cd8c2f188607cc31b89548c6300148d14397800a12940288c3f188e21a4897402f800a))))) (q (q (q (ReplayFast.packedGroup 6 0x72480c4007801e001c8a49157026d003e0039149000a189c0078053172633ac6618cb122ae16642b6805701c2017c030803d007e00ec87c8249190e1ef4431405f800a0dac5c9405780a633ac00391491962455c2cc856d18b200145c980550421014e312800f062a001c8a48053198e317465a830106fd014e312800f062a001c029809900ae038403c82e101d2017a03cc0e10c4a0c548a48cad19823144180836b0112314430a8167071a2efa02bc007001e189418a80532292026402b82e101d201e402e80a5815e02cc26040578c2a32b46608c510602292c5228a3500ae272203cc079014a0b846678c6b06020c7a074c627007a00ec87c87bd077221bc43a838310d502668ab800680a745240028b8d00a633d4074400f801e001c002818f1725003e00780051732063c003400f801e001c0c78005175600148a4813c801f003c00382692249003e0039149000a003c5c98ceb1962037c8ab85990ada0262007c0072292003c6818cb505c2077c6838637000e452465a8c5d000a2e6431381a902a62f1c0b3824d19020544114886483bf340c62e862522f6137467f8a09099227ec25689f2801f001c007818f070d06a606f90bc801f001c8a4917b001e063e0a980df04d245243138299217a09320a9c03f20a1003e0028b8905c206a2003c0070ba6171c16b818b1335001e003800f1872189418a8c310c9230d461680d3187a01b40b9804d1886473405586710efe1ae4180815318de00145bc80e103e207e461790e11889054e6218c2d000a2de461e818f0c4a189c61f84dd099228cc1c18a2300aa0eda007c00f000e33ac0348c5902de054c8a981df198631640698c99009a09542cc8625062a08140398217043a088411181af22e6445210bc0bb017e1302102c0d3009a095405586730f021ab465881a70ada085446a894c83bf16646758005172633bc23e868d03be081410b85990b9e171c29b882a842f0384313837721c2018400c803b049e087a102c005172633ac677847d03be03841ef85990d1a31640b780691986034c64c804d04aa454c05586770ebe1b8433987810dfa1ab43448cb104f6470410280c083bf33bc62c862519da137410b41539932077c0a94295807e01820efc3dd22be13020a9cc5902de01a467783c508fa054c37f8cc301a6013412a80ab0cea1dbc3508cb1000a2e4c07083d11986095402686270b3a280459a8517041a43c44d1824903f24384679415398b205bc0348cc301a6013412a8cef078a02ac33b875f0e5a19c43bf872b08fa1634312861519da13740ef84c913f62cac25a85eb0c761e443ca87930f0e1e0c369876902a60a8417241538ace15bc17186230b76054c1cf8409093d04f68718b88801f003c00386490ba6171c3128315052a04f464f8cc718ba013418080d3072a470c681413d852a174c2e391c30c4a001c18a800f027a0e046498c5306763354667804d05b90c7e4e289c708fa15b468e42958c4a001c18a800f0c9205e40348295193e331c6838c5d009a0c04069838f072a340c18f84c1077a0e1218fccc718ba034c0348bc702ce0c7c0a880bf110e220c25e85910986429a1cac00517323174683817900d2306431b80ab146e273433881390efe221c34b90f902ce067c06c84c9098e33fc81b8d00871f331c62e83010c4a0c5465a837f85c2272214ac007001e0a541bf899b07010e160268073017e0f3c10e82230472437c85581f119050e063128007062a003c1c08055000a2eac5be84bb17460c0431b8a368703189418a8167063e02c41c08301071e0e1402687ff0c6e329a1c0c167070231c463590f521b61ef21c7c61506020e141e382dd17960e360a8887f10ce221c02b8882870b34745e7847d02a221fa1c0c00517562df41c28ba286ff189418a8c9318a60cec66a804d05ba20ca18fc0730c4e42d410e42dd8c9205e4034847d0c6e28dc0ce819b096e02ac8c0872c852b266c09e40e9800a2eac5c48b7d0ada0b84862400f801e09cc0398221035e087411180070c9205e40348295193e331c6408c5d009a07c418080d301d242aa14ac007001e09cc821862700e609cc10e8221035e093c111864902f201a400280e9052a0f7406080d905ba2e3214ac625062a19240bc8069052a0b7406c82df87b6030216ec005170a2df488f9135009a0c048554295800a18945c68c53199e036423e80c107a2137466584c9146627ec1778b2a801f45e4003800f196a0b846638625062a31741808475138a27344e18d02801f003c1e884c10279084e33b80aa827b1894003831500a60154313824b02ce04f41708213052a11f46358c1b17950a564e289610602089c5db421398a62f0c667815108fa21ba09eccad177e314465d8151060211f443f4053800a2e245c68b7d09760b84352400f801e323c17080071926189418a8c4f0602271423e8475194d003e003800f0c92189418a805308ea0364026817900d201e417081a705be19cc3c086890d5a084c11190ff05ba05340a0813d01d60a5216fc2df1996318468680d30c8d0b7e1df80ab01ae035462942dd81b243fc0b2814b81da046a03cc62509ba32b46288cbb196e0c0423e84c91465014e3128007062a189c1db816708ea189c125862509ba014c17082dd08fa21bc4eb89fb138a258403c8199176d014e31284dd195a) (ReplayFast.packedGroup 6 0x15b435d4a6788fa0e2251bc045022128ce3188510944701cc13880c0942b1b9c1824a0989de273e2f985da813710ac2c285870135271e05f80b303de0064030496187a625824e2c243053b036c04b4297853a02c414b49c3a0b21ba24dac09102d52686804863893370bb4189497989c614024b9c409086e10724b6c6430c5d25a62f19174822703bc0a2410f8226005c08745a587ba16924b0c32106891d5e33a875692b30ab42db85049273037404b49358c22144247dc4a709161342479c5790f191226256848891d70bbc17447bd8bc61ef246ac64509ad230e2ea847490ff1b5482c916290d310ec84444cf8e2212a439984ce890b129c24248658ef617ea419c06900da1e1420587250e261072415c5e30bf51ffe19b85150e0904f62ef813c8fdf042c1cf47eb89da13ac0144789892e1e223e8c0ff02d51e1624687848f7b10d42fd415d820e05723d7c60b0a191e4e28985a90bf51e468c485f685d70a84175478f835e086a3c6c06d00d61e1a3c5d1890bf51e2603480670332056a3c3c4e50ae51e1620584868f0701b41e386708f03005c0e9477f87762f8a3bbc04503b11dbe2ef81d88edb00c4067820306b2016a3b5c3d10b411da60c180f502891d9e2c483b88ecb02cc05885a28ec709ac14c4761819600dc1d4807e8ebf0a6405f83fe86eb0dd4032475d81c60a623acc3cf097d14c601280f101e60d2c296c52d0a62176a3a9c2b505820c8e19283230bb51a7634e81e28ea3145c1a3474d879a0d12372c2430dc919e633c872509011d0e00b811a8e83038c14d4739878219c239bc68900460432397c48b09791cb616582c50bb51cae1ec834a8e4f095428c85968e3f0f641a4471d8312052a38bc3d906851c3615082e48e030ea403e46ff81c240c237ec3cd06851bee3048560848b0914317430b861618ba37cc2550a3241140f141db8362076a379c66300b51bbe01f805c8ddb0f341a546e58762025a16fc27905bd1b861b582948dbf09e417e46db8e060f8a369c17b0ce11b3e1e183e48d77094c11281a50d76085235bc5110c62133a359c0ed22fa046a16ac0c9006a08ac35942cd859a173416a46b380ce4372356c04d21711a96026910c8cbb185c32e4053809a014a350c06b23511a6e06890ce8d33095c63746958c2e4032349c045208d11ee033847a8d1b18747074689808a074a342c6172125016e024805a8aeb18642ba45738c3215ca2b8c6190ae1122630d8488890b186c24244818c3612020f0c04d03c101fe033807e842b01ac10a413f80d204fa0a1c069028501ee033807a871701b41c5414180d205020f3c04d03cd078e02681e283cb01340f241178096045a1c4c06d071101f6033807c8103019c040421980d6086231cc6170c710b9630e82e4890f186c24344838c36120a175c61d05d50ba630e82e885cf1874173463b8c2e18ea33cc7770ed519de3bb871c8ceb1ddc3a0450f8f0e143a339c7870d65004e3b780128ce31dfc8eb46558efe1d72326c77f0df5192637786ec8c8f1bbc36d463d8dde1b3a31ac6ef0d2918ce37786848c631ce439b46238e721c9a309c7390e3d184639c87168c1f1ce437c460d8e721a4a305c7650eb116fe3b2874c8b771d943a144b78f2612da2ccc6e50ec5164637287528adf1b9438645698e5e1d822b1c72f0ea1146e3af86988a2b1e0437945138f1e188a288c78d0c45143e3c286228a1b1e2c31144bd8f12188a25dc76d0b7512de3b385ba8027193400944b58c2e18f2258c5ef211512ae0399056894b1774309449f8bba40d223fc0e12045026e037809a812f01bc04b44798bbe143a1c9c075072508860398220843701cc10d421d80e6087210fc073043d11de2ee860a812b01bc04a409380de024a23ac5df0a1911ce2ef8514885b177c288442b8bbe144a214c5e108590ede2f08428873f178421543978bba18321cac5dd0c210e3e2ee860e828b01c40a2414980e205221c6c0730d350e1e190903a870b00fc817438181c243821bfc00517550cee0028ba2863f00145d042f7800a2e7217ac00517310bc60028b9685bb00145c6427b800a2e2210bc005170908460028b80840b00145be41df800a2dda0c7c00516e506060028b78828f00145d3413d8b0a18ba09bc6cb01d31d9435b40ab84ae034c180828880bf16241d94057895a12ac8ed405184c201340bc82f100a242ba029c26102f20b8485782f700a31a843b786de805f1b94380401180ce0324115803500f5001e003800500ae001c00280530022017c8a48625062a001c01790ad000a2e345bb8b7d0602440c0028b89171a1854313914d01de2dbc1258995044e25b44b4818712e625642b3856f00a22e8a02bc02f1725014e5cc802f805e015c02e8979015e014a017c0ef22fa2652008c007002200140178b9281330934044c0db053500460038011005f037c02b805c8023017c1349149000e00145cc8b8922ae2eac00880e305360f1c12e8005215a2ddc0258b7d02e601b404480ab023a031c5b9914d16dd00460029149171215b41e3825d215a2ddc0258b7d02e601b41348b9d005e02ac33987810d5a1bf404481470446085400881a507162e041d1916f16dd022633b875f0dc209740028b7d02e60bfc17a86371746061c4cd4079800a2e4202fc181000d015e01e80712309014e0b590a2801f)) (q (ReplayFast.packedGroup 6 0x42045a250d1895228ca867c61909ca15e481ed03d0a0143361e58427081e0e62865c3cb080543260598398a18b40a42fd50c3a002109a85fc109005142f683e85fc890312b424050b9894628ca85bc5eb095a197285ac39907960eea857c197110142ae65884729bc7179c6f150a78046009411080bf07313f2e05d80bd1f95429607f9162a13f04d41755093804a006c088509181fe0aaa847c3f50181422e2ee86410c5d422608291748f0f15e43c35081886e2c3a83dc0ff026a05a2194c3290731419e833870c973318745cc505d85de45c482e870ca0d318443a25061a2c641f48b84fcb8442009c1cc47979f961e5a82bd0690c75411e0e0842aa08717ec81dc77320731b1c3888e1ea06f16e420e50358c2e3afa32bc5530cad24d649a8420a067416415750318b1e29ca817c58f168d40b62c78aeaa05332bc3b9440b88161e14830841a8d0b163c34240a981ae02a2007c549001d408e00d81d890d31024434496d8bba25b2202c4050bf9406e175906722a92dde5bb85fa8aeb139c2c78574a02f14dc2ab834290d3179c434500d83a210aa7e5c77522e13e1646f810715e53afe287877322e11a36177868c983f185c2878773183d39f62118e2597660aba68ac19902b131a668a84c5099a31a2710c2ed0629387e20e8e158b720aaa707c6170bc61e2a6f4d1890bf9345663184c91a29378e220878a974718b45d14cd581ae0a3a60ac25d182914c61ed85308df307e437c4c57806a33525e4c49318ad05ee2468bc8828705ec0a1470181961c02329c0e30ca512262068488890b122c24246a184ba1a8234cc0d30d313396245903287130efc1c44033806633925b7c57916dd25ce24989729067123441946e581ba1b9267ec0df225911ee062847a99df01a403690e48293052401290a3017a0e640c280068fab061c67e45238a4633ba3d7c48b092a201a3c6c06900d60baa074c83d0f1a18642bb87d50a1a019c03580e9045e07143e1478d8c3215dc2c388390f5e1e326bfc27d062934ae07f82ae9a3b04145de4d1388c20e3a686c53f038e16044bc4d078046005c0ec4c39834e30e267fc48d19fd340e7dc8fcb0ada3e12680cd0116aa15fc55d4d018af615e45594cff893612644484b658bda179c2f58b6499fb03f44ca4cf589224202679c4f100510e2618d839d071121862928c44895706d4255484980720d4427d83368b3f167c0e281c910c1167e42481cb10a916762ce80bf0b3d33be2e485c10b9e17540db826903dd2b8e21e844308922b8a676c0df18a533ae0328063016633a600d834289ff15fc27f4ce7891a102c20d4cbb834632ea432c1d30855119e2f085dd08cd184e2f384310c262192672c157018e01f266cc47519af17541cf4cd5845601fa32bc4e908e90f9e32b83e683c3068c0f04cd38c7a0aba667c5e70bf5332e2fc907d0555331e32782dc9987069c3564cc184b6441265fcb7722e132ee0f88c509897312c13d4cb99b520e9c6954bc5891a2f12343c68722c532de27285790a0132d6274847898e331c46bf4cb18ac2157c274842a995f1b1c1574cad8bc618e2655c58901220eea653c2ef20fd32962e585d905ad328e36382a8993f07248aa4bff97fe17f264ec1cb0b02141a64cc6c922c5324e3888733191f124c2684661866e14543304c8d8be20b646094c898b0e18ba643c1050845320e0f881f31b1132065f482a898ff17542134c7d823a350233fc67f024604a470a467f9c4e047c73e411783ce19fc08b4c779a86047469a49a182463bea398c9a10e6131d6324879a98e307c46c54c6f8d8e0aaa635c12302523862633cbb322c5318679181fb1ad531760fb81f31e59316e2c3847298b307cc6d84c57820a25ca629c37900c9314612a86ac989f068c13181e2988f109c08846f38de61c1a61ac03b186931161ed8344988714ac84a4c3f816602c42d3414388fa050a61ec04b02fe45b261dc3290bb530e612d81e6986f05840894c3581b20182619d19f02cd1c861fb84dc82b71c840ad4c318c8a18ba376c6ed06f530be01e806292b317c42ae84768e2b118c213450586621c5420f85b50b7214145f482aa8e2b1c5438c85bb0c7a2562616c5b7055930ae27284fe8b5b16b42d78bb6984b18ac18a4c23875a09e42cf4c1f8bc617da60ec16702ca010404b4c0b89d2302a60dc5890122092a60cc5ef1827190c1cb469d8d3a016a608cf851c0e089c7c94c0f8936040c5de4c0b8aaa11d2519ca3309a1301e1f984de980b389c71081511b9d2ffe3b986c722c52fde34382aa97e7117c2134bed8a022fa62dd86ca97cf41648aa41b3836645525ecc7730d8e45525e9c4e50a012e860398ba117a605440aa8e2497a72e8403780731b96053c6f44bcf870612025e4c44f178b102c20e4bc3820204143d44bbd881210f420e4bb9892a12f25dbc41d176b0aac5d9c63d0e312eae037807102cd2e9e00a801f03a52e8e3b7824c974301bc03980711bc63afc0ab8e1e973b005400f81d897330a848324b978cb610725c9c0b7015a0a625c8c26f036a07ba5c6c269212906f636882e4837706ec0de85da9713038c2004b8580da0f143384b81873a0ea47044b7d8bd218ea5bcc3db0691194e1e683fe8a3b088c28e42e38c3a0b8c3294b77a2661dc25b9d0170bf12dbe272850494d70e8c1ce8dd28d77) (q (ReplayFast.packedGroup 6 0x48d67d48fc30c6e3f1a910c5f32456176a62ed2211ad2317478e519f88b6467a919c1c522a948c6169922f81f2176a916c0b1015e0bf2915c2a5245948869159220a45b0a9c0144eb99b763ae40918f14a01709dc0f74ea78bc6402a4d0cd9713423a9a8c8cf691e7607cc6ca42e985de41ac8c882e8a45707f40f88d769f2736647c981f71ed948a6800802902120eda913c5d9059d3be67d48f9106023be2912c2ef05c9488e0828e2ea4433d6462e8d84a43f29e41f08ac2a43b03c407985da992704146494a1d943a3d640fd8d84a43745541779066a42f2f648b85105810a059a656c5e7152924be2f3892e962b17e48b891049453179458a4a1d83f2080c6bb47978f2e32b250dca1b08a6287250dca29088e286a90ad2172429287621e8a1ca433072c5f6521788762bf2567c455159d48562248ac694bf297c229843d14c9484e579843d163525d6224845d12e9484622a9210959f1124567521188922b4252fcad3088e297a907c5e30bce2c72906c4ad203d482e1f98427081e137c31583b30ca2136289ac1cb226915ce105837d0ae5482682583b2a40f172c213457189ca15c22a3c5470a92242a6bfc2ed1afd48162f9853695e3185c30c8af08c732b642478a84886717ac2198638a4070bcc38251658bde190423290df8aae11da543c64108ca301a1fbc3f7091a123c54343f795b6126455043ef87ee0fbc0604b6f8396437c5b7512f891e2aa2679d12f0a0113be2778cf2886745942195201855e03fc2144b778bc62dda357c7130d5d47fe35883e2a3fb035c1f251fb8c9a199a225c44b0d8947e6199833114ad12061c18480a3ef2c9c2468ae0955f2a342568aaea3eb24442478930a3e702340b5502fa05e2d3a875c1cb21d547c62518b1ca26f113c0829037897a41943899036a06744dc2be857913591cc639884d0946706742218a32845f072c819822ea3a3124c8e84c818396072447a4bd383961cee6408bd28c6718cc39d4b2d8c36186459651ef93860aaa8f4c6c70d0142e624590b8a3cf0f5c61d8398a11f0fb48475069884241a4615453d8a7a25e24c1c1cb134526064c08982a3cb0c8c1a54bb5820a2ed28f1c16502ce47760208110884704142114a6188a610f4530500b8bf6402c31d43fd817a0ff28edc11d09a1476623586ec899f0f545f1448387962f8a225d05f090510e622584cf087146f600c91bc953b186c30c8a9ca3af0f8452e51d589d2474e2c28474a3a3122c56c51cd816612fa8e5c50f0f2a18e28e3c3d50725456e19684388d5f04140bd4013834a004c35791a095ab18ac2394a9796721e2a53ec45521e1296e274842c931b2a5c52d47358e6a17ea4bdc97b0b0615ec4c6497b950615f44bd4a7b826a456a52dca5b092a122c53d4a5b94fa123c56a49cf8bbe13a44e74a4f949e125452d4b398c322ce23c9c7930c7a0aa42d985af0f1547162d982a8a2ff45fc28751c395da15f44c751c18b0a006c04690b495cb116c57251bf850a0c0a8dec023022146e625484a715f946be08d82cc90cb009c00d84eb10c946ae2378426a353109c31588c2a34f110c4cc51a388862bfa8cfc44908ba298259bc61b0c322cda3c9c77d0f2542d685a83b8a33b0ee48cbc0dd08054626133821aa30b46142bd857d131146164dd8583157d46065b4857d137d450e8a1857b0afa26128bfcb350afa268a8bdcb670afa26f28bbd1770af615f44c351779372160c55e51758aa60e528b9c4070b72424285fc5d509da13ac85f839ea2df0714154516b880e109a8b3c53707b60d0a8b0c58518154246848839ea2bf06c40e9515d99461e52240c40d090140ce81986b49673185c30d8b38a2b703fc0b251538a1e1b9c1834c93886e324a8a7c4e90a7210b28a5c585085545162549084a2872aec2c189b6a27b125c24a8896a277065c519513796aa16044db5135a2e244ce80c87730b6e328a897c5af190144a60208092a24f12542458a9c82b3065c0ac512597d225e268ac4971a292a6624a848b153144860e581c911dd447e2f984f10bb544660e581c911ed444e25684a7161123468898b2909222342889c48b092e231a888c0590265443e138821a9547443c24584951545443e557848f16554436552848f16412c062f185e7160121462458850a20b17942f38b14855b44141565107838a24ea882c0ff073d2fb65f682aea20712744295101a2022abc24e88d2a203125424b889ca1ff01141cf50ef839643ba87ed0fd0916124445150fd95aa125c45046598cb217e25b9c57916e630aa87dc5810a1d102e246840a91cb072c0e488e48dd3126c374440b8666102a87cc48d09322a6220ec10508393ffe08290c4917f18f47ff46e9891a124c45f46758cea1ba287ac58f0bd218e254bc48d0932124c54b50f388762c2a878c105208543be0e2892088472ed421150ed99763722875c1c911f143a625486388e93150422287490bf5439e273858f0a3d43965f482aea1c717cc16950e18a22184468e4c3b864e30ea669ccd30a2526062bc8980935718f41564983935616042bf8982935726ac2c18ab0930315f42bd89809443288424e887ca1bf2fa415650438b5a410a86ec5e30bce22f2518c5e7146141f683e85f6a1ab07244bc50d387960e4a840c6cd0c7a184428985b10841385670a8420992712a46498972968b) (ReplayFast.packedGroup 6 0xb6c5f7482b9242251421d8928904b0f6c1a548218bba0b6c5c7481b943a3e4a409ced303f6354a405c20103ea35523fdc0fb02891fe663887fb1e361fe463887fb1e36359a404c8e5120d1fee63881ff040207d46ba47f983f2358a3f6c0df00c91f9e24d849d15011f8e0cc8cf48fb7187430c87f08f6f230c5f945678ace1f6c3f1806f00e203fc0b187b68fc7159c3f1863d0efa20ac42347e3a2c61fd23edc44910411ede08087b68f57117c21447a98f52202c24588088f53123c24a88248dd3117c1db46b789461ada2b3c843017200841a18539191a007400a856708c62eac08684288acf4b5c037801d002a01c408881630dd201bc0388015003a04440b18bc300ea1eac3ed856705421ea43f692db0fe11f6e00a801d022201bc038816317861f6c96c82a10fce43843f147db80de01c40b1861d17ae2ebc5ee81510f411eae3fd87f9176a1f6a2b3c06f00e2005400e811102c62f0c15586cd0d8e183437387a90ace1fb44098bb510351ea63d587a9176a1e822b3c07503322e8468a8e2b060a159c17087f0a5b706645d085671c554b660378071002a007408881631786419271bc229044e38da96bc0b90042210c1a19165069547be15091ee9e3707ec10182011e354b562c29256a30f461c8aa52d39b8e13ec6e952d1815a005402e52cf817202d425f52cd8536091a965c46308514b262a481c9205245c266bccd7229544be30c857b093a143a893c6211ebf15247af4b2b96561244246886c965721bc24d89e49193232424b8b2a90e3125424e8870964b449c8978b24a01b161c80652c7849a4b1606d8094a58713b40e7914aa583125c28752bb8bbe4aea95fc33318554af60a98316a24317742f0810515e5328e1a98cfa8b6f328c2db8502a20f44c429b49a5a242441c4d252bb847e0752877c5b70551262e87785df0bc2262c47450ef8bbe178487752b98bbe17742b0498b8392262a954c5812551342e12a81e298bf10d46348c5f098e133468552b7831a136a66ac0d719a94ad62f982d6a567072490b52b1838e32da193c32707314aae07f92aaa55f1784956c2cf05a60624918811aa557458c21a90bca553072c2d54f5f839216aa794c58708f131c67948c711ae13ca679481f703e63cd2794cf2903fa3d7a953c6270492312a0cfc4c9033d0b56180825705a91dde0d68776a26b178c2c09134a0a7179c2519052a4ab00ec92a5227808624e2822c237052d2f3e2068bce9bcb0f7488b4155a44e05546f240c98456032482252a58b0a11ca913c1571bc919862e59226818b00c418d83a70cc2031402d52a384e60882950c3cd069113fe19784fe9d83126c2874e9f8c82118423b4deb803601826f2cdeb029e37920aac1551d8114ee29d8e9f12a514ee95089430a762522950c5430a922d4a8afc03f22bd3a7e5ac853f16c13a362a58b588d7f067c28d86be9a7f34fc09781231d3d34fe9508d3e9a7b34f40978e8ca54304946c44d3d9ada049469e42bf83de0afc0db529fa43a043209fc1b10eed03ae075813ea53b06ec10d4527836a149c0f7529b8292060294cc0af017a0ffa94bc46120e942a68b1896499ab09648548cd486eb03841ba5295807e07640e992938b0e11d2948c64109bd4a3e274855308f14a3601e8110a2670f4c190834a99e7146462786a70b22153a51eccf3147a065c4434cf3833a06544694b8d84da12bc81545238a462e342154c6f820a31ba2d5d1330b5633ca899d1330bf1410e083849b20850f961df83e4a51712cc1095289893a37a2943c64108ca11da942c94d250715ec48b409f8092027a424c39d10914a0615982bf23c949fe070918f831a463a137c07304de0302746c1231d1949f68b18bb3976625ca93dc587181531d663a9238a4f3125428742e785420b9a5fbc45b17ed49de08f811d1abd49d6363861d054245cc25b4b97972e17da939c58719ae10aa938c5332015335612c8cd4982b05e460a526f81221d9a2b8c5790ae143f632284dc8dd31ba487e526d8b124032615c5791855315e0648c568ca70da432951a78b0e469a935c03f20e149a614982910181499e24784bc976b34741508bb4a4cb117c26d5263820e458a8adc49922b5498667a905ba0b6458a92fc2a117ef04045fb51efa3de48e292ec199092e134292dcb670af62b0292cc24f049a0a44110525780de01d41dc4439892610e2364c2a105de1b2292ac0d9012d494e2758474a4a302dc0144a53831a0bf2527ca4f092612645294de3892a378a927c4111329469e27681cf08f12d960b5816701de28da514cb651451415e25486b698fb0bbc82b9154845b083411649a9a34e26a233fc67f1ab231f469952478542491a91bc1c5246d281630d861d1409492e207839e93f7492c4fd848f13b149362c1857d13b5492e245849513ad4926105870ca48f0bbc1734c4b85ba001c62582108e03099c10e42e5841a0b921fec0af07f900de01b87009d0306bc10f478180461e0270dc39109d610aa6a2cd451c5e34dc0918e1a9a8b49146a281291d01491608e811f1ab9490e138822098971efc6255241804e008c4ca88ed017a48fe1cc80068147028c169523d8baa10aa594d11315fe12a459446c98d920aa291dcd951f2207dc7b44f1784ea07ba75dc3d9068936f678b8dbd02463aea91cc2ef060948de8df89c322a9)))) (q (q (ReplayFast.packedGroup 6 0x1a9c6ef46a587b6197c1288c7a8cbf372412d8dcb04a2008c11045998712374a19bc3c307be37545d083370ada0c6c494452786d21bf2132c3c304ca43da28ac00302350cde11983df1baa2e841df83e283270f6c001826d1da600542b38cfd1bb9045612a80d30346078c34f863f0a2a04546ed83c1187a05b60368d14822b0f6c38f8387068614946ea8dd3063221246ee40a184da448a04fc0e100c9027638b801b013a377437f801b19fa37341298dc501a60c846ea806d1ba600946eb83b517420efc04f8dd9099a0d3c1f188030e0619c4715816f1ba223b46e1409f9b8a034c5eb8527209e371a04ec7170642374c04e83b51742375c1a88a56813b1c5c0708dea801b000c12882591da63732004c1f503f2371c1c28dcc8007000c6918009069a1662001c0090006375c1a98dd28013000c6eb80090782376c0c58dc11b8a00340918d22801b000c6eb8009077e37540068dd906de0e1a006c0031bae00241e08ddb031637040928dc48013000c6eb8233013e37140068d23013a37440c48dc10012000c6eb8233022a37240b680af024a37641b782950fda371c65d8dcc813b003469180bd015e1ab40c940098006375c11981151b9202f40368069014237546e18321030606140c38dc11ba2376c004842f06860dbc6ec400d9b8a00340348dc30306215a006c0031bae08cc04f81151b9205b40068ddd03f602748f5423381aa371204fc5170006375c04f8d231b8a0cdc1b8836f1bba374c6ec84cd0d4a44cc0018dd7022a3724026816d017637545d0831b07c61c1c38186f50ce2212412d82551b8e372c6e681af0466086a19bc0bd0691027e28b80031bae04546e4804d02da02f442a8727068a258418c8dd51ba601b453580310cbe43dc04f86f503f60cdc6e78ddd09ea1bea42ac1151b920276130809c8e4f145c32f81151b9205b41b68ddd1ba607ec018809f0d4b01b483f4003822a37240018d230d4a377442a8dcd18e21c9c001836b1a4521560018d2306d604546e486a51bba07e4393c0031a4602bc14a86a51bba4b4c94c92a512851a960018d2306ee16660578064813b02746e8400380063774006c0bd0b32197a001c003019a3712001c1151b9207ec393816d001a375403688550006377c04e8dd104c21a9428b8b78813b062404e48578246370242ac3670cbd1da60dd82208e4f1c9c6ed83c51baa0036006865e8e4f062c04ec09d1b810c9e0698dc4822b1be439391571b82012c05d88e303de33cc2f9852f1b9a373c6ef82591b8a034c08a816d017a2ec45d682b7056637442ed86990d721e0c1938dd48e4f455c6ef80031a451ab61b78ce900c104563b48115035702746914115835602bc29581151bba33cc6e681ff0dde371a0d5c0af017606ac0f746a784ca409a0c9cdd91b8a04946e08dcf1ac6376432f8d231b8a04946e081831b8601a40b180af00ba00fc6e3816d04c2068c3538ddd25a607d439386ad0326215452d88568e4f197c69180af00ba006c8e746a7825e2f7469140038006197e6ec812f1b89000e05e80031bba16666e7860906da0d0c925846c800737140978dcf1bb216640018dc9013a330a2ccc3c3078e375c6ea800d86ce0e1a001c1fb04c605b46e280cd001a000a04ec1231b89002e2b380c11446094413a826b1b9637246e6806b034e002c0f180cf18a21a9c04e859906be1c9c6eb856d0cbe3752813c5951ba133ce6e080df1f2601921c5c3bf06360e2a16fc36b1bd6409a08bcdc725a633ca006c3591ba5002e2b3851905be377a004c17d0096002487b867d227200340f340098012002c08b510f844a0a2a876c0f7245d41fe8998dd49aab09f41ef80e51f263552812cdd701c20d9c6e28d23025e37627c9cdc506de04946ec4f1ba25a3772769c0df018138ae0b982570ce1384619090249aeb373c6b1c2bd1b91330e15e8dc097af05c40b78dc1215a370a293c71f0a2e14ac876425384a2094c12a82591b9637242938dde91c706b46e381ab037306e40da8dcb038202cc06f8dcd048e089446183711bba10b496981ff11e1230e01383428f37035c1f447699b821be615e8dce8b2f0f541934595856e373a2c8c06b19850b2e06981750dc107960f28dcb19821a9c2cc85910b2d07961ec818d17622eb41388a230faa37140b88dc10ed20b2c5eb929c813b027428c81f919821a9c2cc81e50b2315b4147d04b1ba90796176851903f2159c12a87270b2a0f0c1e483c71bae376c6ea828f034e372c138927f1b8a348c37c81e4851f0c8428c81f904aa078c14790251a450a3e35385910aa241fc3cd864922721af414783050df31a9c2c88551025e2dda370c51903f21b84035800b1b961be4138822304391b8612a804d0d5a44540d081a70446443c6e540038a32000c461465f87a614640fc8a231b96069c66086f911c6089432f8dc71ba61db43708d229aab370434ec2b91b9d000e001800b0d3934561c38dd499eb30146ee8c7183ea054c6e34c0586e21fb25eec37100c91afe43f82e6815702ac18081730d7d2f5e042816a978746fc4e1916e931316042bf898895bb115422d8adc82ab05546024baf824e04b40978e1097432e8473683a71bad2e861d4839d1ba91bce06886f307c92a0600d8344943b0e741f2856d12531c14179838a87cb0e741f248c384c607ec8f548478bba) (ReplayFast.packedGroup 6 0x5b46ee80091bbe064c6e6800301c2375c19385670016145c2998dc904aa07e400686bd0d8644e42b781e30342068c6e3803f005200761908dd31baa0d441f2400d801a372c0048ddf032637340b68ddd0a6637240fc82550a2e000c0708dd7064e371434c802f051637446e082231aaa007408a8dc6803b00fc8d6400d8012377c0c98dcd02da37742998dc903f2095428b8003064e371466091390d7a00bc6e08171003a1642001c0091bbe064c6e683db02da37742b38dc500060304128827704e609e46e48dcb1ba207e40d3800d0a2e078c89c86bd0d3100366e280091bbe09e46e8817304e6372c03581931b9a05b46ee82771b9207e40268251064e00346eb86990d7219c41df8dd506422092004c16d1bba159c00580090a2e14646e48b911b9600346eb82330786014c6e3803f035a425401480b106320c840288dd31baa0d3450e405382da377400485191b92145c02980b1037207ba029c16d1bba002428b800d1bae0f0c11985191b922e446e5825f0ace37140018051069a0dbc6e98dd9099a0fa419b870b07a61b048988dcd03fe443a028c061138e2a02006c0e105bd00260b68ddd001a0f341e98dd71baa01446e6800906820e146e983b514d6296c969835114a90026006816d1bba0f346eb80511b9a014c6e283d91bb613245a384d906de00244e38dc880a725241e98dd5079a375c0b68ddd06820e1496983b514d6296c4894051801a0f4c6ea806d1b8a0f646ed8175079a375c2648233077a096402887c114d60f9a028c27d016602fc0b68ddd03f207fc6e48dc702fe0d0414a400d82da37742b3800b00a200346e681f903fe37246e3803f035a00a41929294801b01440b68ddd0ace00346e2800301be472476991311b9609ac6e4806b034e3744026800902e60dac6eb81e7046644e4132405182da37742b3800300a237240298dcd01be44c2029c0511b9237140298ddb0b2a37440b98301013a375c1e18dd70f861f0466a405382da37742b3800d1b8a409c1e486370d32166c32a86b880a305b46ee8567001a37140538ddb02ea03ec6e880511b9a0c9c029869881f70f240b68ddd0ace371400182cb1b9a09ac76940a782da37742b3800d1b8a03ec053817302de37440f28dc281f705b46ee8567001a37140288dcd064e014c34c8dd10dc20f0c6eb809d86d60272029c04d02da37742b3800b0d7a1ae489c878303c6313c6ea81a11b8e0c8401f802880a305b46ee8567001a000c06f91c91da6372c1358dd10016000c02880fb00a6071a07dc2ff19821a7c88481a705de03ea028c00b000601440e3c9951b8500be6e28699005d05b60b68ddf06e2218400d806282db0dc40b68371038e06d46eb82330786045c6e0804b180a37341298dc502e20dc426483e71a2a06d45358dd684270dc429589c70691071e04e8dda836b0ddc04f417f9b9a0c9c1ed83d31bbe37540f781ad036a371c6e581ff0d75045e005851481fb05d45c240a181c6028207dd1a104460a5a073c0fb01fa14d200ecf9301c202746eb83c11bb5002e0058dc10096197c012801d077a0f641e983cd1bb637546eb817f00da08cc33d856f01ce0d1c1a683e51ba5039e00e83d91bb6002c6e083bd02fe0f346eb823301ce197c1e98dd500da19f42178dd9009619ec2b7916d0ad20f6c6ef80b3002e145c1a080611a46373c08b8ddd0c1211b40a1c411073d045e1af83e90952166a00ec0250686002c6e08f930355002e012800b1bbe20940058ddf01f203dc5d88bad0a59002e00e80f901ee2ec45d6800b1b9a099c1348dcb1b92045c34f81430a2e330467a8d2303f641046ee4143803a02fc012834a822f03d46e1801d001637341358dd104ce372c17082691b92069c05f865f004a442410c856d0425002e6ba801d0162005c00581f703f23c6c691400b864e197c01280170046002c1e183c7051e375c6ea85170dfa3844293834d1ba6348c6ee876d022e19943608563051614742a7400b809a0c9c0a1801d01ea370c03480f901ee197c012916d0d82002c6e886991b89002e19380bf01621b846ee8bdd0016348a0a1c0f51b8605bc6e2400b80062ec45d6800b1bba41041a5401d803a00be34e8dd0803b03d46e180e7004600bc00e868b038e0f741eb81431bb5071e01780f901ee2ec45d6852d038d084e1cc8dd4838f169c01741439baa050c17081c6803b00bc2cc80f51b8605e437c8dc9009a01a407c80f70cbe2ec45d68213003a0efc6ea852d2265007601280f701f200bc07a8dc302f201a432f86f91b9201342cc8213003a000c1de80c10c7e376c35180231bae0c740708dcd1a4607dc2d085171982071a31fcbb1175a0f0429690251889166600e8003018608cc06083d11bad00be00e8003005e030c11980c1079a375a0e3c2211b9500be6ef81c701ea370c034865f02f21be46e4804d051e19ec017916d0c7e00943288ddb0d4a14646ee91330a4e37546eb847d0b311a9637c8dc90046088461c8dca8ca30094395428f878e41fa0e3c5f30a2e377c07a8dc302f21be46e4804d01f203dc32f8025002e008c5d88bad0bb613a41108dcb034e0b8414786a10432088c2b68dd50d4a16440eb8dc70ca2071c6ed8637141d1a96012801d00060ef41e183931bae423c37e428f80d2197c8849195078e0a3a29ac52f0a6a176a32fc65f0d4a)) (q (ReplayFast.packedGroup 6 0x5926e4c5d90779371e0c281648cb72f2432d84ba9b8b179c8c54dc39c4a347264cc195020232626e0d29909b9306e2bc8a7486070c0c105827d183536762c4896c94df1624048824c94cb3f947ed847d1d9d1a865378a648cdb186453a4229a0e613520d2c10d021e03cc213407b806a08a40d2807b0cda1a826cdc1eb2409349e876811a87a70f4c6934d7d81fe332a6bdc645062d35d608286869ac707c45c14d5f824604745b84d578bbe161c6184d5588ca41d2696cd571cf6049c7774d238812107a68ac587210d343630d926699eb02442c4824e99e7161c8454ce983fa35ea66cc9d307c2277249acf2d0c123cca2dcc58519b10aae84082ab0b6616e449a4cd58ab2118c8d48476999f188473e4cc388ee17242164cc18b96118c7cd447989da06b423c47578eae15c22a3ccc10a8e29c42a68942998329dc74689529977019c0368de681fb3fdc7f78f191ff6132407e4cb5937e0a14525440b8706102a358c285137901fe1df83a307c61ac403f4ca780d6019c0368df6982b40041cf46dd919e46e4470417982f2305417086dd21620502644c213007e0174058909518f706b4297929498e316240dc4c67887611344934c6191b615ec44c4c59807e0762628c741017e2f3a08bc117000d26ae0e489ab07ad313e02181d8988b125488141e383c6285c524887d16d530f65058a3f194e2d6a616cb43161a12a45ad4215834e096c10a4c19824e3c4a602d02f16952fb650788990db7125c55546d380d21b4a07ec3bf01aa03f436d47fb830a1fea201c0af017a100a5eccbd90bed2f76025804d1d2d02a61e180a897af38dc0014bd3939e07ba5e7c0e3080529be8cf844314dd192e3258b6a94cb467c532845916112ec62e685d70a6d2eb6048858921692e5e2c0857f13092e160e48c9f0a7e44925bec41102192dde21385d522951f8e08087e2967f11dc21a8a228fc7416c3f14ae3832e04048b191e908b24442569d07d22c52b262aa8cb4860b0bbc1824a8195da15ec5424a6b9e763e440f88f6894cf034c2cc4a6189d203ea52fc1251a590c16182919322e129660f78b9104d2091a52ac105020222ba514ca130af62772225c1390896458a02dc34d00b5288e6338bc4943b040443e49d993b2125c4354a0f892a127446749c79d523a1c27d8ea2925340245be48e39c6249dc74148a18bae09d2390c2a103921c8243ec19523dd21864f58857820e21da130ce511de60474750425d84c209747ab468d83821a320a7c14f247121561778b7688631034256843090932ca459f48138bd643a2116c57d0459202e2478bce9007152495947c3878647f23e0c45f24151e0e24d815c87170e741c5431d8b820c723a4c64509b51cee03791588df317d437c473987b6412c88b800680e32654077814900e2009491f816b04d647b2398c3690ac11c9e15392308e4315e439d470b8bce1d22383c5ef202d1bfe2be8bd2845f160411746fb88b6468a090c12124891be62f18a288deb166c52f46f3889e2982370c2a5223d1b0e32287208d37011483843c5878a0e74264838924061a6a360c045218628da35dc4610c82135a18ec5c90bae173c18e46b98216042427746ad8b0a0fcc1d946a786ee32aa202c45b080a4212042c08501c91a962ab8c188d473c3c3048ef68ceb343433a91828d3b07ac0df469988c20eda07cc11b01da03e41db467d8b12421a33dc4e92295197e0818b968cab177c64446518aa63232325cb610b1e2d9a31fceff1d56048c6cd43d187a2100a064c1f10191169e27882208b371174224845514b11666035864a8b2b125c89d4591a1ca25e213ac2d105a609d400445699dc23a4c0918d76894b1184252451d8392143628685130b7618f428e454f8b02072c39f86c70a3b43bc2804515892644da281c0510a6d12ee2208cce896b0bbc25a43e9a3f229741978a8487cf0dcc1fd411188be04421eec101020a21f21ebc4e30bda12ea1e9cda10746367a1dec32306850eb61e28a66866f059c0208164864f0ccc83440958082025218ec323068d0c460e4854917d90b7e253873085972ca45a8428f804e087a119c1c904660aba145c03f00c509de3f5842c84e71cfc3638c2d0a0109961328273102609dc2648c6084ef3c9c0fd8d6e84e7202c10081f51afa13246bc426584ca3b7c7a984c91e9d0996132827303e63b942648f7c84e7357c2648dba84cb31647bd425389d21554216423397d2140a10cc025003604320f3c105020222aa0f2c105020222820dbcae3036e115422d8ac8805f00bc6ff8df1044a37e20f1c10111bd071e3158310836f2b8c0db8b0883730fcc1dd41b795c6113c56941ab894e2c1a0d0cb2723722cf20c9c5cb0bb20b420bfc645062505ce6da8db90c6e36720b6c58907fd045e6f283ac822b0f6404e40fb8b0e10aa053c0d3222902760c684be80a7037404940518bae1724167402f805e3e041148f34805f08ac1138f2a803b035439c400da12e0d2a001c1171b82000c0d5400b80620d4c3794009836e07ba001c16d1bba00246ef81931b9a000c0708dd7003a371c0ff8dc5001a1c2c36086991ba2002c1ed8d5506910076005816d1bba00246ef81931b9a000c05883db212a37240fc800d0e161b040178dc11f260d22006c00b02da37740048ddf0326373400180e11bae0c9c00e88248017) (q (ReplayFast.packedGroup 6 0x2324245849111a52b1e59c8de8913f227c2488ac69be3122c24b88c0963310d426f81b695531864578843b1631233689e88cd093a2aa2454c16b114f03bc0b3483d8c5609222fdc48d0bf520e641e88f310710a7611f829c8a932b9c2a48922912b15ec59a48938916224a3f3c8a70fce225244bcdf11152126444b4df1893612745414cff8c2e2542622c49d11ad2d2622d8b4295cb2a442bd8b1695af33fc542849d11552a260228428889b2b9422690f294ff43e453f848f15ad229e3f388a69443116c5a448af944222bc24c889c9443126c24e8a8890f7288424d849910f521366228911092e21324f9c44913e5233689e88cc9647123c24a8b2295bf2b7c44c848f11892b7e24e8491153d293e087800292c713bc29b491b8c3a18644b1486197223bba3dbc4551501184e43082ae8a9b010c022816a8a872d7c2bd8ab88a8307144c744bba54a2b0a200c4bb0a7210042a1854d0a821edc3d5845f17e618ac20786ed09be0fe486d454d8976150c200891b0b0e189c29c854d0f562fcc52d85d92142293a2a6c4bb0a86246c2c3858509d217cc8a78df1212e1e0421a8adf080e184c2a68a7914d2298c53a920d14ad184e4aa892b0c2624da6f8c58709d214e48a78e791bfd184e25686128bf7126454f45438bf6150c6f88aeb16c6178c2a19089166537c625d891b0b0a37c456890070eea196a6f8cdf10382376622a920f1ffd246e76784ba8cb72a145408d0d15b117ee25d85391236248c22a8105129a1be486281c1254a4a0c32d85fa9237196c48d4a4f89d217cc2ef85370682384248dc4bb09d214e423a91d30aee17ea32dc923087624aa2fdc91712aa248c24c8e0e8803100432d8543168e17ec2208b128bf7196c200854316c6178c5a384bb0a7217ec3b9891b0382293a48dcb5f0c324a942398ab90aee49e232dc78b1da6196a3c5c45b0892249a32dc401097614e432d878b0bea31fc2168473086a1754315839f04ea3a9c16d919b1c41196e200891b1bb2196a3c5c4010a8212ec3c58435123614e463f891f0dd931fe63f842c9da707042008a4f03823b4a3c5c4010f1607045278ed2959b3bcc0f7494ba3a609d42dc478b897614e4200878b0bea10b423985d50bae17243158587073e09d416d8acd12960b5c076811b1db7478418a4acd885a13ac2e785d50bbe3bcc15f42758b92175c2e785d50bbe09d4076811b01760624566465b927e196c4914ed392aa46c447f478b880237643c5465b8cb624aa3c5c401129a186476985410bea12ec29c878b1db611d2779c0bf0695252e17683090ff23a9a3c5c57712961e2a753c955228e3a9a4a8c61912a1247e012801b212e161c48f4eef83de09a4124494b8a86383c5b1478b9c1e1e2c2f2894a9dcb18ac1894ed39da6150c5758493168d1d76134875c9db713ac8ec4dd98a862bac6ec8b469da724fc2498922949f150c50891b116c515062a0890b0a8629ca2a0c54d0a822522200c4bb0a7217cc2748401149e10b4769837b086a293c25d853909d210b40e08c0b0aee458459c8edb154646c44fd4e118be645e488b8d272569319e6338e109db7483c3c54ed3807e017464487650a6d293e25d84e90a724a4c2fa846f097613a42f98539149e453c84b91671cf342842144a4f897613a429c8df1038211d48e98a4f233e15dc3c94df1a29e12ea56fc5df0ace14e423a86271be1293e527854d14a339e44914401897613a429c92930a7212ec1e684e90be6177c56f91611d9e189c20080b1015e03845288367085a349c2fa90a1085206dc6a24ecf89d214e423a4adf8a7247541fd491f8ace14e43f5847492372b7c48d8441123d2b7e226843b1606150c4934acd89da07bc028491f95be150c48f491b959a150c48d4eab830a1b7a751c28b08e53a5e254925c89e713cc90e4acb889211545654e8d85de42da44ac49911293a0e013801b03ad39ee5c890950491064e00b80968013064c0044e79892612644884e37815e4732718c33f1c57178480092209c23246c220891e9c07023c85a4e019d4a048c6c94dff8be6459c6fcc40f084d37de1248c4f04951cd62f1848b094e1cd26f8c69b073d379e224845b1615378e1e683bc9bbf403c26f44bb897615246eec92b200e1124907893712aa1dc438d84309bb717643f7922a987b116c2248b0688971034248844a8a0717cc135826d0a052fde8aa89c3938620fa395c40f0e5524ce07f9033136a340225dcb0d0bce12ec2fa8547126619148038ddb0ee62b9c391845f0e92137c25083f315662cbc4058b5492672d6c803877120122cbc2568c3c8d0f422449944bb9686250c5fb8b0d0bce110425d8a0b0ee60a8434386c701fe45bc4d68a0b0c3a26d45598d011bc5376e8448b2e9bb3124c8784dd785de3a9a5fbcb4311ae282c1508b0d0bce2fda169c0ed05a529462f985370682168a445c2fb0181222652888891115375653a84e5001e242a32fc4550cbd374e04881669aeb11546ba44878c8a0c5210fc24b0362313a0ddc1bb043d056e0ad84869ba311245314d538aee421a528c491093a2942444c48f111134f669e8d531db6049c73c4d539a7a354a3b1c763062532e66e88cb907460e747004cb99f560ea470143d387a632e41ce83a91a5137467028fb5074e3eb26e7c48b20a537360ce90b8813302641244dcba15a) (ReplayFast.packedGroup 6 0x2a8e2fa907122861004551898d158d2a8e0dd85f50ebe191423684de94a329f45404951a3be130248acadf0f2111c656391850bc642f423848639672450c839469d8a460142238c91510c50ac656b8de88377339c27480fb1536339c23882b10bea13a420085df0d3a42ac31381bb043a1efe23784290216430a34ed14315450ac62f984e90bbe35ec5d5848705620bec15b87bf1866495434e8627037e273c927833688e317d4855862b062e2a6c2fa8ce721562c943159143080211c44a88315056e320c92a8efe92a329444a84b258c4e35ec24382b105f6273c808899523c52a6e67384e901f62a6a551c7db1bfd2a6e59c914308022b7c6f4469d8c8a177c3178e1b18950876152869c837717cc10e81bb017e3722342cb2515461a1454d486390c6497c8294915a0a615f42c19233122941f670d800699cf17d418e8ce6a0e71be43c850718b0e42aa834c1c5242d40ee2c189be92ff125481a497d92fe1254245897c977328648169034933b03ec0849272930b246c8a189a7177226124bfc99d1a1a25fa6e8c57b16d12afe08385ad207617da449c5b11bd1218e4498862953b2fb46f44951a06a25446f446db953a1b6c287497b8a1e307c30c8abe88bb11746e8441b830e03020f4c41b12f6307c57a4099972207a404c50638162088282dc74906e643f26ebcdd71455339e2af842c972f114467348f1972e23c24ecc5e30c2e45c48c5877311e243ec2bf88e69227110c8a248f191e2160c489487190e22762829d24d12c92d5e2248b1c93db05940b5804313d91ac6358895296632c3c5988b5710162ad27eed08f07753a467ee894c837f06fc2ed40b780e601bc05680b7259931de63b8c2e837f06fc80049a99d2226a281fc05502a6092a10ad10b042940c63c5892d08862502358c6b114910a76021829c9be337c48fa4edf9dbe250a817c38315554096195801293e7116c4f94ef981fe217a76fc57f122d3a4622d8449132538d676f8e91024635c26f8c48b092a243a63bd02500b92c866f88b20981f418c607409d813a3be2635d1b71b81294e5298dc105f92d166358c7686532d145744093968615fc5554053a16a01040298093076602cc1944ab797ae38d24c4c989156d375e57a90071bae27aa7becf7d09361234462502d93ba12644f55027a3a247da053c3c9014d08a60ce8228956f2adc2c189b09e0b48449094aa19cce3ac408e8f04909321244de435b86b62a8469c502587f2137a807c48d093622c2577d0cb07710c8e191903f23c927b60b58097015e26524c8caef132227b2803caf51fe740b45764ea99d522d627e7ce0d1fa60ea47e74fe38c2e472a754c57f1581231e9638248915b231c56d849111593a860928ea09c3b19041c74dab8c96308a594cd991dfa048c75448498b022d62165cb29059621242518b1e99d3112422d8a8c952b128c54a4bcf8ed2091a471cf9f1ef607c47a7477f8c4e1dfc00341478ac2051a0efcd05179d06060b78171030242b40ef41478a8e051a1b0c47d1b550d6e4718129024638721aacfe319d20d841aa835b1b413f8e6748fe306ae0d3c6d84fe39b4e0d747f04fdd8af2250a784c93f07c2245a759cf091b4e048c7594d4789d209d2674cce91a8e0d441a98db69a8f36b41ac8ff2954349dc6a34a9395262b142568aa09b6713a44e7862708e91a866d986a09ebb109c96a90009e4b401c53a4db3a33e403a674cfe31fba0d7c6d14c8399d2320c6b681f71e6533a67ae8ce91e49149e9508db30a4d14a629483bc9b6714a419147578eae32da6c0cdb31b5215b46c04ffb879e136a3afc0e30ebd3e267fd8f890ada3faa7c9cf93204a0d7c1a88d8ea04b36641a98fb296bb2c3c59884ad16b9405e58d8b3b095a2daa807c459088e2c227d6c585210d06867d681a0a00f40c453c4991841a2642463c49b091a231a7edc3e1158106865838b4f095a06827d6d1b923e206827cdc6ab04113e4e7e08d9306b23eb27c0c6a9041118ce31981329efb2b6424888aa8bf717ec31c4eefa5aa42fa591ca8b0922223a42fc85f19ad2a6e5918a9b09162a9a42fd2d50b0a492c85a8043182a4b0c04980b301ba0e6482a485d90ba1274247885e90bb2174248897c90d721ac24e848f10dd21ae4eb849110d524c62f38b010922123c447485390a61244498414fa48e053c8b1478787e632aa2dac78724e510862da84208cdb0cb4336478783a230522b8c4e51dde32da009c8f30ae21e1c12f801296432c8424888ca9e6b2b942228a569e5715ec9444f278c3213948b584b69e371614658ccb125493c660ca8ed29e270a144cb4f0f986a3bfe617816a8213042c08487ea9de7335c8a5810b02124b543f5496f8afa25ba777c1c10ae5224e2bd885c9123224c4484ed3910a06744674881910206548578a389b9f37e41a3450384d2140a218c5eb086111062208dce833f03540cf4ea78c8a137a6cdc4f11b3539e60c290a2997701a465d4ca38c4e0e36127838d0499032612a80c8864f15fc19342df89160b7a054c259015100760ba801c8157034c05549e386be328a0cfc175033d06ce30e81b28ae729bc2b9926e910322040ce88ca88ab115422489e29c43172c6e44e038036380a708c387000d2a6654c910c9bff1ea46f44a27910e127451348d3811a011a32fc5b10c322bc432f88dc9193)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10040f44273925e462a0f4c27303d20e847af8954874315fc561427383d202545ad41e9812a09cc36d81e912fe166c48b41e984e607a45038803127d09ce04a8ab304e6125413c91710ee61c8c36380951416458c81a80ff08b62cbc39a83a102ca04d4242427383d202545a141e984f245c43b991690d8e1cfc0f480950bea150c680865f141623fc0e4866d0e7e32dc2838273065e03fc3d589d08cbf19148b180ff02d6059402a813505ce0bb42438243210e174437481468a8745c43b9873f012a34042a1865f122e072465b8273020a2a0a32fc543012a34048b887750ee6185c32f8f5f1a1a24722a1c0951a02150a32fc4990cbd1b6e2bf859b1dbd1a1604a8d008cdb200c0e48cb713b509e604a8d0104f219b47af89168cdb3d7c81a849d10b109e65598c4504f1197e2bf850e8b37200c4ee42798bc6185c680918a83d302542cd81e9131210049548f5f11f107a62cd840104f244d433680950cbe100489a868503d223ba342c401226a200c4b2465f880244d44c0865f0cdb239c401895c8cbf100489a88f5226a45c43b9873f10060724139850701fe0cbc3d5895a84f310048b887730c2e166c04a91350cbe23c413c465f93023d7a2cdc09516b602544d68095080245c43b986c7128648cc505454394fe40d213cc8e711d2126428741e9892a276207dc2790629025605b8a61016e094c05b809503d213a42fa82db01f610d48cf84270ba21764215862b0b3503ee05b81e90bea025416d914309d210042fe87730eea1b1c59c80fb0856189c315859b0bb2150a2cdc5f309d2273c957841103da294c1688c6b0235150e14f90908a473c2448541e9816e094c200859b0bf6450c29185fd0ee61c4444981e884eb071479640fb9bd227ec4be92331be1032e8db84da816f0254065827501f602dc4ce40fb88021be42fc87790b7e1dd48a185430cda343459990e71669032e90880950bbe17d4065858701f6175c2e484ed01320b6c32f805101460464342409981322182065c0950802375c37c8d7522862ee203fc0cb00fd19b65618abb21ce2ae22a1cb3d158640ec686444593ba123c50043b79ff6137a158c2db1f8909d615884010a86111437c85f90ee609d459c918b141e19b213ac435012a17d42bb842b0baa0edc16d8274888b150c15884010df2111459c8adf231511162bb8445247a2fca222cf350af62b942228a748a870ac420085fd0ee6150c38586db012a17d42bb914308560b6c6a392728e17150c04a84010bfa1dec31886f90e161e4430c8a9c8f23233454b470b8af637445228ae518c23a5c5a546db97da25ea2a1c4010562150c5f985d50df22ce407d91431229150e36d8ac30a862b7c70745438db6150c55d84e70b1e2b943858a568db710042fe87730db62da489788e08db71be42fa84010bfa1de42df86db1c1e127446d90e711b11b6e2bb90aa8cdb1b6c448465f85b60c32158c4010df217e43b987790b7e0ac43368a810cbe225c3f390e7115d19b615886f9080217e43b9843b0f6e197c24c849b111d0ac6200866d05611a1692191a5049119b63108a508cbf143c81a8aa88a4737a42d485f70ee61e444bd866d15e106ee05f908c812b06ec129809488e307ac16b4095812a148c2388587133a007c037925888e306ec29180950802197c17682f905f61ea4426868508e121362fa884c8f5319145d5845f1bbd197e0dd8523012a10042fa87a9172634148f08109085a217442681bb0a461ea4682809523c22e4c084842d10ba1be420084710bee1dcc3ba865e90bb130482d47a9890e10042fa87a9109b26a46f389f320d21e2a3d4c523012a121c20084710f52307c084c5d502120e7a32fc6c71be2261491989fa8a47148c34e90030a46197c34ec5870bbe30c42e780fa8cbf10044c68b390cbe37a2291c4010bea3c142fd886288e3450c56340958376094c04a82f90bbe11c4184869d0b0e03ec23985230baa173c2eb85c90ed2231a34ecaa308021a72238c0951546100434e858715360922186c5d50b9e228204ac47103762544186843504a62a8c200869d0b0e03ec14985d509da0edc04a92588d3b21343b98b1488e306ec18682531546100442e87730bf245c42f28a20861b10040dd8253154617f43b9885d17da0c3423885870d3a11ca186c4010bfa1dcc42e830d10e203ec2e7865490e310045518bed08e121764a88aa30802177c4268587049e092407d85d50b9e17243b480b1012a49ca426cb3915ae4404438884d20d2217260fcc2508551a762c3869d01f52546551900312a1197e8788a808563197c2d482b095af450c2874aa38376191456b843515460be417d8c4b0f562fcc2088c1e954719140dd8c4b17e6175407d8aa29897484456bc6450376254422f87ab17e6104456b82f905f6307e08680151bbd2b5e0dd895117e6175407d86451547121c68291e109824992463c0a3002e231a4a8c9510b0e06ec564840116722a8c2f2854305612a8e56b8b3914a21e4254dc0fb09da490a4a8c1bb04a61be48a184010cbf2b5c1588c1f0cbd06ee22e85f520e217d454d89511546312c0dd4ce7821605aa625cb931896036c04b80190f7d312e8f08b9302ce26540118017004a11bc9144193832630ca4a8c1bb0bbe1fb44a885871862386c592c007061201e24a8c1bb1a0a1d7c87e80a512a1) (ReplayFast.packedGroup 6 0x28c607a8a3114a60dd45288fd294a71d0c13e81a301ea294c070805d21b600fc52f89fb144e100427d894508e6309416d4a53946229847e881250d663ab2518c05507be03d43a18a511f9e09f4518891700aa276418a4a518802254a130c1f104c11d0e52887432336037c0a9806514a60dac530cfd10256398a529ca5f034627cc15e88a3144e03d402a8a5306e227ea529c53914a5297e7e6812b1cc1294e2008a53073641345c04a5383ea13ec4a292a512311d0e52887431f2e04ac3598e4c94a30dbc3f68c2f00ca018c72680af002e047408d8e9a9463068c07a82da93b318ac1dd47439f2e049474d426183f23d1a0d1c9d9225609841b7806500c602bc3a140f5834603d44ecc9d91f5204ac3598e5081eb44ac0d18a3100aa037c18780af04c2046c00b80f500c6058c23289e09463068c032805d007a3944095836f1f5127667508fa892bb17c41ca41a392ba27640d14a219faa04ac0928e670d663ac24ecc03f00ba02bc056828b22ca155c64485ef12c611dc321833f13c2223c518496386de0a2a0d1ca210346159c29c895d0bde015423b86410c8627840b5803d12c607ac861896a92c7068c29c895d0bde11dc02a86410c8627840b590db016602c40b380ef007a159c2d189628347257428b80550346155c3048c2f00ca27cc06f82bd1146291c09589d91c1603247a14a47800639340648e3a91473dcc0958e428347257428b80551c1a3d1c0d18f9901923ddc4518a2186de33aa451cfd5024a0af475841a380aa38344ae919b01be2a84733806500ba04ac0ab9165002e3f541ba91b708c63f4c7eb90ad0992058c08288a28193068c06481f11a15146628c81f9129125765108f0f12ba288402a846312d528c691582d6945b390c08e8e9492bb288402a8a2d21b62572516ca2100aa02cc070877f145925ae0b5816701de4a32472c9a5033a20264728809038a25aa4aec95d13e528b62f885dd00aa05ac0b380ef251a22848f24a21944228b4232897a945b28843208a2d0be211da516c97f1441289e7a1812b1c75288616c89e0941f38ec08e8e8893f73f540958e6693e727cc08e81251cc927ce70b812b1d5d278676981971e3228ea4edc62b052e30a48e4824c93b318247cb812b1dd527462a98f28939f1ae41cf48139b22365c23e8d4a8f33100475f474d8e9a0d52219c4370952124c204881308661e543cc87110c62476c5de41d7808609140eb49cd8a4a2de24d4c10f1c4d04866a28baf135204840958d3a93532ebc52f8d2e9337263c1428a2a931b110c495498984820a5a498c3bd1bc624c24c2c92b13033c4c51744af817e12ba4bfc1b5252125f67168d5b023e39fa4bdc349068e02cc6f5496f8be238724aed0ad02c50b4e10c810d24560b4a4adcd6909f6363a469c10b11a502de66b80b690cf0a848b1863d07ad1a562e58866834f100434a404d809a069a4abc553072d25464a18285135924c61ec84dc925f42b40b3459989da244c5f9425b8b3a0dfa0d3c1a704b61662494c10908e9247645b90869237118c83a49158972192c1658dbc89db161c27681cf0855244e2ea900d200123ee47d906d178923e62f88641072d23c689992a107651d062f887408d5b458489986ac91df179c2f28b0291d30c7423a48e792de291246ed24123c507762f981dc90b725044ab885b122624b23a0c6411a25099e5378cf504ce1d0465548cd8392433a463c97320da244a45bc4b9067522be321887b012230ca32ec4a90bd6266c32e40a38146427484a919905a122862ec8426913b2bbc1fd48978b0223d2004c5f10bba0024166489380062f5c1158e489123185c868488f8296372a444c2192495220e315831690f70bec1894871969a125456048678baa1764956485d8b022172431c61720ad21760e5903c87730e1c1dc443987c210e2429cb4d1fb629da0eec1dd21c5214607083ba88ff11fc1da484d8116339a047c08f18e10b3e9219149059d200e2138b7d08511f9e36391690df11ede1fa90828f630db429b47a9821647ca3d2d09321691e461b98caa8ef703b48f1473d89922692385c02720451be68b18a7b05cd1ba61228b648db7061c6e04193983a064c4ca468586e6109a33cc1cb12351966429849710a113f627e848b0922233a27ecb27092e2312259c331172d09e64bc89290e79029e04a80a71566029c04a8c45096610043428dc504f112ce0538095165909e62008685206a029c04a8b10814f09e40538401113a27841508cad0202332a13cc40104f10c1656f903484e70404830425f820e0abc27e8e1483872c045b940138546004a053c57f080207a405386db04e64aa42d5849d038621ac33c825f21ba2dca12fc40111ba1ec42f1905d05de0c1445b8cbf0d2a19640ba84b304be299a36dc1e9014e100436d849d144e220c43385e30cf22dca36dcb390afe100481a8a312315029e2bf84010db63d7c13992a9093a126444b88af10da1e943d385e320ba0bbc182820f197e1a5432c8175014d1b6e2bf887b206a27344438a2d148e4afc5f492628cf30cbc50782a1111224c46be87aa84e715fc7af8401206a2ce413944f1820a370a10ec4f1043919b66608cd48907189425c84df07e6120c00383f121b1197e30d867882b712440ad432789320c9a2cdcc33048630c20dec20d0379150e2288abe83d3)) (q (ReplayFast.packedGroup 6 0x3b8405785c6806f099c7b380a51ed63b8426483c104b2030c0ab8036844f3b841138df304ce3d9c0528f6b0782096406184c9006f3d8c1d491ff006d03de2b480f70235089e1338f67014a3dac1e080330186036406d8d771eb23b840248227058a3d841808257033e08ac34b422781b215a2019cee1044e35dc019812f1ed1089e05780d91be63b84113814d02ae05442808e40844f03646f982671ece3d8c1d480331ed23b842668259018600dc337856f07d5039677083c71aed00ce019825904ce3d9c0598c95192e3d8c1798f6d01ca37cc06c80db1aee206c7ac876d0cca002c2b18f652266145c200855081cb02cc7b1825904ce3d9c06183a901ca3d6406f8d77044e1b3c7b7902b1ec6099c7b383a9006609640618c95192e14b42cb8f65077e0f8c2618e36844f3b843828669044e08b2072c26700ee096413e847106de0392179c36d0a521c7a019c03304ce3d9c7b584c91dc101fe133868d1ecd00ce7b5807f0066412c7b24227809e02bc26c403384ce3d9c1e080af044e1c14179866907123d6406d80df1be63b841d18033070113660a585688713099c7b382571ec213646f98f63071200dc23e814d1cf23b1226cc0d91aee3b8409485690e3a3902113c25904ce3d9c06183e3074637cc06d879b1eb101fe1338f671ed60f0403f8df301b2036c7ac84d91aee01241338f670782030c38186d3044e15a226cc25904ce1e6c7b3407f80fe3b82115c6d3044f42b4762407f80ce099c7b38f6b0782096405886b5003a01240008d7701be3d6426c8f6500fe088c11582271e3a1e3c7ab44d9809235dc133838722660dbc1b884d91eda127c20088368d6b09641338f6701861c0c1f1868d87523d8a12cc2671ece09647b4834f1ec509661338f6704b23db41a88f6284b30d344e68f6f04ce3d9c1e1834d018602cc05783871ec63d941a1835300da0e740128d7701be036408d8ee11eb237cc749868d04b2012c0b891b48d1b315c8278f1c8b8f05340a8850182263b12133c0e11aee3b840578266878f15a40948cb31c81099e2b4812904cd0e062b4826782963902116c0331c81085e6018c010c5d082e1168be70d6905a60b4820b213d074628081c104cd034e2f784768137173c2c384750136171c11c81d08137173c93680750b0e034c04d824c81a7034c0e8d04b0ecd034e03a85870446034c904416f83020812069cc410f760e04003929b04f60b7410282f5228205bc069837f21ae15b41e3804d042d01d6346926f00ea26d46e980ef06420742374cfcb13291a3603a899d136a02442c387a48b8f17442e385cf0ba61ba203ac07524dd0c0e4da80ff22c61b1436386d10dce0c0c38642e785de024434686e70d8e45a48b1907b05cd1a3641f827d1ba633d409a868c8843184421046e98bbe10ac31385da8a9b341c2a686e911ba0762282c105199e1412374c6e903a9242e61f8064875b111c83c431b86360e9c1d691fb00f9224e4498ab68fd71fac8e948bf83aa1424645488d8a9a074a2dfd09302d5142688c8945038a26ba270c5ef22e911c62848a77080229e42848a7708e2142453b91710ee61b1c27081c122aa274a270c50914ee45c43bc85bf0bc622fc27084e9111922fe2848a77115f452c04a48a38a2622fc8c5488d94e63c9428f484da0ce458a3a1c1c11e35197e20684ad0cbd19762f789568a13274c2848a6d0cba297408287428fff06746494743a4fa298a32eca790cba25dc150850914da17c43ff8a1f05b2304c29c874314e21bfc53a474394c612a43288a73121645bc362900921ea29d232ec50914da1d0c32e8a79109a190c446484d94f2161c5368a69109a129c031891c8cbb1d0c2848a6d14f21974446ca1f0fff067434f8a628cbb29e4538864305b2306c531865d092a22bc52b47438a1229b4446819702024984534469f98ea12d2284ca630d3e297494b85088d3f041421e8a2314d1142650f8a7912161184531864105de48dc4bb8a7514d21034256901f14ae4054213447194f2178c5388c1b1ba9097e38886c71d82126c12f42798b1e15e413c43e5838207a21a2c101032e498209bc1c5045a04dc919428992a228fa130c5d90b9611c20f0c9a3050a24da0e8c1d1039e00a20d1c5f105b503d61ce83e506361ffa008c05503461d0c07a8261051200441bc8c5300c602bc00b81e1023a0d1408d8de0868b068c3a180f504c20a2402a801118a602bc059837900c6005c00d83790426046c1a28a2d141e145c06441e181ea01540d1874304c20a24008837900c6006c00b8c53016602bc13e8213068a145c523811b145900464f98a27057a228c12a81f103c21a7c89c86690d7a0044705812b00050a2613080f5036a068c02a803f209e01744f980af01660b043bf82890b861754693428984c203d48278055036a00fc02e80b30efe068c4f982c1056a02bc08d80230ede176c2848d0684c303d41b88c2e8023034c1158011032a0a2207ac0f504c230bc1b78a2084c303d45188743034627ec55082bd1eee258c13040f594621d0c0d181ff03f203d44948c8912c6228a494cf1f057a283a07ac1a301ea0b6c3a18a3103fe07e486d80e114a200f461784010ace09f407a805514a60c54243862b169a25ac26489291c6e14ec7ba8c7b1e89294e086810f11be03cc5f98197169929467a08c891ee1) (ReplayFast.packedGroup 6 0x367419b43d78c7a1b341478859061e24fc24b80a712a610e476f83d688730c3c49f86310cda11c449b8f0919ca25521d5c1d101fe0a3c42c830f127e125c366860d02be18f43be8631008a0e0448b84390756134c49b84a712a910e631e828f10b20c3c49f849707af33fc2894381851e2164187893f092e074407f89550c2e0e04748831b12aa162404d92c312da3d743de895286370a3c18d43a39a2a161c51b842a851f23fc187828f1be2074407f861d05424a14832428f91fe074407f830f127e458c36290091bba254c14786431212255425a892a851f074407f88ff061e24fc147892324fa24aa147cddd12a6074407f88ff22c618f4150861d12560a3c33687150962250c20383d712910a3e0e8892b061e11c4617828f034222da147c67d1f5a074408583a31bba254c2ee80ff11fe458c36585bb0c3a0c3c49f87c51286075444b8c810a7a252435c828f084a41d449b8dcd12110a3e0e880ff11fe458c36585bb112e320429e894911ea0a843e29221051e25341068b6f0dfe0d646b243a3861e263449f431b863624220e8c93712561034187893f09460e8c0e88916877f067434f43a391fe0e8c1df8953080210e42fe87730d8e45a48aa81c119ae250c640810d066d10e6187878a877f0e8c47f82a1061e24fc49583bf03820aa436290090872242425a895488730b6426481d50ca208b41cf43bf874623fc150830f19ae250c21c8c8d0a7213241df88f489930b646ce84b90342338221cc3a319ae250c4848439136a0c6e18d885888730c3c49f88ff112e32040d9848b126d107e8138a7c87d725cc49543338b860cca196c32d08710c362e4830c87c7247c38541a78bca069a0bbc4e913a103ae0bb80ea83c7078c46f43c7a3aa252a065c0ed01950f0601e8c7686bf495c7ee43338ba23882186c5c106190ca656e8328864313b42da430f837a21641878909063704041af41bd861e24244aa892b0bd606f43879009126e12b483582ef11fd06f61908953037a0c6c491896f086a04145e2893686430c6c4918955020a25a449b431b8642254c18d8936864306f43a0431b92562554256830f12122554224885511fd074680f894c837b0c3c48481d112460c6c47a810512aa253447f82a122c60bbc0de86c486370744491830f12122534082831b12863a44190891711fe0b9c4aa4321820a126419982aa8637186403a92830bf60e020e8c3c10be20c6c19083c1129a17c474f853908c219044a181d1122e0f14214892b080e139430c80ff078e13fc23884b11292219c47f43c78e8e18f41ab43c588c2109a0e8c94d128613947488641061e074480a87470d3223fc31e90a487830c3c16d4321861e23d416d8321128617c474f853911fe0a841dfc6ff12990c862f8831b9d3e154c2ac84610c821c7c26d430f86360efc4a983c1086a0c3c491920f080217dc3b9916911fe2b4c5ec80ff038207a466b810d06410f061df8953061e248c200892b0892483c21480ff15a623fa1dfd07508c20e8e187892286370c6c19b430f861e123449b4389865a11c2187c30f11fd0e0683282a111fd0d7e47f8859032a47bc4aa4357a2c623fa19bc95310b20404200895520c223fa0acc101092e0562190cc8112850c6e42c9297124623fc24d830f976a24aa179c55314b50b862bc857085a710048b842c5a04e150c5704281996a255213acc3510a20192133ce570c1239ba12ecd850c12362a12cc1c9050a153c7c0425795c2409c278423996d60bbc52442359c4a107a069c55301a506963d5845f008a0692116c5cb0bb21044051422b8932089e5de8c87065a298a0eec0450e6d069e2f485ed163d067e4b389c105de25c20bcd0eb128e07144d84175a3a64b54084416d9f0a293a03dc167066e037403d4169a4aa25aa0abcc3512d505462008b72828322241a1410d812205a453740f78aca039617781a6819b25e43a3863d055216cc28640c383aa030c4d682db0199030e07280c3190240cc2d540e58802030a066c297051209d44a140c3852e1ac40ea850905b63cb2052ce871ad2048c76a4081810202946df81fd1ea9029610181ff1ae502067d28d8d04023cda017c56700de01cc5c9802f0fad01fe3158763110501f6058826d220d01ee1d8816d1271015e1ab8470806f0f8423840358a922bca000c0011dc100ce02c8470805b0d7c238401d8d0204ca000c01d1aee00b4720812b1ed20dbc0008064805b00746bb800121b500760278129025e15a47208f6901da03947b5801d023642b40ee80bd1d8a44cc1a48f631eca0d9c23e83c51ecd0076027812f1ed203947b581291c8215a406685d90b9a175c00e8df3005a0b141528f611ec603b464a8c97023642b405a8ec502a20c6c7b2832122660e1c34d87b11e3a4a8c03d8f56803b013c07281291c8215a4066804901ee060c76281891ec202ec020806f1ed605d407682a5245604340a6801d1eae0974170803313e211f41908f6480670b84034805705c201a40a081790d164a2a00ecf610436088c11a82391eb20c3c62e8301015624142518902800302b401985cd1dc200046f980d91aee089c0a681291c8201041694001814a3dac77082671ece13241e082590186019c03f83e30e0a1c0c38486690a3600dc0cf807d000200d4016801d1e3a35dc0a98f590502020201bc0371c82))) (q (q (ReplayFast.packedGroup 6 0x6f658d8af308da2ef41f9849915810666322926482c319140b386db186505763228cf50b1201d40488787136a1fb40a3867d0f49056e29f90d4821b03fc086414981fe334a036c4ed024a04bc6a440698746425a033c06700d201b442282d30ee61c8c0ae882e81d307140cb40ab880205442fe406b850a0742033c06b01561ee40a48801106201a40368067104610340ca815a80d703a4035883482bb122440f406b80d605743ad406b90821904034806d00d605840cc8575107220ec069882f08c21e1440a419980d201b4414848910390586394815d8c8e05240ae40e982c20524034806d00ce03a441888010332056c206882281d301a403680e90f121a3c82f8485105d058605587b482bb01a403587f311d61ff2074c1490ff902ae4208149015603a20acc10515c103a6034806b01d221143fe87f305d217ac40f40e9906a2114254881e815701a4036806b02b2057484580ab047a06f476381611c963b9c074812b1f0d03a60ae864101d102ae2ee864102ba404c055904d194d02ae0ae8641015603a623080e88157190426d806700da06f465d815d211608ec6f782371bfa088c32082211c1232ec0c3806700da130c0a6822b1bea37b41db84df015609bc0fe80e11a5108ae261814d00da019c0f880ab1bd908862ee87d504e217c45e741bd8bba19040ae901320990576036806700d633bc0ae8bbf04562f1a0aeccef248202445ef92430442001c05f8be282b30564034806d0f9a1f243c686d90c461f3c24487d882b31fcc034806b203607140de414982b21914420907508ca11840ae814902ae08bc3e581050c161f22117c06d00d603a4677827b05ea08ae85386e881d31774845901301d2205424c880c82930564420822f0292057483a8465086a0eb46ce822b09250eb603480670f3a0eb43e64149829233ba115c06900ce0414419822b0f5a1c6431a8782892701a403387a3100a0eb66078782845f0564420907508c21e9c080860b0fc1057683a8461102a41d421a846502ba088c230806700d60414305822f10661e7c0ab8493075a1264074908a892741d4232846102ae0eb44138645027a201a1d6c06b19de454413d415d8936057434890590e26041c70f415d893601a4033815c82b320d442084930c3a122c074806d00d205647fe84851045056603487250e5219dc31a864702b21e34328883b0cca1f9420684a3075a1f72332d07508c61f82328c6510aae3232328d07508d2190c3cf908707af3c3c1eb461d80da01a43c286af0e49124e24988188c1721fc3c644938c8601a4035849310221fa43c6901b0daa1b5c0e090590c16458c07f861d19ae20a447988268c3b1ebc07490870ba20e7a249c493176a1fa2306c401255117de17c888a8bdb2d144be421f843e09222f3c5891c050ce619c824e8bcb49a444145cda1fe07622e3cef51dfa13ec76a45c39f2611c22dbc1ef0ff116d628990650c7a0a841578901038a259a2cbca7d2385164684c83168ae72fbc5f8862e8ae306b4627435586aa11c22b4c37119d515963a684708ac7043c2a8c05512d5152651b87811a0e026c8094543816246ea29ec1c5039226b2296c05522fa493c0b3451b88a611c227ec1c90a7e164222ece231c7e04947094449985e10a221dcf0f063d10860d08e5a87d7341c51b4311884e409a151c1a31d3d054661e8b57086a48440a88357038210048b887730d8e117469587aa82a305442248b0c82a305442248b1682a315e430c815103871004907918a82a30fac1518151091e070c21a862108922a3c272842901fe0c4448643eb83860fac27e42a3838613f415183eb8f821172151c151091e070c21a840105460d5c21481c101fe0abc31e877d22e232b42fc42a382a2123c559415189fa070c21081510f8210ec2008b010bf21dcc3aa873f0c42146c2b883eb12e9054621d84011602070c28d81510bf21dcc39f8cb7007210d43b88f2709ca1d542248a8b102e4aa493a82a3074a409228dc44915f510ee0e184010876112457c443b960217e43b986c7086a0d5c0e0920083874854247848d150a070c27e85f515961ab437a41c3959e100421d8417091a070a21dc5fb09ca1084310840108762b442f385f920321dcc0e087550ae510ee20092a9131d1086224842080bf412c02f44218842124457e44218842449c4274421886a10ec28d852d116222d42478421164514b628d849d09222a2c2108af88a37403c44f443b886a10ec28d849115b2124456f8421165d146e4558adf0842235a27ec4fd0bea1a84813851b086a10042248af7091e33a46fc8429175a03fc4c98a0725520a845a48ccb22c223ba294d163140d146e2fa848b0df5141644480528a033cc47ad81f511c513fe3fc81d089db358460c8e8489b30cc428244d3a2aa281a264c43f10c5125e271885c887317bc86f442190be2ddc022880287d74ac40e8400f801e07421ebc2d900f108ce0e482af0466108436643aba04206cc289827d0382191c9248248870315e43cc435796ee025219bc57f092a147218dc73f039216da147cc5d03a30a3c42c830f127e23fc1a28936832f0a3c19b415f851e2164187893f032e074407f835703a203fc187893f0d9a18440af83eb1245057e147885903a203fc187893f092e1b34306815f00ee18f43be831b07560f5c1c080191946) (ReplayFast.packedGroup 6 0x4745d2919b042d114e5b8812317b505762ee85e1184e05745e844518b7a1714371442b8bbe177445f441d8bba16743258d1e88372e3c0918c5487ff07240af43cb96aa163c5ad43b18a122f82081c103118d0eb66b78edd02463a3a151c2a309490e9e17786f882eb157c0ba429d8136191432a8487053a09c21d1c1c9238a1472162c2c5119502a622880a8867302ac3b987110802165c6f485b1083a2bc2190cb3922fd034605587730802143c068867916590bee3b980aa85eb455451442b188da0ac205bc5850cf622bc28280b685d7269426940fb84da03ea10ac21518710ab62ac9286840f461c10341d38c361cba0b4c6050c0e36da074c53722f2349a071c1690b0a13a405587730d8e038c823915481c705a40e9807512ca038c2fa80e881c7038c6ec89ea84c325942be8a1282d302ac3b986c702d202540e0915513b905a605587730d8e02540e0915501c605a438889eb13ea456c23841d381c602ac3b986c704c202540e081d28137026c6ab42a583ce458a130c58509d2411c07180ab0ee61b1c0e9d1550c25038e27480ab0ee61b1c45781c101c6074c15780ff10be02ac3b986c703824554200905305d5074e05587730d8e13a445781c122aa038c0e9840125aa1f6c3f887df0f42054479541d389d222bc0e780e3038202ac3b986c71226074c30a809b01561dcc363915510d628a40b7c4011145038e2fa816904c213a445781cf01561dcc36381c122aa1de435584010fea244c0e9800501c609f4104815e81c7038c8608e1081c7073c4898c3505ba01e419091ab05b6121c0b780e32282193a0e9c4e90bbe17cc0e985da84c305a405587730d8e13a445781c104c2074c69584e923a6177c1cf85d12096149c82a426182a202ac3b986c709d222bc0e0915520a611143c941d38bb20a7c156416989d202ac3b986c708024584457927b02d2302c2bb82f504c2176415287ef03a5098660586270aaa45846d9841113da042c13042f5915e07048aa82eb90d603420b4d27b09d222bc2aa916101561dcc36381c122aa115405587730d8e07042008781055228dc2d78fff03824554157810110da05a40b290ad06b5098684b8ba70aaa13a42ef85f303a648846cd834122f2445c693826085930a2c215425381561dcc200850f206a28120e3d22d0efd03d6618816524822232068c8a30b5216cc88e40a988ae2b82033c0670151031603391948143019c338403184a613a42aa92931d0211d4315865d006210048b080a103d6322482685332166031477282c9214219fa062c6b113123e2c7bf8f8d1f2a37ec1d3856d157902862aa84e9006211d4315865d0c4e4a4c12981c10802177c2f985370682445c2d186610a06457c0e3881b0d62253c47b820b120100c62aa803101a245848268fb901423f04299834109d203141b784751f6618ac1ce865d1232206c28185a2818b155424f803101a245848268fb901423f047d9839d15810286299855522c20d3427484f506ce0dac24f8d9914b64a4c7d992271c0e03141d3881b101e478405040d1806215548b084e90be614dc82680d106ce127c52d92930eba489c2558c111a0626e2068c5551f8213a429b9161209a15547dc916109d24a4c23a8fb3095618ac1ce8d030cba2af2018c55522c20d0419f82eb1f8205441a684f51f8a0dbc7d98d99072600c406880f51f710bae1b381511f890ba692881ee85a734fc696427b8166426c3bf42718b0e026c83e426f8cba18ac947425d8c1225fa11ec45309b107860f08a3482b70abc31086cb0b76056a11dcaff14062ed456d422f8802268c9548b2e845717e43b986c704560abc77c822e845717e43b986c722aa21bc11589e4845f10042fc87730d8e455443789ff225e275a115c107055e2c0488d422184ba3622106c09523823bbc45741bd820a40e20ccd1e3021d05762008f84806b06f401a92bd0c56057437780b324a649ec1a5415d80aa00d40a992bd0c56031e19c8c58806b06f40e8834d00aa323411181990526057402e8019003600f401a85770b1205ac0f4820d1f0a05b471c8e53018e07248698ab5074e3952106c0550f5610a41c88b37086a0dd465c8a93155a165444d403580aa0664149805d007a0064651815d03a232341068375044208ac0828429006908ae77e812b1f8908866468e3917de39640e48c3108520ca2106c05503320a4c02e803d003206f40e8834d04460834063ce5d1c4e38e472980031cae07d43b080c707520004337856f24e21b3c72f420d80aa09340cc829300ba00f400c81bd041a27649218312841b32340f4810515e60dbc21441bd80aa1fb414581999106093a0aec15318b504de5d982ae822f0f3c20d40e39956191426f84dd0caa161c26785cf022e001c86384750b1a0c2415c910518a634446634061942e038c07f816502ba43f4030813703324a620aecc33186e265401180171756305409b40618e9243f432286c307e611b43d4806102ba05ac07f80e282bb0ec48439017067504de5798105142e038e8b186cd0c221b14368905f0e9243f40de813701c6065a09bcb1b21fa210c17d82f907de2b0459d901710162d9a071c645062a09f4071815d16ce0bac09b81351ba626f2071d0fd0c8a0c5407181990bc21d7c6e083ff0796001c2cd415d96ce08344de815d0122162403a870b2169)) (q (ReplayFast.packedGroup 6 0x55c13a80a681531004060808f01522ff403984a10bc2163400f86290c5a085c3cb837709be1132060c01f0bc20de4060808f021d0306314862d0802085a039c073011f17842a8801e80fb015400f4073803e01cc1b5807d0bba1784235807d0bc2023c06080d71a1231a40ac40d78bc2106462f8ae0818302a42f085df0bba2ff4633832925921132047ccf718be023a054c5e1021d023e2f0900480e701f42f08471015201cc2338cf70bc202a42ef8d0918d20d445708331058901ce039801e80fb007c31484dd06ea136a039c0e107a101261a78470806b041457a401f8bba065c03e80730092007c047803501822e6c5c18b8704aa035c2ef81d50446145c41082ff187244e435e828c8183177c2f081f707d62f940948c4c806b00542ef8049011e17745c58c91006a33442b0801506da333400a85df0bc204b41f58bea80fb012400f8015018206bc3b7804500fa04646648b8b192233145f5803506a63344238812d06da333208cc07d018206bc3b780450bbe075411191b300e6012400f85dd0232080c0fb8ca11776326c5f28ca90ec20ea41a985610cde15bc09687c30a4a0db468c4119803e03048d9807d0bbe07541118073009217745cd8b8316da2e5401a876107522e9433785610ade0d343e185251751030602485dd032e023e04780c116fe07dc63940c183fa358a047c015171631e40f98c9080e7012400a85df0bba156c29d8ba519a232a40fb8196809300542ef85dd0c5a01242ad853b17222e94668808f00e6322c12481fd11e901ce00a85df0c5a06b4039408f8bbe088c0ea801519a2322c1128cbc80cf14f40e840498182023c00f85df0a5614cc5d28d0f1a3e01240e881fd19c6322c4f18571056e0af467d8bcd19e2309c1d4817d00cd030604780150a563342047c01f002a177c31680c1199204642b88cc50776023c5e04119802a03045c585dd18f208040cb40c1823e007c5cd85df0c5a07440ff8b7f0ae20eec5b68b95011f0ea42008488803f005400f808f023204e45c58b9f16fe03040ff815c82730464047801f002a04e46668c79198a080427d815d8bbe17742f0882a8273023c08fc20300f9046604785df0bba0d9c2a340c196fe13ec5ca408f81820d9c04740c18182177c2ee81190ac231b40918ce30572309a08cc5df0bba15845d240c1811e0d9c95c8ce3002a18a42ee827e811f047c5d28d17025e31b201ac01503f607e45c5401f811e030401a8367173e005400f8ccc818300d41b483671a2e023e2ee85e11e0901ce6fb81d4806b177c1e6870b0685007e10181d0802b007c01a80150bbe17743f68547174900d600f801508e217742f086f508da33dc1ac8d16803f4ae400ac035002a01cc00f806f17462e4a03ec5dd032d00d62f081390aa204e4060803516fe312403e84aa806b00d409c8539011e04640d4816d02b9046601a81390bba177c04785090232177c2ee850907fe05720b6c5dd0bc20724492892d123204142048327129d05762ef85dd0bc22c3c55a8ae909323474387905f16ba2cc2047c0c10bba023c16d85df03d205740d4811902da06640bc41a98c5217742f08435180e06da0ccc5e30bbe1784343892082db177c0bc85e3131642244c1415d8bba030404782db03d202ac3b987110bc2177c0e481c5159604644c58105178a267a08cc791136a318c5cf811902463082060c5e125762d92047c0c1011d04e601a81390bc2043c0f386290bba17845b880df18a606d458c8bfc8273178408785dd027211ac0db8c6302522ff209cc0350c5204e41b684de827300d408fc5df0bba1cc208cc5e1215a1dea060cb8f18aa18a42f0862d083604a40c1857301da0662047cc550c5218b45c7841b0252052c2b94035818200d42008c6d011e18a4316811b0296005c10b905102522e92060c5e1006a18a431684010182043c0f382168183100463685e10182478c0c1808e818310046368119011f1154613407d98921784094845717c2060c08c8198806b03040ae8c2906be18a403e808f006a0c4c0c4841a811f177c2ee85e115e6041429d8c290b8a0c2409c92b5011e158c087811f0926458c366861102da30245bd8201024e06a20b6c5dd020a124c8b186cd0c22177c0b68b75040204bc0d4c945125a13ec691416d8bba04142f081250246288c5cf846b0f0e0fdc11d408f8bba1784579810517b62f440928d5f17fa06a402e837512d611ac0b6808f17ea2fe41d48488827317742f08af3020a060c08c91e3142e043c21588ad17aa04e411d415d8bba18a42f0862d18da115461381830232478c0878f85042d03062ee835f0bbe0574284845101820d0429d841c82bb12140ae84518bba09a414882db08a105762ee835f0bbe178406084a5231a341c3778a3716ca046c0ae8f8508a512962ef85dd19160d0429d448580fa0d7e2ee85df016202bc05980df01b61294149848506be14246248b7f0957115c094814b17c10d7e316835e894b037c05785dd05b6315441081290836052c42344938bbe177450681c9120110ae2ee88de80fb177c2e085bd0bba47846828299085601f429d44898bba2b021afc35f03d112162ef8b9d24d2075208fc5df023e2dd45bd8b7f0eee357a08fc5df08ae3024624811f0eee2f6a22bc5df0bc204a40918bd107d6303220dc41b182d1156314862d0246) (q (ReplayFast.packedGroup 6 0x1012046c4b9034205447a8408782ae004c30d88490a12334a006c021001a2ddc1b992a4801b00841f6916100de0032041d16100420f1c1b98427045a2dda037c02106ce01bc6fc8bac80df179c401405f86ce0082029c8bb068a27da010c05f004100e66c18ee902463a62010c0150042064c0b680e90f8200e48b0858520aa0e6405f80bd0272014c84a806f073e174434a8ca506160b6a037c1c101fe245481480aa80a7161496a914b19ae04240294039a09600840c9816d0f820ecc1da86270c5600e4041853901820d0403780c303aa0344043808d0bee400410e87010629034681980130c36055c06885090a1a2d62060c0150be601bc81987c1073e1b8406080fc8107005401c83b500de00841d9862b0c4e40cc0c9816d01d21f046cd837b03ae0d04041839f01fb010409e8157209203440ae40839b3617cc03785d520021ec404180c303da17dc14c831480730ecc010819302da156c29d837b069602fc05e8d05027200e4212835a8073005429d855b0c4e2ca415f81d509fd008619e80210b0a2192010d2091d06492c0be8df9086a0c6400d80250042009c0c9816d01d21f041cd834d0c560ebc19f855b0a760c9407e84b900723cf47e48efd0e7a3f0201cc413069a0b0415d8eb31c6a00e419a86f10c9a030c71a84b900260c540ae8179134a462425387351fd63e241c540fd802a14ec2ad83af0c56189c1cd832301864a7c04384b90bee01fc18a9281056a0a645ee8e3504a2269407e8265228d064e02a817da0960ed20b6d2cb0e2a103c0b6803d00aa017486483b482db1c54207891b0cda40cc23187c100260dec2ab834b017a04e40ea82971a7a0b4c0bc89a511ca26142458443112103a600a80e90e2a118c2f885d10bb2479c1d9862b08721672074c0e90a4a16720aec4b903aa0b2c28483ac81d303a48259055018503a6074815d007a1d9402e415d802a03a41bd842520960f6c1d983b50e7218ac03780410a6203ec2d084ef0dc238c2074c015073e492c2e585d10baa20941a08533222e03a465241578cb223448938b20828704e416b413d91a61ae471541398296050c08d411f879a050208cc3b9079a465a060c01521fe076a054c0150c8a162480980911ba6380c92081d90719007e2f8839680270304009801f0152190c64682d910f60f5c08f8517027204f408c83fb02ae421c68a8f0f0a160d1c8998349004e006c05f80b31a0a07bc04b8c5d1972243a0abc01f0026030405483d70c8604e409e82d910f604640ab8a9e8233190c09e8d7b186633cc08c4157964e03042388b3d15b20cb457e4139823e145c00980c101521574646411f802602a46468539023e2cd45978a010e42074208fc0130aa62cca08cc0db03250306060801308ca41d4054c0a91469030657e80a9146a004c48d902715b22ed450040a9815204640ce80c1003e07440e58581050a460c37386730d8e08c415780770fa1046605480c104462cf430b82ff002613d42c081cb164e046456c8105047a334c15784710d9611942dd85f1250e07540f082970a723ccc20b8c9c8233004c23080c1039613d411182ff0be23a7c29c81d503c20a5c2a78f330dce0c1c0979291036a359a060cafd0182067459e869f140103060608b2681af116423840c19346030423880a902be152c59a87211401030659e80c105de2802060c0a9167a004c2f892870a72459459a830f1666072413c40a98152268c0098b2f018233cc2e883c5165e007c03a8b3d15fa035c50080750b0e185c17785fb0755035e3108a81176a28a2060cb2f164e004c59e80c108e219b456c87ff15f9030600f80a9134601d454f8895003e02a44d18075164e2a7c1f08495167a132457e40a9967a088c17f81e103a207145fb8a008027030400f80a904462cec06b80ab0ee61d548b486c70e7e1dc42008b3d1672178c51a882d166a2cbc2bc85ab09ca30ac0e6838105c22a7c2fd9173074e0cac1d28013096d035e59d80d701561dcc39f8401023207a40e08cb7166904660548b3b01ae02ac3b987550e7e100400f82e11669035e59780c1818202a659d8b3d080245c43b986c70151030659d801f00ea02540e08b3d0802485c50040b7866211c203ec5590be24a1a00fc8c502022cf400f8a35032a47bc500407388020d5c9558cd6803f01f400f8b3b01561dcc05b80731efa0c8205bc07d003e08bc59d40a99346065c9198a0080fb02a403e801f16762cf420089fd04e62302054c01f16762cf42f1861701561dc43b988c514022cd412f84e524ea2b6203ec01f167601f404d80a703822cf42f18401045501f6593807d0986068203ec01f1676100420288c480e7007c59d8b3d0bc6100411581c1016e029a02cc1bd0e65007e00f8059021e0b6425c81e508410166462891b08e2007c5938a0115c6074200fcd5508e241d42308c8d05b20744087805903ca15a469940158bc200542ee8f04802b177c2ee807d002a007c2a38d16803f4ae400ac01f06e201f42ee8d170bbe14ec0398015199a345c00f85c10b7a14dc6448c85011f07fc0e8407d80fa0dbc00f407d8bba17842364073803e177c3168073007e07543b781af207d01ce03e8073224101f600f85e10ac618b400a807d049e01cc2ef85dd076101ce2f0858d00e6128405484010f2e023c52a40a98152007c2f0862d0516) (ReplayFast.packedGroup 6 0x1b1c269877505ea074a010c0211672011446480ab0ee61b1c04a800f0802029c0a88de9038201da010c021167202ac3b986c7012a01140078401014e0704269814700ef01dc77c82ae8043178c055877120120254022800f0802029c0a886dd03822f640108874812b026c0558773012a1b1c15289ea8137011420f4095801e0114813815106722ce405587730d8e409c03a809503820bd42874077812a070417a40738166071a022c00f0136161407281b900ee495c02287b707e64154062807303a202ac3b9867301ee09f4140848721fa0f542fb40f7a30226fc0e2823081cb17d4200800f018a038c055809b0abe1dcc363858502a2011408892a503820abc07f801505610116062809b001e17d407280a7001a217c96a80e3008a1e042af87ea81cb01cc062918103a2039405587730d8e143c2d9861922de26ea072c2fb0c3e46044708ec115e9031604d8073001e01d408b815115ea410c470409b801e02540e080731586004c6e88b39091e05ba039c073080245c43b986c703a2026c15781c52151026e07280c5001e03fc0f3885f0135039603980c5001e100481a91430b2e029c0ee885e81371884200830480e7003c039809b012a0704062840122e21dcc363861705ea02540e08adf114501ce06280e50c4201cc07b885710d227d207bc40122e21dcc8b486c724c60a8446d80f7110901ce00780c5080245c43be86490ee645a4363810100e6003c0868a2881cb003c062840122e21df4324877322d21b1c2f1861723160394080849d00e62774086c11713d501ce039814f1455040643b8073115503962f186170802462c8b8877322d23b0446d888510ee418492380e520ba10542b582e2818b031400780950382100490b91710ee61b1c2f1861705ea0402062c00f0d5a003c03a801302220314200800f0bea1d0c90b40c584c203144f54101888a462a007c161001e282c086800f080245c43b986c711ae04048b14147a2e24b043b9410d82be051c0b08401001e282c8b8877322d21b1c90b810d07c9057e0e88161080245c43b986c7001e057c91989ac82c3003c5ad4147801e2d6c0a380ab0ee645a436383a702bf003c50541358dde418c81f40f781ee4892053c5f5026a029a0a3c00f147d01ce8aa81c100e504d62c2800d1961045e006858501c623c2088c5f5001a05d2039c0730129003e007857f1ebe0742048c9cf00b9003e0488ac30bc6024427a8d01157613940074091812202ac3b986c702220ffc8aa4091826a072408b811101561dcc0488b39028e23f42bc81c2828f004c248884a826b100405587730e7e32dc50940918b12024409a924b216904d6048858901fe32bc0e0838d004e42d208bc0ab0ee61c4408b8471002612cc59c87550e7e100408889e913de15e41708b2b0f31045e00681110b12045c04887a51369045e00681e701561dcc65781c902be044630680ab0ee61cfc2008c81196e26da07dc5d1036103162468252815342c40624085810a355c03a80a902c20a7461a8205030203ec11f8d7b05ba193c17c811681f71a7404240a9810a01d46ab85871aaa02a456480951b5609c2054c085175616646ab8b6500aa08fc07d40858c8a051c0428055115205ac1e0803d022102160548487026a051c5d581e9026a0f640548085090e09265d585f683d30f3c1fc85f6826b051c0548487175643f41fc83f10bed03ee6bd84870c8a08140c082dd0c9e03ec08bcde5227e43f2054c1470152045c09a81e906ce43f20f4c4cf164904d62418748822f0a441498bab011a090c0b381351d4e045c3a44135828e02341218167002604d41208d55015210d422f81e916b22bcc5b3840b1581051e787824904a20b6478782490c8a09542c881470106158427f425584923c3c1218147011909466bd807904860232124c0a902c1008e0118c14848b0b7c009423d821e079c719423b8abe23a2117c589011908b623881c90a960e6c197857f0a0e1d1430783df08e24a841b18f4b0ca614ac79781f71e4108ae7d88fab08fa3b2210dc0b10032086a112c1051cd5087e65b897916bd08766a6847d1b3d085e0fb81d082eb038c0ba410da2aa458c0e0810c83cb00340ba40f5a2ca2c4a00ac01501e9078600a84f283b700542a441d7802a087a0e6c0150a9906fe00a8de2836f005449841b1802a1a520d4c015037d068600a8c3a833300548204197802a349a0c9c0150e5905f600a876882db00543a9415d802a0ef2073c01501cd055e00a8534827f005409f413d802a404a085c01524d503f600a872681d3005490e40d1802a4792060c0150dc1023600a8c30810f00545044083802a0912037c0150361017e00a862e80bb00542ed402190f243d4439400d801a01bc010805f07ea017406188892596118c8948083087218ac85a408380ba008444483ed0695017602f805d0cda0b6c041405d80de00841f9805f07ea030c96584630972042c02e81d50026021c0468d3d215a03040d08d6f025e3d42060cedd1d7a11f476b408d852e05e44d288e5094e3c4477884431309021e037802100be030c23190cc80bf01bc01083f307be246c006805f084e10a4043852d002603fc0ea84b9011a14241658d6f1ea204bc76e408d880202ac3b986c705d6110422d873517fe27e2043c01301fe07540438401011a05e44d2859f094e))))) (q (q (q (ReplayFast.packedGroup 6 0x14c2c28587051a09442bb809e80a7011c2bb8081051a014a040c047014e189c017808d0182003404080e50f7d02360538013022212e4046800d0b1215842a3806703aa3d4a046c0130222101c2bb81c301b6031a029c091012d011e023808d0136098400981110386031c029840701b7407c0d8409185460742029c09b011a098400981c3018e12e4088805319f20cec1d480551795014e04d808d04c2004c0e180c702a209cc007802f0be6029c0d880e509ca0e0c19f805301220482029c0a7053e376c13d805303d1011e046809b0026098412881c3008e0a8c04b4047815606048188046813700bc60590ab005e302c27482c9038202340178c0b04e60fec23786a11b5a004c01981c30136038a046c0a7001a0692040c2bb0a8e0662017c175005e023406d858704fe094c0409253014e06c4273800d013609440d3853906da147c084874a810300bc0538175011a036c129859d001a09fc0d3808100250426053840f0622143a040c09b0101036e2c3823a805f029c0d4802f0a72036c322845f0f562fcc20783c10539036e13f802f02ea029c0d4853904a616740068265034e051c21684eb01b500be129859d005e029c0d4800d04ca0da41b681b31bf2042413f41b397e61cac46a414784fe425c05381a9001a0994084c1a701b7004c040c1b10722044425c81c31fda3f8c1c18146805f06a40ba80a704a616747f3827f0362139c00681a7209a147c7f7874f0c6200bc84b834b079a3fdc1ce81c6805f029c129859d005e31fc21680db08be0dbc0848d05010209d20d4c1750abe06a418e842c8353425c1a34199801e074446681b082eb14ec00781d102ea03da071c1b301c5058605d9076828335fc17240ada56e0582053c0a701ee0afc5da8204813f144c31e8095246603da03fc2ef0c2e144c31e86470df1011e26181c30d6d00ee83a8609252e155c01d809f07ce36740ef8883023100ee2ab809f039e41d430486430bde14841c38313008e1094074803b033201fc10c87fb0e2e08ba03fc8ed02cd011e83a86430c12073c023803b02d5011e32190750c1217bc2ab809f039e02b4295852100fe0c5c1cf814112da00ec2ec80b9048208dc02381a880ff01fc843422f8456004a056c5570aa6027c0e790750c12190c05680af01660e1c84385e500760ed42c5422b8276089e11582f51025073e83a80d98c12190c6768316813f155c0e78079013e036403241cf8ba2182421341b79bee06b441e41a5870e0ecc08cc11907f5063e7688ff508fa3fa20c3cda908fa36ba0bfc57b148904367868f0b08fa3b0a063c0c7021a0a8c0d9416189b60edc260413b85f63ed209ac0f704720c0c0ee41218576186c1c1901d02c1037622f8a89035a00a204bc1b301ed02363228097011a195413882531845023600a8097010a03740d2810f039e161c09a818f0119037613f855f022e025c2c382530b3a3484046409781ba156c29d8097045e094c2ce8d20812f14ec13f800f002a095404b40dd801e09840e8827f002a13f204bc4e3012d036e1a58025003609da04bd219012901c60dc80f708960812030c4990a36089a01cc4e3056e125a00ac015036e079a00ac0ff0c8a05ac5d5808502ca00e426e80dd0582018431391510f7626540038017012e0fbc1f9826b186a0054953406181fe19140b580db05b2018401cc0ff02ca00e40598187098100e61ec8249007100ee03c80da807303fc0b5817f00aa0b640db80850c8a0c5414c80ff02ca09b4134816b027600ec856846d00e217cc01c4071862a04ec16b85d70f6200e61298039020a097a01dc64506120c540b58ea702ca061c32283b700e20234372803b215a0482184c16b1d4e037432283b70491036e18b805f01b6090c03f41bf8ba217640df43059b760d846a841b78c8a03fc182839f0b9617442ec81b6860b03fc3d542ff9d4a047477b42fb9f7e11f4765416182c23ff410242a38392003a036c06d09da3adc0918db8841b4a5c151411785c60742088c20d0222128c08b41c38916123c0e142f986ca11c217ac35308e10b8e2a2847085c3152c23842df86a211c216ec35908e10b6e1ae84708597111c23842c5887e11c213dc5eb0cbd036606c827a8583061476d42bf891a004a15dc1b90922004a15bc62124310ac62c288f082eb1c840d840e58ace03940d88175001d0a9650389a5036501be03785cc853b1bb42b24293828211a20bac72102e9003e0078b5880a7003c0294061801e0182148c00f0b6908e60078238851b003c438402f801e00ba0cfc00f033d09fe0078b6084eb003c42d4273801e214a132c00f22ed09860078ea884bf003c4c84255801e21220f1c00f03c5094e007864a84a3003c59b4231801e45ea106c00f222508160078b1a83d3003c58441e5801e272a0eec00f1491074e0078986838f003c56041c3801e2ab20dcc00f11bd06c60078b668303003c4a04175801e1f1a0b7c00f12e105860078b4c82bf003c5264151801e2daa0a3c00f1589045e0078b1e8223003c5a8410d801e277a080c00f12cd03de0078a1681cb003c3fb40e3801e2402063c00f1231031600789988157003c49640a7801e2bca04dc00f24b5025600789bc80ef0f2c5a94045986a0e14063402193660a14521400f801e038c009800f012a008410681c1008a17d40f280ab0ee6) (ReplayFast.packedGroup 6 0x131c7378607033e04f40b5805f0116271207ac03b1ce607440cc8e4f1852003c01d80f50352015c08b815f097d03d60d48bfb022e03d40b6834a81eb39c407a80571c3210bc737836f0bd906a601d8e73095e069a0cfc03b147a38b2047c00f0076015c08b808f02bf068c943408f811e04d407a9027035239c4254819f1c9e057c0e8809f1685067e0cf8e72835300ec73981611c6e0a6c0d3ce4f033f06640e840f5807639cc02b81d10332393c0af80f51c5a067451740f5961a14fc07a8b06833307e410181ff1c8a34d46448e3c81eb03d4007418f83562c72064c4ad09462d3a047c00f2596015e007808f1ce6099c73480571a6a018c007818f1c9e023c73982671cd2015c69a8c350006084c722801b007e38f43a880c8831f003c01d8e69011e39cc13380571a6a33f400d84af0685023e0478e4f1cd20b743f68d34811f023c71e8e6905ba0a2c69a415f8076057c2749293052d06060fd81d082bf00ec5fd8297095e4a4c2eb85c901a104d609a815f15c206042bc8aec826b04d40af8ae10303003c01d8ae703a201f4019817502de266c14b898f1b0e07141458f3082df003c320816f0ca904d60ba803b001e057c57085f103a205e40e484f50c8228ac0c080331e1e04d412c82f71ad610d44c7813d0e16020c26b8a85238e0f4a0c0c00f22ca2bac5c289ea82f3003c29c928705c105d606c88aa82df3c3c17b416381b222920afc03b02be130c8138a2b04520bbc4f5415f88862b420acc03b145d054631984d4828f051c7bd820103fe35e40a7d19b0a01051e0fa81f303e236c48cd8f9e825b04bc0968e2c8283146c05b82f882774a440074135801e045c6d886091b5904ae0e48076813300ec04c4045808a0752090c077016e401a08bc1171ded046e28d80d715c1045e08d81171b2604a47008e5701da46dc1c390ad0276004a08dc00f0076045c6c98ef7025e04a47008fbd1cae118c076871d146e477408d814b1f4e3ce4702814d18523e3c0fe82d48237045c6c9810f1dee04a472b41179dee045c7de812502563a943598e56822f003c08b805508c6046c17f8e57251a229c087411b801e00ec08b84630236015477b86b3215a395c0b18159033a0f7208dc00f0222119408bcc2f00c6019472b8017015e046c17f411192de003a084c19d1ab5040601d8033011a366207bc03b169e067452540e3807607540bc8281052e3cca06dc2cb01ae2c2a06cc03b1456079c57a887d13d5025601d899a810b00ec0f380948077003c16c80850076079c0e8800f20ea0364042803b021e036c4bd80e281b3003c0e886a5010a00ec08781e701b1039605b823281c700cc69940e18bd217ac5894085801e038401d907501c6021423440e3801e038401d8643062e341418990bb0b7e0d0a070c00f20ea036e1b68c8c814b075405280db134103660198ceb1a6502ae313807919b630d4070889c814f003c3518e010c1236c40918eb48077003c83a80a701b2003c00980a7007641d430480ab08c64a5c25c80e3070e0d241a380bd004a051411540e3801e41d4053860908c601e494b803b0c8615747d683fa81b705e425389a4818f46741fd40c39e9e35ac16e8f488157003c0558c8c805b030c062802d018e0b740c38d4e818f3f6423e8ecc805b00b416f821c818b031401682df1b4903166d782dd1fbd030e1828a6505ea063a055c00f20ea118c3218609015600ec1a483171a0a34542ae40ab801e41d42318f0f00f1029e646800e813f0724278409593c226a2046c00f0a720234315801e811b14e40468095013e024429f809708ea11cc2ce90270382026c6a3830d145e2c7458b8dcb033a163c11e401d820a06f400e409f801e14e424f8095204e02342348031012e003c29c849f086a072404d8b1d15a2185c082851509ee39f204dc09b14562ed44e4409b89e22bd41df89ea812f2b9c5868a3f0ffe2d6a04ac00f011a14e404a80910bde127c1cb84630c560b8404b8b0d147e2d6c1df8a0a812f195c0074095801e14e408b846312b902465b18a4316260efc508408d811a0244813408d811a2b84048c00f0a7217c400f83950c56118c170811716863b3c5a3408d801e2c1c29c8b4f0c2e4384278857709f207040fa81c5168600044d3826f08f22182040cb4f0886128c7884071801e41d41fd8ff1006e2892033c00f0cda0fea029cc2f06a9011e50388b3143a2c2a017c1d10392282a00ac959001f00bc00a800f008e01d40f1404780a6004a017c047002608c40174053840a05440e3840d095a036a017c151005e03dc7468204805f005400780a70576123c01780c503a604040cf85eb095a3bcc83582a103824572017c0f7091e0aec00780a700ce070477981c6801f003c0a880f7008e0bbc102802f0f2a014a017c2ef0fcd003e128800f04c20aec28986490c7a06e40a88047001e09841288d1b0da2053c07b400f802a078c01780f7001e0b9c0a8400f802a04d400a81e50542057c0538a2f001a003c0b781cb05520b2c362871b0862004a033d1550d8a402415082ef178602ac029c5eb20d612b40094047802a0772017c0c3002b004c0238015040a00bc0428151095a01c2017c095005e014c0d88081038219ec0334081808e191400a82af0d8a1b4407b82a10282082a029c1c7091e160c30d8047002a0a42023c1d1008e)) (q (ReplayFast.packedGroup 6 0x17438b80b9017a004c35c8113005900f6015805308d200f2046c2b302ad00f60e88003005630bc029803c80bf00ac001805f022e000c015814f0e3e0d1c4b08c2f004a0d2400980bd132a00b2029c02b0006023402b9093068e000c015808d00ae46f4087805304ca05bc3444053822e00ac046814f0006015c0ee8c2f07d6030c0e881c500a603a405b80d081d336841008fe081a30bdc1c489ad027a2aca046c02b000602346e781dd21263aec26b408d985e0bdc0e780d1043a023421340d183ba135c8498716811b0f642ec815c80bf373c849834680a704d457a40418056000c08b81df0106014a01ec033023636b2015c1d10056000c020803d001a02346a1805f1ab5023617b811701da0ad40a590ad236e068c05e8d4f0026061c0d0839280bf072c0928dac808737e41a5403d807a045c00181a300821acc0e588a105ae07f486d4041807a000c01580411af2010c1f590931ad6051c0f88d8704aa05dc1a54041807a000c86d81d3251a03b407881fd05ad00f6001802b0086045c3bb804121b6466c02a80b1016601cc01e928d0346424c8de80e903de169c0fb8b39048e409c81982a50a22184471b800301de004c1cc810d033a05ec0dc403d822e000c02090db00aa01cc05981d30566034400181cb25a200f40f590c28083000c0158041039636b408b82bd1a8604946ad40418086010404681f704d21ddc6b581eb021249c4044811702ee36c43bb8d6b1b420dec27d808300bd04264d28109042d017e17b813d00be413410583d31b022ac2046c269237a07ba01dc03b0119026e01d809a812f00ec04b4091807602420bfc03b07b901f601d817e80e700ec039400f80fa003a010c03b0041007e00f800e84db0ab4007420d841a003a0b4c169001d0886110800e837700ec0dd426b80763aaa12ec25d001d034e069800e84cf00ec140426585e6003a130c03b13b5068e01d81a284bf00ec14440898076022212ac03b095d094e01d898084a300ec614424989c2003a121c97f001d0906661800e847f00ec628423d91f2003a11dc65d001d0026004800e847300ec473423780762202119c66d001d08c649a800e845f33cc007422b80764692114cb3f001d087635d800e842f00ec404421380762e32105c03b2089081674f800e83ff4a1c00741fd807648b20fdca87001d07e601d8a1a83ef459400741f58e0e003a0f9c03b0dbd07a6258800e83cb127c00741e388ca003a0f0c477001d077e302800e83bb190400741d38be2003a0e7c5ef001d072e231800e838f00ec44341c38076241a0dcc03b145506ce01d8a24836300ec44241ad80760bf20d5c03b147d06a601d8a38834f00ec14d419f807629120ccc03b148506062a9800e82ef155c007416d80760a5a0afc559001d053e304800e825b0e540074127871e003a079c03b1475033e01d8a4a814f00ec520408f8c06003a041c607001d015e230800e809f00ec4e44041801e010c08b87771ad60bdc6c381ff1b6217fc2ab815f03c2003c2ab8b91048e01048de909305d1010e00785590cda010c02781ad214232242c38db107c6015a027c03b001e013c6d88d6b03fe361c13482970112469c0bb8a58809f00ec86d805500e6436c058928d237a03cc0788bd28087003c2ac8043028e3c8c7a78d6b03f2053a021c00f007619b42ac8043052e1e0494680828087003c021866d0ab2013c2b180839b6235e40fc8d86809f466c0474043824e003a015c00f0006013c02180830056074405380cf011e1a4c093c66d021d023e007823f024e023c1f54127801e19b45b240cf828e3c8c0fd8f4e814f00ec14b802b8056020c7ad804303023e7a041c02b022e020c15e8e9d02463bb2041c00f022e000c02780050086033c2f882bd06f614bc074800f0006118c51b804f014e020c74581231db1033e007826903de46f4047c46306f5020e10081d080af302c5664043801e00ac08b86090aae015c02182bd010600ec257826903de009c1a540839f3a049c74e4043801e045c304804280b7090c02f40578056000c0e881f3001e156404181170c12015c02d408380760a5c0ea8f3080af003c08b85590c0a1824002804f00ae020c3499087048224bc169405b87d6015e7a6812f1db100ae10b80030056015c007866d0eee118c0214057805607440fe8f23001e045c231804f057a34f2021cf79025e3b8a015c02b00ae07440078005022e080c0fe8f4f1e4617fc2ab81ef0566010a02bd1bd000500ae00181d104fa080c0078117000a013c015837b1ef618043bb90a10b0e0acc6058e7b008702fc068402b801e15641f54003801e015c0478557000644cc7364003825a393c0cc819f1a6a000c0d682171c89000e0078057011e15640cc819f1a6a04b472780cf06fa05b4111811704ce076401580431cd2000c5d0847b0cd6198c02d81f7024e391415e8e18833f015c1b8808e825b066409681531a6904b6007808f025a099a0ccce3d03320744727800f0076015c04785570ab22e340e480771ce906660e8800f04fa38f40b68057011e155c0fe81f11a6a39145c88055048d05b601d800f00ae023c2ac82971c9e0a240ea8c811c79057e01d81c90511023e01d808f1ce60a5c0d340f580762782047c03b001e015c07a91650352023c7398bfb022e07440cc8e4f1c5a30a425f8e71169e) (q (ReplayFast.packedGroup 6 0x1e40e9801f000217540cb80bd00a1007e07d8001803e000400b807903a6002c23481d10066356411b81c900de35a200fc02b09d200a400b8079003e0112018c001010900a60008017005600ec01e82cd037600c40bb8029008619fa01ec02b0a56005c01e8001010d00ee000800b00be007e05e80010526002a000c001002e00ac01d803f003e100c447401f822e007c0c1818b00260e1c113405180f2074c163815c803f01e400f852f008b074c0cb401f83a6007a01fc03b0002005c01582cd0a5600f608081d0807700ac0bb803d215a005c01d8b28807b002c0e5800103a6478c04882a705a1007e0288196800300ac0008177003e223c018c1ad03e607b45d890e2803f00ac0008177003e002c0e58031002e074c05d8189031a06146e391e302ce46f41538d0700260224167883d0149000601f801700f200ac0008115007a011404690e3176209ac02d408d8312223a022c2c302ad00f600b807903a617640dd815c800300ac000852b01f50006000800b073e11a2000c02b002e14ac07d800b03021484295808f022e01e40e9813f032600f409e85230002317201fc543080606b200bc0171e1e002c0e58550802f002c02f80170015002605f81bb001100ae0e9800b008a13d401f81cb011a00ac3858b9d1a0e028c51b85d90ba6042c33f402b811a00fc00581cb008a0db44e385c70246047404b85510ac600aa04bc95b1b310236856808d007e002c0e580918ef60592046c03f010f002c02fc1cb010900fe0058469008a13d402f855d0b863c3c01f405f801611a41ef80ab0a86100c09c81ad00110116048805f010e0ac40224087810e0234005809108d2017c1588067022e00dc0d983bf19b10246046808700be002c0e5902701222ce40af800b0396025c57a8b69013643840e0857b0975025e04b81b9033e163c21940978952002c21a83bf033a13443998711179227aa046c08700be02342ce8c0516960e1c9508fbb20aa40bc009408d8016072c0af8257003e070456a4087960e2c745898159033a021c2c78b16810f038400584350489017e5a1805f0016072c04b405f810e2c440538b4f033a0744019805f01320232043c09d038605640d4803309521c7c043409d897230b404640998192004a046cefb033a24ec019808799d6365a02fcd591c6e019202dc38700a700b40094045969e0fec90f8116800305b41118079022e00cc02281011a823564025817101aa363c2958525000218fc1e182630142199c3b0805b1a4900ee01d81d0808b002c0478f0f0201010e00581cb04320d0a01fc00b0396005e61a8c2f00ca018c1ba80af0166005c00d8117028a05540298399076900ae07a8e26805311a4005c0450132002a010c02103a1002e00581cf03ca05dc0618126804f0a545d390970f0200fc01580288017011408b802703a60444096800b02be07542ce804307b202744d28c051e7d010e0e9812d02be14e40888027010e010c009903301c2017c30b90271fc612f48a3807720b20e8a02fc4ad031d009e01381bb03a6049c0138255017e04b4022815f0c4a18ac046866102fa075a013c1d3025a011402f8369004d017e02281d306e204b2013c027008a017c04680b90695009e0e9812d008a057c02f81270c560234128913306960ecc013801b0e160e3411592c5111e0b32022c111008902e60e8881b18ba057c385409d899a131477d408d811a027412882550e75027604e81d3024e18ac0968111017206da04ec1d3025a04445c88177008902360e98127025a18ac046852b17210236126824b04d2310a043c08701a2017c5b180d10222057c29c80db03a22d6c5a78b1d039210dc57a800d013a0e8404680cc81a3034406dc1110015034608880da8187077402240b982be011204ec11707f602661b48086811b132c005406981fa46ba02fc17703c90116022800b00be0fec61a838719722a441628aaa80bf011461a838708fd011602292a100be045a022c1cf024e18ac02f808c8017002c0348044811b046408b4045839e049c31581e502ee09240e880450a5648ea022cf91186a011479d824f1902097a034c00b03ca05dc0e7812704aa08fc08b805f01be0e1461a82608017002c7e18e3702c201a40d38fc703a202647c1808d019e02747db856d16d102360058fc31c6e05840d380691f8e337c05c81d101323e0c08b8cdd018602747db8c050ada02340e98fc5024e034431583b31575034601b833702be01da04ccf911722000404c923b14d6146401f81af1f8a057c0ec409d87aa0272061c00b1f8601a47e381990183163c0cf40b99c6e05849678759231e062c0044099a4760a54535400b8b3a02347e284a12266074c093862b01720d241a5800b02be009c3858f17013248d407140b99f5e3edc1e6811707660e745558a9109522b0a005cfaf22663edc1a4834b02be0da41b8870b022e36548c8800a811b14e4043c1d3025901a60b085a480bf017c02482db1b1d017e7d782f51b29017602e828b0ad2090202ec62b03be3a8a029c8cf006e2262020c1dd09b500f60b6828e805702cc4614003805600f4001805f0082045c0d181e10a56109c19980bf017a03e40d68ca48007045c015803d000630bc17b81a300be053c2128053008203042eb80f1011a459c02e80c3028e074202ec0690b99014e1c3808702ba) (ReplayFast.packedGroup 6 0x1a1421485d90822103c06584c1015a02d405d82d70ed603740e88d3d025601b2006c0030396109c00d80ff0006003402281e90466101c2e88013004a00ac0118a068057122c5cc861b005e334a012c0451aa5008e8b190590542186c0498d0d12222a3455389ab1549006e00181cb0851000e0158003003600b401180370d8a1c6c02281d303c210d40098205004a2d3a015c003003600b401180370d8a1c6c02281d303c210d41028b4f002610c4015403783a6081429482eb01fe16e4033402383a600b4102801b006e047c5d589b502ca05ac1fe808b0046265201bc00303a600b410280ff0a521b1438d804503c210d45a780130036047c012c431004900b603c842703a606fc00dc01b002500960018a07004a2d3a00dc003009a00b400d80c90057011c0ac401b809a00b407a84b91e1a006c783807900920bd4015402d809a12e40018b4f140e074c01280c9003601e4224842700be17646e7815d0a5602f40dd8142804b056449382ef246e264c1818a8d160a123c2bd807e8037006c0128ff48037006c012cceb0189006e7f282f519d636ea001c4c3003601e400984b90006047c01680f5004900b626180c9094e05644fc87e3117900967868f1505be3c1a001c3870006130c1e686fd004a00ec20189948007006c78784c3002612e403c8387005a03fc0018053006e42b48a683b500a2031475c402d870e006c78784c3002612e403c924b068e0d0c05e81bb000e00b4856899501ce0a9c95a401b81ae112402281d303c20c7c00d80bf016602f40dd81d11b9e034c0d3852b0a42320c0cb8ca500dd006e224831f03a605741a18333054e006c623924a80ab072c0228377240e0782026c04500ae137a022c045001a18ac0ee81a4808b01ec0ee8069010a0744039804504fa094412a8b89097e015400984ad009a06ac07981c908863d44038815306f501560ee806915862d6c5a780cf074212540ce844318ca454a022c07303a202140ee8069008a2b0c5ad8b4f019e0e840e4819d08863194043404580e6011402a81d1010a077430b804d035603cc0d981c9088612a42bf84950b2a06c40a4816a80e705640268b1c808b022400981dd00d2011407b8080808b022400981d103ba01a4256804d01e6110c02280728113077425c407380f601a422184a91ff101360268085161a3404039408580f60774315806904663a8c033835480e7077430b8c2d153228cc5a1404d83a2077430b84f5039201cc680804d1556067422188910916004a039c069152215fc043404d80d2021a00ac0ff083210a404a400f86e2359a002c00f0a72163c2c985170c2e00540af81d1033e01dc0e48039000a01345094005801e00542c786170a7207440cf851702be01dc01c89b7039201ec0028073055e1b2c2dd821f027a3402039c00f002a163c0e8819f0a2e057c03b81c902521b24509403984b219d40948038802b163c00a800f00f214e428b819f03a226dc0198285038a082435486c7055e03fc0828429200d005628b800f002a07440198084802b01ec03c806500aa06d40398014810b021400780790a2e1634044871f02e502262c782cb162d0216042858f1425005632a8014810b163c00781d105da01e428b82a1033e2f0c64c89b711b60c0c55d80850796057c6e78aed09320e2428d8422810b15fc5c2404d97ee486c3648207050e0644026400f810a074400782e301120304046808f01fe079c019810501222b9c1f48259136a263a047c51703a20b8c4bd808f237a0d2405f82550b6d02467878da6811f00cc69c408d810a003c04483eb03a20b8c2c7851702420894576408583a2003c17180890b1e2bb408280330a3602340e0828b055e021469c86cd03b618440308aba811b074401982e30a2e25ec6b881c518b626da007c00f0112145c7f9400f811a003c0608089204e145c602819d089e01640de8637142901660ce844f00b2323a046c08903a203042c7851700ee2bb40e981ff039204146028caf033a113c3738733191e18dc8374089841a03042c78517162e30141df8a12810f10a407f8013091e334a02ec43d132d01460288aae80030174000408582d20002041c25d000101ee0ef800080f3053c000406b85720002034c0830001017e18f82f700920bc202dc0330a36368a028c4a7152901166da82031f41010e0dc806b131d00fe0dc898f00d60c1a01ec0331a6e34c428d8094807701ec063402980d600a44df402b88923572014c2530002068c035802b134e00a4136803303ba1f4c1418287059600c44c7805701a6373a018c5eb05de32641508bb5020a31bc24691ef0d7e1a043ca8191026218ec83580eb079202a2015c3bf04a500a6035825f193e1b148048029134e12d412940298002097c64f86c520120bbc29e921b03aa01ac0e981790e4200a40a781e31e8e00cc0fe80651ae100a600081d303ba04ec26d81e1036a128469e906b057a0ae42f482151e3d007e0358964802f2d6c43e8a0a8017088c13680331a6230d403180650516086c4494009826e0562000c001047a15a4005800103c608f40e880090aba01e40e9852b0a42149400b81f50e163174128822b00d1005e0e980bd037601a2004c0790002002c0f181dd03a608ec00b8349017a065c004401783ba08ec00581e3063900060058001039600c2000c029002e)))) (q (q (ReplayFast.packedGroup 5 0x660168027000a0414001800900f214e40b680110a2e00bc0e0851b00660064000803d1b72320c8de900a805f000c00480790a7205b400885170a3600cc00c8001007a35b48de8781174e1b02016c0070355009e0e8802700061502013c003037200142f48c7d13d5007e0018a84800f000c01381b9005a00142f481d1039231f429f800713aa15fc00f80cc800f07440148003004e06e401680050bd214fc0e48c7d005e04f44f482790eae0bb41be8006805f000c01381b9005a00142f481c918fa185c001853f037200e44af402d804e000c57a4027820a009a014c07b0011009e0e8802d0a7e072465784e3005210f458e85e9004d00b60e4815a805314fc0e48caf09c616b415786cd0c22347458e80278e96001428f40238066006600c82130fda36e200ccfa31216088200ac55d0011004e0bb80088023057c004400b8b3a36e2000c0010006158a000c00b00060744021800900f20414035800103aa14f422e4001801201e40af80008017002400583710006010c0e8800900f2009c03180650032146c05880130022041471f401183e20042009c00900f20c04911401180f2041410b8e47030207ba005c1d1001201e40088f031c52005478040098006002c004810501fe079c568802315da26d454280291502185c68d905f0902004a014c0030c71008e00181d10012002c082802f0371007e24780128017000c01a80098006002c00481d303720774027822900250026001800b0372007c0e880230356072400440238006002c0dc801f089e409c00d8029004601f40d980750362040c0ac40298006002c0dc801f089e409c11c801a803f03cc005c00b006e00b45838003204e2ed4503400b83a2000c0ee80370046074c0ff851b006205b401d802912ca27d400f81c5081208d405b8a0b001616140ed84728053458c01489c28077000c28d803b20a600fa018c1d303fe00c2020c49b032a0072018c033006e146c0118041008a47bc177887d0606066c42687b31172236c1078030808b00dc28d89f514260114310857909e2282c0e092a4808b0afc00d40418006146c01d8a29007f40b400d403b8066146c8f7916303361b3436386830c221b9c0988061107e012c5488283006100de001802302ea00dc4f582ef22c60c0c82c865a806f000c0e8802f8086263c0e28bf713d500b6011802d033a008c22788fb002500b6001819d23de27aa015c0030236409c019801d026605440ba868307be475c375803f19562a12012c2e101c9008e0018af5163a10f450c8a230025006e81b85b10b662eda006c1750007003402281d30006072c0f081e9046601341db804100aa) (ReplayFast.packedGroup 4 0x137c1ef8175001214e405b831b0dee00360198140800f000c81381d1000605d400181e7004900160d581d1001214e40278721033d0006003800d0356000c00681b903a20044000800500ea06cc1c4800900f23c3c02d4005800a001c00681aa800b003c001800d0372041c00480790022145c0878015003200140674015800607e2007c00303a2002403c8011001a06e428b817f021e071c019851b000a34dc4858e76801b003400b8001000e235c28b8009002a167403b8023001e2d6a011c029027a1a9c1bf400f9a02003c87c801d80062b9a007c07f14150036001800d0002004400485170a36046c041822f200e096a006c00900f200040068083063e08ba006c00303a200440198517003a0014011810f001a079c00740238022002403c8f0f16f236e200ec003204e00440198b4f033a007457a40178006001c0e8814d0046036408380168047000c0a680d90022002e28d800a8033167473b400f801201e407a86f31c5d002e0198040800300044df80070002074413381c50006002429c803516b60abc00886cb00663e6a000c1d1004e001428b8019001e0024008853900f2000428d80228003002403c80110a2e0a14000805d0066002a007c019004e001c28b801504be0414004816d03aa14f415782310d8e003c373812f060d)) (q (ReplayFast.packedGroup 3 0x2ce400a8105001a006400a8007000a2d6c00f89510039007e012801f156500961738a0a803f0e6c1c48d010555007600481d100f2005429e81d502da146c7994019857e0052006c1d1002a001c0048539016e0c6c37b8079003200b409d83df001900660048539004a24cc28e4015803a074400c800900f2001c09d81d1039214e400282430066096400a8029045a0844013801e8033002429c802d119a0062001c00315c100b60019026805300a400181cc804f00a409e4023800606e200cc00315d9005e0018aea802b000c4c7400f8006279a003c003000e058c00281d10016235a003c0290006001c004807903a2) (q (ReplayFast.packedGroup 2 0x2c0168b13000600140048b41000600b404f893c800b002425480590009000e0118003077e003a005c00116c500260088007801a001c004818100f214e40e880010066066400b851b0016236421d8243045e00840b68220801b001c004818100022d1c0038009030207440008199002e04140ce802a800f) (ReplayFast.packedGroup 1 0x380130002005c0008b13000e00240018001087a04140fd8d010036126455c40038002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31923 : (runProg 6 (evenMask 217) (s31923,get4 s31923 0) p31923).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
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
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h56 h64 h76 h80 h84 h90 h91 h93 h94 h98 h99 h107 h109 h110 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u35 := (R u99 Z1765 99)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s31923 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4467 u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z986,(R (R (R (R Z5563 u56 56) u93 93) u109 109) u120 120),Z986,Z986⟩,⟨(R Z2080 u120 120),Z6162,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3107,(R (R Z6993 u28 28) u98 98),Z3107,Z3107⟩⟩,⟨⟨Z271,Z4985,Z271,Z271⟩,⟨Z1184,Z5712,Z1184,Z1184⟩,⟨Z2316,Z6380,Z2316,Z2316⟩,⟨Z3433,(R Z7198 u80 80),Z3433,Z3433⟩⟩,⟨⟨(R u26 (R u12 Z452 12) 26),(R (R Z5113 u84 84) u93 93),(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,⟨Z1614,(R (R (R Z5795 u107 107) u109 109) u127 127),Z1614,Z1614⟩,⟨(R Z2582 u58 58),Z6660,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3670,(R (R Z7453 u80 80) u98 98),Z3670,Z3670⟩⟩,⟨⟨(R u7 Z725 7),Z5262,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1876,Z5976,Z1876,Z1876⟩,⟨(R u62 Z2790 62),Z6824,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3868,Z7641,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4612 u56 56) u107 107) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5598,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z2161 u58 58),Z6218,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u62 Z3191 62),(R Z7058 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z309 7),(R Z5013 u109 109),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5730 u109 109),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2401,Z6430,Z2401,Z2401⟩,⟨Z3501,(R Z7248 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u12 Z550 12),(R Z5151 u84 84),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5817 u109 109),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u99 Z2642 99),Z6712,(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3733,(R Z7493 u98 98),Z3733,Z3733⟩⟩,⟨⟨Z811,(R (R Z5288 u109 109) u117 117),Z811,Z811⟩,⟨Z1927,Z6016,Z1927,Z1927⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6858 u98 98),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨(R Z4068 u93 93),Z7727,(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4723 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1115,(R Z5642 u127 127),Z1115,Z1115⟩,⟨Z2248,Z6280,Z2248,Z2248⟩,⟨(R u126 Z3302 126),(R Z7097 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z5030 u109 109),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u91 Z1377 91),(R (R Z5750 u56 56) u120 120),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),Z6492,(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3550,(R (R Z7297 u28 28) u80 80),Z3550,Z3550⟩⟩,⟨⟨Z623,(R Z5176 u84 84),Z623,Z623⟩,⟨(R u99 Z1797 99),Z5838,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2674,(R Z6754 u28 28),Z2674,Z2674⟩,⟨Z3778,Z7534,Z3778,Z3778⟩⟩,⟨⟨Z864,(R Z5312 u127 127),Z864,Z864⟩,⟨(R u7 Z1986 7),Z6058,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2951 121),Z6884,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R (R Z4177 u56 56) u84 84) u120 120),(R Z7761 u28 28),(R (R (R Z4177 u56 56) u84 84) u120 120),(R (R (R Z4177 u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z4931,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u7 Z1146 7),(R Z5673 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2280,(R Z6332 u80 80),Z2280,Z2280⟩,⟨Z3352,(R Z7137 u98 98),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z5055 u56 56) u120 120) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1461,(R (R Z5771 u56 56) u120 120),Z1461,Z1461⟩,⟨Z2507,(R Z6560 u28 28),Z2507,Z2507⟩,⟨Z3610,(R (R Z7413 u28 28) u80 80),Z3610,Z3610⟩⟩,⟨⟨Z683,(R (R Z5227 u93 93) u109 109),Z683,Z683⟩,⟨Z1838,(R (R Z5866 u56 56) u120 120),Z1838,Z1838⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6792 u80 80),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3824,(R Z7588 u28 28),Z3824,Z3824⟩⟩,⟨⟨(R Z938 u27 27),(R (R Z5541 u93 93) u127 127),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z2041,Z6114,Z2041,Z2041⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6908,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z4383 u93 93),(R Z7810 u98 98),(R Z4383 u93 93),(R Z4383 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4524 u109 109),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z996 u28 28),(R (R Z5571 u93 93) u127 127),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u57 Z2086 57),(R Z6174 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3117,Z7003,Z3117,Z3117⟩⟩,⟨⟨Z289,Z4991,Z289,Z289⟩,⟨Z1203,(R Z5716 u127 127),Z1203,Z1203⟩,⟨Z2321,Z6392,Z2321,Z2321⟩,⟨Z3443,Z7206,Z3443,Z3443⟩⟩,⟨⟨Z473,(R (R (R Z5124 u56 56) u84 84) u120 120),Z473,Z473⟩,⟨Z1637,(R Z5800 u107 107),Z1637,Z1637⟩,⟨Z2590,Z6674,Z2590,Z2590⟩,⟨Z3692,(R (R Z7466 u80 80) u98 98),Z3692,Z3692⟩⟩,⟨⟨(R u71 Z748 71),(R Z5267 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1893,Z5984,Z1893,Z1893⟩,⟨(R u126 Z2818 126),Z6835,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3876,Z7685,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4635 u109 109) u117 117),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1082,(R Z5608 u107 107),Z1082,Z1082⟩,⟨(R Z2186 u98 98),Z6228,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u126 Z3200 126),(R Z7073 u80 80),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z5017 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5734 u117 117),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2407,Z6442,Z2407,Z2407⟩,⟨Z3509,(R Z7255 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u12 Z557 12),(R (R Z5159 u84 84) u107 107),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u65 Z1704 65),(R Z5821 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u99 Z2647 99),Z6725,(R u99 Z2647 99),(R u99 Z2647 99)⟩,⟨Z3741,Z7499,Z3741,Z3741⟩⟩,⟨⟨(R u1 Z828 1),Z5296,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1937,Z6026,Z1937,Z1937⟩,⟨(R u57 Z2938 57),Z6869,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z4084,(R Z7737 u28 28),Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4904 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1124 u94 94),(R (R Z5650 u56 56) u120 120),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u12 Z2252 12),(R Z6294 u80 80),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3319,Z7107,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5035 u109 109) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u91 Z1384 91),(R Z5754 u107 107),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2463,Z6514,Z2463,Z2463⟩,⟨Z3566,(R (R Z7354 u28 28) u98 98),Z3566,Z3566⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R (R Z5184 u56 56) u84 84) u120 120),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u107 107),(R Z5846 u127 127),(R (R u99 (R Z1816 u67 67) 99) u107 107),(R (R u99 (R Z1816 u67 67) 99) u107 107)⟩,⟨Z2681,Z6763,Z2681,Z2681⟩,⟨Z3784,(R Z7541 u98 98),Z3784,Z3784⟩⟩,⟨⟨(R u26 Z879 26),(R (R (R Z5518 u56 56) u93 93) u120 120),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u7 Z1997 7),Z6084,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2955 121),Z6888,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4199 u93 93),(R Z7766 u28 28),(R Z4199 u93 93),(R Z4199 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4967 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5684 u56 56) u109 109) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6338 u80 80),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3373,(R Z7147 u98 98),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z392 1),(R Z5063 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1471 u30 30),Z5777,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u121 Z2535 121),(R Z6572 u98 98),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3616,(R Z7433 u80 80),Z3616,Z3616⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5239 u109 109),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u99 Z1850 99),(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2731,(R Z6796 u28 28),Z2731,Z2731⟩,⟨Z3835,(R Z7593 u28 28),Z3835,Z3835⟩⟩,⟨⟨(R u91 Z954 91),(R (R Z5547 u93 93) u117 117),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z2055 u56 56),Z6124,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3029 57),(R Z6934 u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R (R Z4391 u93 93) u109 109),Z7835,(R (R Z4391 u93 93) u109 109),(R (R Z4391 u93 93) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4559 u109 109),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1041,(R (R (R Z5578 u56 56) u93 93) u120 120),Z1041,Z1041⟩,⟨(R u121 Z2119 121),Z6184,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3121,(R Z7038 u80 80),Z3121,Z3121⟩⟩,⟨⟨Z293,(R Z5004 u109 109),Z293,Z293⟩,⟨Z1210,(R (R (R Z5722 u56 56) u107 107) u120 120),Z1210,Z1210⟩,⟨(R u62 Z2358 62),Z6406,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3454,Z7213,Z3454,Z3454⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5141 u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1654 u94 94),(R (R Z5806 u107 107) u127 127),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2610 u98 98),Z6684,(R Z2610 u98 98),(R Z2610 u98 98)⟩,⟨Z3708,(R Z7483 u80 80),Z3708,Z3708⟩⟩,⟨⟨(R u12 Z764 12),Z5275,(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R Z1919 u109 109),(R Z5992 u28 28),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2839,(R Z6842 u28 28),Z2839,Z2839⟩,⟨Z3880,(R Z7693 u28 28),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4647 u109 109) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1102 u30 30),(R (R Z5624 u107 107) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2210 u35 35),Z6244,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3228,(R Z7080 u80 80),Z3228,Z3228⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z5021 u107 107) u109 109),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u91 Z1368 91),(R Z5739 u117 117),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2417,Z6460,Z2417,Z2417⟩,⟨Z3524,Z7263,Z3524,Z3524⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R (R Z5165 u84 84) u109 109),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1726,(R Z5826 u109 109),Z1726,Z1726⟩,⟨(R u99 Z2656 99),Z6737,(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3758,Z7517,Z3758,Z3758⟩⟩,⟨⟨(R u65 Z845 65),(R Z5302 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1966,Z6032,Z1966,Z1966⟩,⟨(R u57 Z2943 57),Z6876,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R Z4105 u117 117),(R (R Z7745 u28 28) u98 98),(R Z4105 u117 117),(R Z4105 u117 117)⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),(R (R Z4913 u84 84) u109 109),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1129,(R Z5655 u109 109),Z1129,Z1129⟩,⟨Z2256,(R Z6304 u80 80),Z2256,Z2256⟩,⟨Z3324,(R Z7128 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z341 7),Z5040,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u91 Z1390 91),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2477 u64 64),Z6526,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3589,Z7390,Z3589,Z3589⟩⟩,⟨⟨Z654,(R (R (R Z5189 u84 84) u117 117) u127 127),Z654,Z654⟩,⟨Z1830,(R Z5852 u127 127),Z1830,Z1830⟩,⟨(R Z2691 u56 56),Z6777,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3799,Z7561,Z3799,Z3799⟩⟩,⟨⟨Z909,(R (R Z5528 u93 93) u117 117),Z909,Z909⟩,⟨(R u71 Z2013 71),Z6102,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2959 121),Z6892,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4224 u109 109),Z7787,(R Z4224 u109 109),(R Z4224 u109 109)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4972 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z5695 u56 56) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2294 u76 76),(R Z6348 u80 80),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3382,Z7164,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z421 65),(R Z5067 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1574 u27 27),(R (R Z5785 u117 117) u127 127),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u121 Z2548 121),Z6594,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3632,(R Z7441 u80 80),Z3632,Z3632⟩⟩,⟨⟨(R u7 Z710 7),Z5245,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u99 Z1854 99),Z5958,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2740,Z6804,Z2740,Z2740⟩,⟨Z3858,Z7600,Z3858,Z3858⟩⟩,⟨⟨Z971,(R (R (R Z5551 u93 93) u107 107) u109 109),Z971,Z971⟩,⟨Z2061,(R Z6132 u28 28),Z2061,Z2061⟩,⟨(R u121 (R u91 Z3048 91) 121),Z6957,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩,⟨(R (R Z4408 u93 93) u117 117),Z7843,(R (R Z4408 u93 93) u117 117),(R (R Z4408 u93 93) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4591 u107 107) u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1049,(R (R (R (R Z5585 u56 56) u93 93) u120 120) u127 127),Z1049,Z1049⟩,⟨Z2151,(R Z6196 u28 28),Z2151,Z2151⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7048,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z297,(R (R Z5009 u56 56) u120 120),Z297,Z297⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5726 u109 109),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u62 Z2365 62),Z6416,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3472,Z7237,Z3472,Z3472⟩⟩,⟨⟨(R u91 Z531 91),(R Z5146 u84 84),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1659,(R (R (R Z5813 u107 107) u117 117) u127 127),Z1659,Z1659⟩,⟨Z2620,Z6698,Z2620,Z2620⟩,⟨Z3715,(R Z7488 u80 80),Z3715,Z3715⟩⟩,⟨⟨Z774,(R Z5283 u107 107),Z774,Z774⟩,⟨(R (R Z1923 u109 109) u117 117),Z6008,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R Z2849 u56 56),(R Z6846 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3885,Z7703,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4683 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1108,Z5632,Z1108,Z1108⟩,⟨Z2244,Z6260,Z2244,Z2244⟩,⟨(R Z3232 u64 64),(R Z7085 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u91 Z1373 91),(R (R Z5744 u56 56) u120 120),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),Z6480,(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3545,Z7290,Z3545,Z3545⟩⟩,⟨⟨Z609,(R (R (R Z5171 u84 84) u109 109) u127 127),Z609,Z609⟩,⟨Z1736,(R (R (R Z5834 u109 109) u117 117) u127 127),Z1736,Z1736⟩,⟨Z2666,Z6746,Z2666,Z2666⟩,⟨Z3763,(R Z7526 u28 28),Z3763,Z3763⟩⟩,⟨⟨(R u65 Z853 65),(R Z5308 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1975 u98 98) u110 110),Z6048,(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨(R u57 Z2947 57),Z6880,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4119 u127 127),(R Z7757 u28 28),(R Z4119 u127 127),(R Z4119 u127 127)⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u7 Z1139 7),(R Z5663 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u12 Z2260 12),(R Z6316 u80 80),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3333,(R Z7133 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5048 u56 56) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u91 Z1427 91),(R (R (R Z5765 u56 56) u109 109) u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2502 u80 80) u110 110),(R Z6548 u28 28),(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,⟨Z3595,(R Z7406 u80 80),Z3595,Z3595⟩⟩,⟨⟨(R Z675 u30 30),(R Z5222 u93 93),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1834,(R (R Z5860 u56 56) u120 120),Z1834,Z1834⟩,⟨Z2706,(R (R Z6783 u28 28) u80 80),Z2706,Z2706⟩,⟨Z3806,(R Z7578 u28 28),Z3806,Z3806⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5535 u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6108,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u121 Z2963 121),Z6897,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4251 u127 127),(R Z7803 u98 98),(R Z4251 u127 127),(R Z4251 u127 127)⟩⟩⟩,⟨⟨⟨Z267,(R (R Z4978 u93 93) u127 127),Z267,Z267⟩,⟨(R u71 Z1175 71),(R (R (R Z5706 u56 56) u120 120) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2306,Z6358,Z2306,Z2306⟩,⟨Z3388,(R Z7188 u80 80),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5072 u84 84) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1584 91),(R (R Z5790 u107 107) u109 109),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2573,(R Z6620 u98 98),Z2573,Z2573⟩,⟨Z3658,(R (R Z7449 u28 28) u80 80),Z3658,Z3658⟩⟩,⟨⟨(R u7 Z719 7),(R Z5257 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1864,Z5968,Z1864,Z1864⟩,⟨(R u62 Z2777 62),Z6813,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3862,Z7623,Z3862,Z3862⟩⟩,⟨⟨Z977,(R (R (R Z5558 u93 93) u107 107) u127 127),Z977,Z977⟩,⟨Z2074,Z6150,Z2074,Z2074⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6980,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨Z4432,Z7849,Z4432,Z4432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4469,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z989,(R (R Z5564 u93 93) u109 109),Z989,Z989⟩,⟨(R Z2081 u120 120),Z6164,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3114,(R Z6995 u28 28),Z3114,Z3114⟩⟩,⟨⟨Z286,(R Z4987 u117 117),Z286,Z286⟩,⟨Z1187,(R Z5713 u117 117),Z1187,Z1187⟩,⟨Z2318,Z6384,Z2318,Z2318⟩,⟨Z3437,(R Z7200 u80 80),Z3437,Z3437⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z5118 u84 84) u107 107),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5797 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2584 u58 58),Z6664,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3689,(R Z7457 u80 80),Z3689,Z3689⟩⟩,⟨⟨(R u71 Z742 71),(R Z5264 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1879,Z5978,Z1879,Z1879⟩,⟨(R u62 Z2792 62),Z6828,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3873,(R Z7648 u28 28),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4619 u107 107) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1076,Z5601,Z1076,Z1076⟩,⟨(R Z2162 u58 58),Z6220,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z7068 u80 80),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u7 Z311 7),Z5014,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z5731 u109 109) u127 127),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2402,Z6432,Z2402,Z2402⟩,⟨Z3503,(R (R Z7249 u28 28) u98 98),Z3503,Z3503⟩⟩,⟨⟨(R u12 Z551 12),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5818 u109 109),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2643,Z6713,Z2643,Z2643⟩,⟨Z3735,Z7496,Z3735,Z3735⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5289 u56 56) u109 109) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1928,Z6020,Z1928,Z1928⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6859 u98 98),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨Z4079,Z7729,Z4079,Z4079⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4724 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1118,(R (R Z5644 u56 56) u120 120),Z1118,Z1118⟩,⟨(R u12 Z2249 12),Z6284,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u126 Z3303 126),Z7098,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z334,(R (R Z5032 u109 109) u117 117),Z334,Z334⟩,⟨(R u91 Z1378 91),(R (R (R Z5751 u56 56) u120 120) u127 127),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2454,Z6500,Z2454,Z2454⟩,⟨Z3551,(R Z7302 u80 80),Z3551,Z3551⟩⟩,⟨⟨Z625,(R (R (R Z5180 u56 56) u84 84) u120 120),Z625,Z625⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u107 107),(R (R Z5840 u56 56) u120 120),(R (R u99 (R Z1813 u67 67) 99) u107 107),(R (R u99 (R Z1813 u67 67) 99) u107 107)⟩,⟨Z2675,Z6759,Z2675,Z2675⟩,⟨Z3780,Z7535,Z3780,Z3780⟩⟩,⟨⟨(R u26 Z873 26),(R (R Z5512 u93 93) u107 107),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u7 Z1987 7),Z6060,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2952 121),Z6885,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R (R (R Z4179 u56 56) u84 84) u120 120),(R Z7763 u28 28),(R (R (R Z4179 u56 56) u84 84) u120 120),(R (R (R Z4179 u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R Z4933 u117 117),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1148 7),(R (R (R Z5677 u56 56) u107 107) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2282,(R Z6334 u80 80),Z2282,Z2282⟩,⟨Z3353,Z7140,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z5059 u84 84) u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1464,Z5772,Z1464,Z1464⟩,⟨(R u57 Z2509 57),(R Z6562 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3611,(R Z7418 u80 80),Z3611,Z3611⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R (R Z5231 u93 93) u117 117),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R Z1841 u35 35),(R (R (R Z5867 u56 56) u120 120) u127 127),(R Z1841 u35 35),(R Z1841 u35 35)⟩,⟨Z2722,Z6793,Z2722,Z2722⟩,⟨Z3825,(R (R Z7589 u28 28) u98 98),Z3825,Z3825⟩⟩,⟨⟨Z940,(R (R Z5542 u93 93) u107 107),Z940,Z940⟩,⟨Z2052,Z6116,Z2052,Z2052⟩,⟨(R u57 Z3019 57),Z6920,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R Z4384 u93 93),(R Z7813 u98 98),(R Z4384 u93 93),(R Z4384 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4528,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1023,(R (R (R Z5574 u56 56) u93 93) u120 120),Z1023,Z1023⟩,⟨(R u57 Z2089 57),(R Z6176 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3118,Z7005,Z3118,Z3118⟩⟩,⟨⟨Z290,(R Z4994 u109 109),Z290,Z290⟩,⟨(R Z1205 u56 56),(R (R Z5717 u107 107) u109 109),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u62 Z2351 62),Z6394,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3446,Z7210,Z3446,Z3446⟩⟩,⟨⟨Z484,(R (R (R Z5135 u56 56) u84 84) u120 120),Z484,Z484⟩,⟨Z1639,(R (R Z5801 u107 107) u127 127),Z1639,Z1639⟩,⟨Z2599,Z6678,Z2599,Z2599⟩,⟨Z3694,(R Z7474 u80 80),Z3694,Z3694⟩⟩,⟨⟨(R u71 Z749 71),Z5271,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1894,Z5986,Z1894,Z1894⟩,⟨(R (R Z2821 u117 117) u120 120),Z6837,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3877,(R (R Z7689 u28 28) u98 98),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4636 u109 109) u117 117),Z35,Z35⟩,⟨Z1088,(R (R Z5614 u56 56) u120 120),Z1088,Z1088⟩,⟨(R (R Z2187 u98 98) u110 110),Z6232,(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,⟨(R u126 Z3201 126),(R Z7076 u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z5018 u56 56) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5735 u56 56) u120 120),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2412,Z6448,Z2412,Z2412⟩,⟨Z3512,(R Z7256 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u12 Z559 12),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1718,(R (R Z5822 u109 109) u127 127),Z1718,Z1718⟩,⟨(R u99 Z2649 99),Z6726,(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3742,Z7510,Z3742,Z3742⟩⟩,⟨⟨(R u1 Z830 1),(R Z5299 u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1940,Z6028,Z1940,Z1940⟩,⟨(R u57 Z2939 57),Z6872,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4088 u107 107),(R (R Z7742 u28 28) u98 98),(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4907 u84 84) u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1126 u94 94),(R (R (R Z5651 u56 56) u120 120) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2253,(R Z6296 u80 80),Z2253,Z2253⟩,⟨Z3320,Z7112,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z338 7),Z5036,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u91 Z1386 91),(R Z5755 u107 107),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2465,Z6516,Z2465,Z2465⟩,⟨Z3568,(R Z7357 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z5186 u84 84) u127 127),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u107 107),(R (R (R Z5847 u56 56) u117 117) u120 120),(R (R u99 (R Z1817 u67 67) 99) u107 107),(R (R u99 (R Z1817 u67 67) 99) u107 107)⟩,⟨Z2682,(R Z6769 u28 28),Z2682,Z2682⟩,⟨Z3786,(R Z7544 u98 98),Z3786,Z3786⟩⟩,⟨⟨(R u26 Z882 26),(R Z5519 u93 93),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u71 Z2007 71),Z6092,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2956 121),Z6889,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4215,(R Z7768 u28 28),Z4215,Z4215⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4968 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z5686 u109 109) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6340 u80 80),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3375,(R Z7150 u98 98),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5064 u84 84) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1472 u30 30),(R (R Z5780 u56 56) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 Z2541 121),Z6580,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3618,(R Z7435 u80 80),Z3618,Z3618⟩⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z5241,(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R u99 Z1851 99),(R (R (R Z5872 u56 56) u120 120) u127 127),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2732,Z6801,Z2732,Z2732⟩,⟨Z3837,(R Z7594 u28 28),Z3837,Z3837⟩⟩,⟨⟨(R u91 Z958 91),(R (R (R Z5548 u56 56) u93 93) u120 120),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z2056 u56 56),Z6126,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z3030 57),(R (R Z6936 u28 28) u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R (R Z4392 u93 93) u109 109),Z7840,(R (R Z4392 u93 93) u109 109),(R (R Z4392 u93 93) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4564,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1044,(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),Z1044,Z1044⟩,⟨Z2136,Z6188,Z2136,Z2136⟩,⟨Z3123,Z7039,Z3123,Z3123⟩⟩,⟨⟨Z294,Z5005,Z294,Z294⟩,⟨Z1222,(R Z5723 u107 107),Z1222,Z1222⟩,⟨(R u62 Z2360 62),Z6408,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3456,(R Z7217 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5142 u84 84),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R (R Z5808 u56 56) u107 107) u120 120),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R Z2611 u98 98),Z6688,(R Z2611 u98 98),(R Z2611 u98 98)⟩,⟨Z3710,(R Z7485 u80 80),Z3710,Z3710⟩⟩,⟨⟨(R u12 Z769 12),(R Z5278 u107 107),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨(R Z1920 u117 117),Z5996,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2842,(R Z6843 u28 28),Z2842,Z2842⟩,⟨Z3881,(R Z7695 u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4648 u109 109) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1103,(R Z5625 u109 109),Z1103,Z1103⟩,⟨Z2212,Z6248,Z2212,Z2212⟩,⟨Z3229,(R Z7081 u80 80),Z3229,Z3229⟩⟩,⟨⟨(R u71 Z322 71),(R Z5022 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u91 Z1369 91),(R (R Z5740 u56 56) u120 120),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2418,(R Z6464 u98 98),Z2418,Z2418⟩,⟨Z3528,(R Z7270 u98 98),Z3528,Z3528⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R (R Z5166 u84 84) u109 109),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1729,(R (R (R Z5829 u56 56) u109 109) u120 120),Z1729,Z1729⟩,⟨(R u99 Z2658 99),(R Z6738 u28 28),(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3759,Z7518,Z3759,Z3759⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5304 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1971 u98 98) u110 110),Z6036,(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,⟨(R u57 Z2944 57),Z6877,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨(R (R Z4109 u56 56) u120 120),(R (R Z7746 u28 28) u98 98),(R (R Z4109 u56 56) u120 120),(R (R Z4109 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z4914 u84 84),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R u7 Z1132 7),Z5656,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u12 Z2257 12),(R Z6308 u80 80),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3325,(R (R Z7129 u28 28) u98 98),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z342 7),(R Z5041 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u91 Z1391 91),(R Z5759 u107 107),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2478 u64 64),Z6528,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3591,(R Z7398 u80 80),Z3591,Z3591⟩⟩,⟨⟨Z656,(R (R (R Z5190 u56 56) u84 84) u120 120),Z656,Z656⟩,⟨Z1831,(R (R Z5854 u56 56) u120 120),Z1831,Z1831⟩,⟨Z2694,(R Z6779 u80 80),Z2694,Z2694⟩,⟨Z3800,Z7564,Z3800,Z3800⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5529 u56 56) u93 93) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6104,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z2960 121),(R Z6893 u98 98),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R Z4241 u56 56) u120 120),Z7789,(R (R Z4241 u56 56) u120 120),(R (R Z4241 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4974 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1171 71),(R (R Z5699 u56 56) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2297,Z6350,Z2297,Z2297⟩,⟨Z3384,Z7165,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5069 u84 84) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1577,(R (R Z5786 u56 56) u120 120),Z1577,Z1577⟩,⟨(R Z2556 u117 117),Z6596,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3633,(R (R Z7444 u28 28) u80 80),Z3633,Z3633⟩⟩,⟨⟨(R u7 Z713 7),(R Z5246 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1861,Z5960,Z1861,Z1861⟩,⟨Z2744,Z6805,Z2744,Z2744⟩,⟨Z3859,Z7601,Z3859,Z3859⟩⟩,⟨⟨Z973,(R (R Z5552 u93 93) u107 107),Z973,Z973⟩,⟨Z2067,Z6136,Z2067,Z2067⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z6961 u28 28),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩,⟨(R (R (R Z4411 u56 56) u93 93) u120 120),Z7844,(R (R (R Z4411 u56 56) u93 93) u120 120),(R (R (R Z4411 u56 56) u93 93) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4596 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1072 u117 117),Z5588,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z2157 u58 58),Z6200,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7049,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z298,Z5010,Z298,Z298⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5727 u109 109),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u62 Z2367 62),(R Z6418 u98 98),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3473,Z7239,Z3473,Z3473⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R (R Z5148 u84 84) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨(R u1 Z1666 1),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2626,Z6700,Z2626,Z2626⟩,⟨Z3716,Z7490,Z3716,Z3716⟩⟩,⟨⟨(R u12 Z775 12),(R (R Z5284 u107 107) u127 127),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1924,Z6010,Z1924,Z1924⟩,⟨(R Z2850 u56 56),(R Z6847 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3886,(R Z7708 u98 98),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4699 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1109,(R (R Z5635 u56 56) u120 120),Z1109,Z1109⟩,⟨Z2245,(R Z6264 u98 98),Z2245,Z2245⟩,⟨(R Z3233 u64 64),Z7086,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z5027 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u91 Z1374 91),(R (R (R Z5747 u56 56) u117 117) u120 120),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),Z6484,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3546,Z7291,Z3546,Z3546⟩⟩,⟨⟨Z615,(R Z5172 u84 84),Z615,Z615⟩,⟨Z1738,(R (R (R Z5835 u56 56) u109 109) u120 120),Z1738,Z1738⟩,⟨Z2668,(R Z6749 u80 80),Z2668,Z2668⟩,⟨Z3764,(R Z7527 u28 28),Z3764,Z3764⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5309 u117 117) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1976 u98 98) u110 110),Z6050,(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,⟨(R (R u57 Z2948 57) u58 58),Z6881,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,⟨(R Z4121 u84 84),(R Z7758 u28 28),(R Z4121 u84 84),(R Z4121 u84 84)⟩⟩⟩,⟨⟨⟨Z164,(R Z4919 u84 84),Z164,Z164⟩,⟨(R u7 Z1141 7),Z5665,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u12 Z2261 12),(R (R Z6320 u80 80) u98 98),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3337,(R Z7134 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5051 u56 56) u117 117) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5766 u109 109),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2503 u80 80) u110 110),(R Z6552 u28 28),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3596,(R Z7407 u80 80),Z3596,Z3596⟩⟩,⟨⟨(R Z676 u30 30),(R Z5223 u93 93),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1835,(R (R (R Z5861 u56 56) u120 120) u127 127),Z1835,Z1835⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6788 u80 80),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3809,Z7583,Z3809,Z3809⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5538 u93 93) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z6110 u80 80),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u121 Z2964 121),Z6898,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4372 u93 93),(R Z7806 u98 98),(R Z4372 u93 93),(R Z4372 u93 93)⟩⟩⟩,⟨⟨⟨Z268,Z4980,Z268,Z268⟩,⟨Z1177,(R Z5709 u109 109),Z1177,Z1177⟩,⟨Z2308,Z6360,Z2308,Z2308⟩,⟨Z3390,(R Z7191 u80 80),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5107 u84 84) u93 93) u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1585 91),(R (R (R Z5792 u107 107) u109 109) u117 117),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2576,(R Z6622 u98 98),Z2576,Z2576⟩,⟨Z3661,(R (R Z7450 u28 28) u80 80),Z3661,Z3661⟩⟩,⟨⟨(R u7 Z720 7),Z5258,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1870 u98 98),(R Z5970 u80 80),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u62 Z2780 62),Z6814,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3863,Z7625,Z3863,Z3863⟩⟩,⟨⟨Z980,(R (R Z5559 u93 93) u109 109),Z980,Z980⟩,⟨(R Z2077 u120 120),Z6152,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6982 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨(R Z4436 u107 107),Z7852,(R Z4436 u107 107),(R Z4436 u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4519 u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z992 u28 28),(R (R (R Z5565 u93 93) u109 109) u127 127),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z2082 u120 120),Z6168,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3115,(R Z6996 u28 28),Z3115,Z3115⟩⟩,⟨⟨Z287,(R (R Z4988 u56 56) u120 120),Z287,Z287⟩,⟨Z1193,(R (R Z5714 u56 56) u120 120),Z1193,Z1193⟩,⟨Z2319,Z6386,Z2319,Z2319⟩,⟨Z3439,(R Z7201 u80 80),Z3439,Z3439⟩⟩,⟨⟨(R u26 (R u12 Z456 12) 26),(R (R Z5119 u84 84) u109 109),(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5798 u107 107) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2585 u58 58),Z6668,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3690,(R Z7459 u80 80),Z3690,Z3690⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5265 u56 56) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1885,Z5980,Z1885,Z1885⟩,⟨(R u126 Z2815 126),(R Z6829 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3874,(R Z7650 u28 28),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4624 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1077,(R (R Z5605 u56 56) u120 120),Z1077,Z1077⟩,⟨Z2166,Z6224,Z2166,Z2166⟩,⟨(R u126 Z3195 126),(R Z7070 u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z314 7),Z5015,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5732,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2403,Z6436,Z2403,Z2403⟩,⟨Z3505,(R Z7252 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u12 Z553 12),(R Z5155 u84 84),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R Z5819 u109 109) u117 117),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u99 Z2645 99),(R Z6721 u28 28),(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3737,Z7497,Z3737,Z3737⟩⟩,⟨⟨(R u1 Z817 1),Z5292,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1929,Z6022,Z1929,Z1929⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6860 u98 98),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨Z4081,Z7732,Z4081,Z4081⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4727 u56 56) u120 120) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1121,(R (R (R Z5647 u56 56) u117 117) u120 120),Z1121,Z1121⟩,⟨Z2250,Z6288,Z2250,Z2250⟩,⟨(R u126 Z3306 126),Z7102,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5033 u56 56) u109 109) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u91 Z1379 91),(R Z5752 u127 127),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2459,(R Z6502 u98 98),Z2459,Z2459⟩,⟨Z3563,(R Z7322 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R Z646 u93 93),(R Z5181 u84 84),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5841,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2676,Z6760,Z2676,Z2676⟩,⟨Z3782,Z7536,Z3782,Z3782⟩⟩,⟨⟨(R u26 Z875 26),(R (R Z5513 u93 93) u109 109),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u7 Z1992 7),Z6068,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2953 121),(R Z6886 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R (R (R Z4180 u56 56) u84 84) u120 120),(R Z7764 u28 28),(R (R (R Z4180 u56 56) u84 84) u120 120),(R (R (R Z4180 u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R Z4936 u127 127),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1149 7),(R Z5678 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2285,(R Z6335 u80 80),Z2285,Z2285⟩,⟨Z3357,Z7141,Z3357,Z3357⟩⟩,⟨⟨(R Z386 u80 80),(R Z5060 u84 84),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R Z1469 u30 30),(R Z5773 u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u57 Z2512 57),(R Z6564 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3613,(R Z7421 u80 80),Z3613,Z3613⟩⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z5232 u56 56) u93 93) u120 120),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1844,(R Z5868 u127 127),Z1844,Z1844⟩,⟨Z2723,Z6794,Z2723,Z2723⟩,⟨Z3830,(R Z7591 u28 28),Z3830,Z3830⟩⟩,⟨⟨(R Z942 u27 27),(R (R Z5543 u93 93) u109 109),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z2053 u56 56),Z6118,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3020 57),(R Z6922 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R (R Z4387 u93 93) u107 107),(R Z7815 u98 98),(R (R Z4387 u93 93) u107 107),(R (R Z4387 u93 93) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4543 u56 56) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1032,(R Z5575 u93 93),Z1032,Z1032⟩,⟨(R u57 Z2095 57),Z6178,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3119,Z7007,Z3119,Z3119⟩⟩,⟨⟨Z291,(R (R Z4999 u56 56) u120 120),Z291,Z291⟩,⟨(R Z1206 u56 56),(R Z5718 u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u62 Z2354 62),Z6400,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3447,Z7211,Z3447,Z3447⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z5139 u84 84) u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1650,(R (R (R Z5804 u56 56) u107 107) u120 120),Z1650,Z1650⟩,⟨(R Z2607 u98 98),Z6680,(R Z2607 u98 98),(R Z2607 u98 98)⟩,⟨Z3696,(R Z7480 u80 80),Z3696,Z3696⟩⟩,⟨⟨(R u71 Z751 71),(R Z5273 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1895,Z5988,Z1895,Z1895⟩,⟨Z2825,Z6838,Z2825,Z2825⟩,⟨Z3878,(R Z7691 u28 28),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4637 u56 56) u109 109) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1098 u30 30),(R Z5616 u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z2188 u98 98) u110 110),(R Z6236 u80 80),(R (R Z2188 u98 98) u110 110),(R (R Z2188 u98 98) u110 110)⟩,⟨(R u126 Z3204 126),(R Z7077 u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z318 71),Z5019,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5736,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2413,Z6452,Z2413,Z2413⟩,⟨Z3519,Z7260,Z3519,Z3519⟩⟩,⟨⟨(R u12 Z561 12),(R (R Z5163 u84 84) u107 107),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1723,(R (R Z5824 u109 109) u117 117),Z1723,Z1723⟩,⟨(R u99 Z2651 99),Z6731,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3754,(R Z7512 u28 28),Z3754,Z3754⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5300 u56 56) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1954,Z6030,Z1954,Z1954⟩,⟨(R u57 Z2940 57),Z6874,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4091 u109 109),(R (R Z7743 u28 28) u98 98),(R Z4091 u109 109),(R Z4091 u109 109)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4910 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1127 u94 94),(R Z5652 u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2254,(R Z6298 u80 80),Z2254,Z2254⟩,⟨Z3321,Z7119,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z339 7),(R Z5038 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u91 Z1388 91),(R Z5756 u107 107),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2472,Z6518,Z2472,Z2472⟩,⟨Z3569,(R Z7372 u98 98),Z3569,Z3569⟩⟩,⟨⟨Z652,(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),Z652,Z652⟩,⟨Z1818,(R (R Z5850 u56 56) u120 120),Z1818,Z1818⟩,⟨Z2686,(R Z6771 u98 98),Z2686,Z2686⟩,⟨Z3789,Z7557,Z3789,Z3789⟩⟩,⟨⟨(R u26 Z884 26),(R (R Z5520 u93 93) u127 127),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6094,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u121 Z2957 121),Z6890,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4219 u107 107),(R Z7772 u98 98),(R Z4219 u107 107),(R Z4219 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4969 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z5690 u56 56) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6342 u80 80),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3378,Z7158,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5065 u84 84) u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1553,(R (R (R Z5783 u56 56) u117 117) u120 120),Z1553,Z1553⟩,⟨(R u121 Z2542 121),Z6584,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3619,(R Z7439 u80 80),Z3619,Z3619⟩⟩,⟨⟨Z705,(R Z5243 u117 117),Z705,Z705⟩,⟨(R u99 Z1852 99),Z5954,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨Z2735,Z6802,Z2735,Z2735⟩,⟨Z3841,(R Z7595 u28 28),Z3841,Z3841⟩⟩,⟨⟨(R u91 Z961 91),(R Z5549 u93 93),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z2057,Z6128,Z2057,Z2057⟩,⟨(R u57 Z3032 57),(R Z6940 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R Z4396 u93 93),Z7841,(R Z4396 u93 93),(R Z4396 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4579 u56 56) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1046,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1046,Z1046⟩,⟨Z2143,Z6192,Z2143,Z2143⟩,⟨Z3124,(R Z7043 u28 28),Z3124,Z3124⟩⟩,⟨⟨Z295,Z5007,Z295,Z295⟩,⟨(R Z1229 u84 84),(R (R Z5724 u107 107) u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u62 Z2362 62),(R Z6410 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3458,Z7218,Z3458,Z3458⟩⟩,⟨⟨Z493,(R (R Z5144 u84 84) u117 117),Z493,Z493⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R Z5810 u107 107) u127 127),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R Z2612 u98 98),Z6690,(R Z2612 u98 98),(R Z2612 u98 98)⟩,⟨Z3712,(R Z7486 u80 80),Z3712,Z3712⟩⟩,⟨⟨(R u12 Z770 12),(R Z5280 u107 107),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5998 u98 98),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R Z2847 u56 56),(R Z6844 u28 28),(R Z2847 u56 56),(R Z2847 u56 56)⟩,⟨Z3882,(R Z7696 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4663 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1105,(R (R (R Z5629 u56 56) u109 109) u120 120),Z1105,Z1105⟩,⟨Z2242,Z6252,Z2242,Z2242⟩,⟨Z3230,Z7083,Z3230,Z3230⟩⟩,⟨⟨(R u71 Z324 71),(R Z5023 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u91 Z1370 91),Z5741,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2423,Z6472,Z2423,Z2423⟩,⟨Z3530,Z7285,Z3530,Z3530⟩⟩,⟨⟨Z599,(R (R (R Z5168 u84 84) u109 109) u117 117),Z599,Z599⟩,⟨Z1734,(R (R (R (R Z5832 u56 56) u109 109) u117 117) u120 120),Z1734,Z1734⟩,⟨(R u99 Z2659 99),Z6743,(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3760,Z7520,Z3760,Z3760⟩⟩,⟨⟨(R u65 Z849 65),(R Z5306 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1972 u98 98) u110 110),Z6040,(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨(R u57 Z2945 57),Z6878,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R Z4111 u56 56) u120 120),(R Z7754 u28 28),(R (R Z4111 u56 56) u120 120),(R (R Z4111 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4915 u84 84),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u7 Z1135 7),Z5657,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u12 Z2258 12),(R (R Z6310 u28 28) u80 80),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3326,(R Z7131 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z343 7),(R Z5043 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u91 Z1392 91),(R Z5761 u109 109),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2480 u64 64),Z6532,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3593,(R (R Z7401 u28 28) u80 80),Z3593,Z3593⟩⟩,⟨⟨Z657,(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),Z657,Z657⟩,⟨Z1832,(R (R (R Z5857 u56 56) u117 117) u120 120),Z1832,Z1832⟩,⟨Z2695,(R Z6780 u80 80),Z2695,Z2695⟩,⟨Z3803,Z7566,Z3803,Z3803⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5532 u93 93),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2018 71),Z6106,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2961 121),Z6895,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z4243 u56 56) u120 120),Z7792,(R (R Z4243 u56 56) u120 120),(R (R Z4243 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4975 u93 93) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5702 u56 56) u117 117) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2299,Z6352,Z2299,Z2299⟩,⟨Z3385,Z7166,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1578 u27 27),(R (R (R Z5787 u56 56) u120 120) u127 127),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2560,Z6600,Z2560,Z2560⟩,⟨Z3635,(R (R (R Z7445 u28 28) u80 80) u98 98),Z3635,Z3635⟩⟩,⟨⟨(R u7 Z714 7),(R Z5249 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1862,Z5962,Z1862,Z1862⟩,⟨Z2745,Z6807,Z2745,Z2745⟩,⟨Z3860,Z7602,Z3860,Z3860⟩⟩,⟨⟨Z974,(R (R (R (R Z5556 u56 56) u93 93) u107 107) u120 120),Z974,Z974⟩,⟨Z2069,(R Z6138 u98 98),Z2069,Z2069⟩,⟨Z3071,Z6965,Z3071,Z3071⟩,⟨(R (R (R Z4412 u56 56) u93 93) u120 120),Z7846,(R (R (R Z4412 u56 56) u93 93) u120 120),(R (R (R Z4412 u56 56) u93 93) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4607 u107 107) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5589 u107 107),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z2159 u58 58),Z6212,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7051,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z304 7),(R Z5011 u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5728 u109 109) u117 117),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u62 Z2368 62),(R Z6420 u98 98),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3498,Z7243,Z3498,Z3498⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z5149 u84 84) u109 109),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u1 Z1677 1),(R (R (R (R Z5815 u56 56) u107 107) u120 120) u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2631,Z6708,Z2631,Z2631⟩,⟨Z3719,(R Z7491 u28 28),Z3719,Z3719⟩⟩,⟨⟨(R u12 Z777 12),(R Z5285 u109 109),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1925,Z6012,Z1925,Z1925⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6852,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z4055,Z7723,Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1112,(R Z5637 u127 127),Z1112,Z1112⟩,⟨(R u12 Z2246 12),Z6272,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z3234 u64 64),Z7090,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z5028 u107 107) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 Z1375 91),(R Z5748 u117 117),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6486,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3547,(R Z7293 u80 80),Z3547,Z3547⟩⟩,⟨⟨Z620,(R Z5173 u84 84),Z620,Z620⟩,⟨(R u99 Z1792 99),(R (R (R (R Z5836 u56 56) u109 109) u120 120) u127 127),(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨Z2669,Z6750,Z2669,Z2669⟩,⟨Z3775,(R Z7529 u28 28),Z3775,Z3775⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5310 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1977,Z6052,Z1977,Z1977⟩,⟨(R u121 Z2949 121),Z6882,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4123 u84 84),(R Z7759 u28 28),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z4926,(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1143 7),(R (R Z5669 u56 56) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u12 Z2262 12),(R Z6328 u80 80),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3341,(R Z7135 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z5053 u117 117) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1458,Z5768,Z1458,Z1458⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z6555 u28 28),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3608,(R Z7408 u80 80),Z3608,Z3608⟩⟩,⟨⟨(R Z677 u30 30),(R Z5224 u93 93),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1836,(R Z5862 u127 127),Z1836,Z1836⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6789 u80 80),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3818,Z7584,Z3818,Z3818⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5539 u56 56) u93 93) u120 120),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2023 71),(R Z6111 u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6899,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4375 u93 93),(R Z7808 u98 98),(R Z4375 u93 93),(R Z4375 u93 93)⟩⟩⟩,⟨⟨⟨Z269,Z4981,Z269,Z269⟩,⟨Z1182,Z5710,Z1182,Z1182⟩,⟨Z2310,(R Z6364 u28 28),Z2310,Z2310⟩,⟨Z3425,(R (R Z7192 u28 28) u80 80),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R (R (R Z5793 u56 56) u107 107) u109 109) u120 120),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2579,(R Z6628 u98 98),Z2579,Z2579⟩,⟨Z3663,(R (R Z7451 u28 28) u80 80),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z722 7),(R Z5260 u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1871,(R Z5972 u80 80),Z1871,Z1871⟩,⟨(R u62 Z2781 62),Z6815,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3864,Z7630,Z3864,Z3864⟩⟩,⟨⟨Z982,(R (R Z5560 u93 93) u109 109),Z982,Z982⟩,⟨Z2078,Z6154,Z2078,Z2078⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6986,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,(R (R Z4459 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4523 u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z994 u28 28),(R (R (R Z5569 u56 56) u93 93) u120 120),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z2083,Z6172,Z2083,Z2083⟩,⟨Z3116,(R Z6999 u28 28),Z3116,Z3116⟩⟩,⟨⟨Z288,(R Z4990 u127 127),Z288,Z288⟩,⟨Z1199,Z5715,Z1199,Z1199⟩,⟨Z2320,Z6388,Z2320,Z2320⟩,⟨Z3441,(R Z7205 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u26 Z459 26),(R Z5121 u84 84),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5799 u56 56) u107 107) u120 120),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2586 u58 58),Z6672,(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3691,(R (R Z7465 u80 80) u98 98),Z3691,Z3691⟩⟩,⟨⟨(R u71 Z746 71),Z5266,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1888,Z5982,Z1888,Z1888⟩,⟨(R u126 Z2816 126),Z6834,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3875,Z7674,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4627 u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1079,(R Z5607 u127 127),Z1079,Z1079⟩,⟨(R (R Z2183 u98 98) u110 110),Z6226,(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩,⟨(R u126 Z3197 126),(R (R Z7072 u28 28) u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z315 7),Z5016,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5733,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2404,Z6440,Z2404,Z2404⟩,⟨Z3506,(R Z7254 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u12 Z555 12),(R (R Z5158 u84 84) u107 107),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u65 Z1703 65),(R (R (R Z5820 u56 56) u109 109) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2646,(R Z6723 u98 98),Z2646,Z2646⟩,⟨Z3739,Z7498,Z3739,Z3739⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5295 u56 56) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1931,Z6024,Z1931,Z1931⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6861 u98 98),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z4083,(R Z7736 u28 28),Z4083,Z4083⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R (R Z4728 u56 56) u120 120) u127 127),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R Z1123 u94 94),(R (R Z5649 u117 117) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u12 Z2251 12),Z6292,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3318,Z7103,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z336 7),(R Z5034 u109 109),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u91 Z1381 91),(R (R Z5753 u107 107) u109 109),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2461,Z6512,Z2461,Z2461⟩,⟨Z3564,Z7337,Z3564,Z3564⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z5182 u84 84) u127 127),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R (R u99 (R Z1815 u67 67) 99) u107 107),(R (R Z5844 u56 56) u120 120),(R (R u99 (R Z1815 u67 67) 99) u107 107),(R (R u99 (R Z1815 u67 67) 99) u107 107)⟩,⟨Z2680,Z6762,Z2680,Z2680⟩,⟨Z3783,Z7537,Z3783,Z3783⟩⟩,⟨⟨Z877,(R (R Z5517 u93 93) u117 117),Z877,Z877⟩,⟨(R u7 Z1993 7),Z6080,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2954 121),Z6887,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4184 u84 84),(R Z7765 u28 28),(R Z4184 u84 84),(R Z4184 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4966 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z5683 u109 109) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2289 u107 107),(R Z6336 u80 80),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3372,Z7143,Z3372,Z3372⟩⟩,⟨⟨Z387,(R Z5062 u84 84),Z387,Z387⟩,⟨(R Z1470 u30 30),(R (R Z5776 u56 56) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 Z2518 57),(R Z6568 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3615,(R Z7428 u80 80),Z3615,Z3615⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R Z5233 u93 93),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R u99 Z1849 99),(R (R (R Z5869 u56 56) u117 117) u120 120),(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨Z2729,Z6795,Z2729,Z2729⟩,⟨Z3833,(R Z7592 u28 28),Z3833,Z3833⟩⟩,⟨⟨(R Z943 u27 27),(R Z5546 u93 93),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z2054 u56 56),Z6120,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z3021 57),Z6926,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R (R Z4388 u93 93) u107 107),(R Z7817 u98 98),(R (R Z4388 u93 93) u107 107),(R (R Z4388 u93 93) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4548,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1038,(R (R Z5576 u93 93) u127 127),Z1038,Z1038⟩,⟨(R u121 Z2117 121),Z6180,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3120,(R Z7012 u98 98),Z3120,Z3120⟩⟩,⟨⟨Z292,(R Z5003 u107 107),Z292,Z292⟩,⟨(R Z1207 u56 56),(R (R Z5721 u107 107) u117 117),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u62 Z2356 62),Z6404,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3451,Z7212,Z3451,Z3451⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z5140 u84 84) u109 109),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5805 u107 107),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2608,Z6682,Z2608,Z2608⟩,⟨Z3707,(R Z7481 u80 80),Z3707,Z3707⟩⟩,⟨⟨(R u12 Z759 12),(R (R Z5274 u56 56) u120 120),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1897,(R Z5990 u28 28),Z1897,Z1897⟩,⟨Z2836,(R (R Z6840 u28 28) u98 98),Z2836,Z2836⟩,⟨Z3879,(R Z7692 u28 28),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4639 u56 56) u109 109) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1101 u30 30),(R (R (R Z5622 u56 56) u107 107) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2196,Z6240,Z2196,Z2196⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z7078 u80 80),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z5020 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5737 u127 127),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2415,(R Z6456 u28 28),Z2415,Z2415⟩,⟨Z3521,Z7261,Z3521,Z3521⟩⟩,⟨⟨(R u12 Z564 12),(R (R (R Z5164 u84 84) u107 107) u127 127),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1724,(R (R (R Z5825 u56 56) u109 109) u120 120),Z1724,Z1724⟩,⟨(R u99 Z2655 99),(R Z6733 u80 80),(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3756,(R Z7514 u98 98),Z3756,Z3756⟩⟩,⟨⟨(R u65 Z843 65),Z5301,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1960,Z6031,Z1960,Z1960⟩,⟨(R u57 Z2941 57),Z6875,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4092 u109 109),(R (R Z7744 u28 28) u98 98),(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4912 u84 84) u107 107),Z141,Z141⟩,⟨(R Z1128 u94 94),Z5653,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u12 Z2255 12),(R Z6300 u80 80),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3322,Z7123,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z5039 u56 56) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u91 Z1389 91),(R (R Z5757 u107 107) u117 117),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2475 u64 64),Z6524,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3570,(R Z7375 u98 98),Z3570,Z3570⟩⟩,⟨⟨Z653,(R (R Z5188 u84 84) u117 117),Z653,Z653⟩,⟨Z1829,(R (R (R Z5851 u56 56) u120 120) u127 127),Z1829,Z1829⟩,⟨(R Z2689 u56 56),Z6774,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3791,Z7559,Z3791,Z3791⟩⟩,⟨⟨Z897,(R (R Z5524 u93 93) u109 109),Z897,Z897⟩,⟨(R u71 Z2012 71),Z6100,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2958 121),(R Z6891 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4223 u109 109),(R Z7774 u98 98),(R Z4223 u109 109),(R Z4223 u109 109)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4971 u93 93) u109 109),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1167 71),Z5691,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6344 u80 80),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3380,Z7163,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z418 65),(R Z5066 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1557,(R Z5784 u117 117),Z1557,Z1557⟩,⟨(R u121 Z2547 121),Z6592,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3620,(R Z7440 u80 80),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5244 u56 56) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u99 Z1853 99),Z5956,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2738,Z6803,Z2738,Z2738⟩,⟨Z3854,(R Z7596 u28 28),Z3854,Z3854⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z5550 u93 93) u127 127),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z2058,(R Z6130 u28 28),Z2058,Z2058⟩,⟨(R u121 Z3046 121),Z6953,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R (R Z4405 u93 93) u117 117),Z7842,(R (R Z4405 u93 93) u117 117),(R (R Z4405 u93 93) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4589 u107 107) u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1047,(R (R (R Z5584 u56 56) u93 93) u120 120),Z1047,Z1047⟩,⟨Z2147,(R Z6194 u28 28),Z2147,Z2147⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7044,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z296,(R Z5008 u117 117),Z296,Z296⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5725 u109 109),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u62 Z2364 62),(R Z6412 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3469,Z7225,Z3469,Z3469⟩⟩,⟨⟨(R Z519 u27 27),(R (R (R Z5145 u56 56) u84 84) u120 120),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R (R Z1658 u80 80) u94 94),(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2613,Z6694,Z2613,Z2613⟩,⟨Z3713,(R Z7487 u80 80),Z3713,Z3713⟩⟩,⟨⟨(R u12 Z771 12),(R (R (R Z5282 u56 56) u107 107) u120 120),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z6000 u98 98),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R Z2848 u56 56),(R Z6845 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3883,Z7701,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4665,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1106,(R (R Z5631 u109 109) u127 127),Z1106,Z1106⟩,⟨Z2243,(R Z6256 u28 28),Z2243,Z2243⟩,⟨Z3231,Z7084,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z5025 u107 107) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u91 Z1372 91),(R Z5742 u127 127),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2425,Z6476,Z2425,Z2425⟩,⟨Z3531,Z7289,Z3531,Z3531⟩⟩,⟨⟨Z606,(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120),Z606,Z606⟩,⟨Z1735,(R (R Z5833 u109 109) u117 117),Z1735,Z1735⟩,⟨Z2661,Z6744,Z2661,Z2661⟩,⟨Z3762,Z7521,Z3762,Z3762⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1974 u110 110),(R Z6044 u80 80),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2946 57),Z6879,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z4112 u56 56) u120 120),(R Z7755 u28 28),(R (R Z4112 u56 56) u120 120),(R (R Z4112 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨Z160,(R Z4916 u84 84),Z160,Z160⟩,⟨(R u7 Z1137 7),(R (R Z5660 u56 56) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2259,(R (R Z6312 u28 28) u80 80),Z2259,Z2259⟩,⟨Z3328,(R Z7132 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z5044 u56 56) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 Z1393 91),(R Z5762 u109 109),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2501 u110 110),(R Z6536 u28 28),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3594,(R Z7405 u80 80),Z3594,Z3594⟩⟩,⟨⟨Z663,(R (R Z5192 u84 84) u127 127),Z663,Z663⟩,⟨Z1833,(R Z5858 u117 117),Z1833,Z1833⟩,⟨Z2700,(R Z6782 u80 80),Z2700,Z2700⟩,⟨Z3805,(R Z7568 u28 28),Z3805,Z3805⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5534 u93 93) u109 109),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2019 71),Z6107,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2962 121),Z6896,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4248,Z7794,Z4248,Z4248⟩⟩⟩,⟨⟨⟨Z247,(R (R (R Z4976 u56 56) u93 93) u120 120),Z247,Z247⟩,⟨(R u71 Z1174 71),(R (R Z5705 u56 56) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2304,Z6356,Z2304,Z2304⟩,⟨Z3386,Z7169,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z427 65),(R Z5071 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1579 u27 27),(R (R Z5789 u107 107) u109 109),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2572,(R Z6614 u98 98),Z2572,Z2572⟩,⟨Z3653,(R (R Z7448 u28 28) u80 80),Z3653,Z3653⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5255 u56 56) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1863,Z5964,Z1863,Z1863⟩,⟨Z2772,(R Z6808 u28 28),Z2772,Z2772⟩,⟨Z3861,Z7603,Z3861,Z3861⟩⟩,⟨⟨Z976,(R (R Z5557 u93 93) u107 107),Z976,Z976⟩,⟨Z2071,Z6148,Z2071,Z2071⟩,⟨(R (R Z3092 u58 58) u64 64),Z6976,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,⟨(R Z4416 u93 93),Z7848,(R Z4416 u93 93),(R Z4416 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4611 u56 56) u107 107) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5595 u56 56) u120 120),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z2160 u58 58),Z6216,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u62 Z3182 62),Z7056,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z305 7),(R Z5012 u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1235,(R (R (R Z5729 u56 56) u109 109) u120 120),Z1235,Z1235⟩,⟨Z2370,Z6428,Z2370,Z2370⟩,⟨Z3500,Z7244,Z3500,Z3500⟩⟩,⟨⟨(R u12 Z548 12),(R Z5150 u84 84),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u1 Z1678 1),(R (R Z5816 u107 107) u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2634 u35 35),Z6710,(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3722,Z7492,Z3722,Z3722⟩⟩,⟨⟨Z782,(R Z5286 u109 109),Z782,Z782⟩,⟨Z1926,Z6014,Z1926,Z1926⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6857 u98 98),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨(R Z4067 u93 93),Z7725,(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4719 u117 117) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1114,(R (R Z5640 u56 56) u120 120),Z1114,Z1114⟩,⟨Z2247,Z6276,Z2247,Z2247⟩,⟨(R Z3235 u64 64),Z7091,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R Z5029 u109 109),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 Z1376 91),(R (R Z5749 u117 117) u127 127),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6488,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3548,(R Z7295 u80 80),Z3548,Z3548⟩⟩,⟨⟨Z621,(R (R (R Z5175 u56 56) u84 84) u120 120),Z621,Z621⟩,⟨(R u99 Z1794 99),(R (R Z5837 u109 109) u127 127),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2670,Z6753,Z2670,Z2670⟩,⟨Z3776,(R Z7530 u28 28),Z3776,Z3776⟩⟩,⟨⟨Z859,(R (R (R Z5311 u56 56) u120 120) u127 127),Z859,Z859⟩,⟨(R u7 Z1981 7),Z6056,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2950 121),Z6883,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4124 u84 84),(R Z7760 u28 28),(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R Z4929 u109 109),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R u7 Z1145 7),Z5670,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2279,(R Z6330 u80 80),Z2279,Z2279⟩,⟨Z3351,(R Z7136 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z5054 u56 56) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1459,Z5769,Z1459,Z1459⟩,⟨(R (R Z2506 u80 80) u110 110),(R Z6556 u28 28),(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z3609,(R Z7409 u80 80),Z3609,Z3609⟩⟩,⟨⟨(R Z678 u30 30),(R Z5225 u93 93),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1837,(R (R (R Z5863 u56 56) u117 117) u120 120),Z1837,Z1837⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6791 u80 80),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3823,Z7586,Z3823,Z3823⟩⟩,⟨⟨Z917,(R Z5540 u93 93),Z917,Z917⟩,⟨Z2030,(R Z6112 u80 80),Z2030,Z2030⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6900,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4380 u93 93),(R Z7809 u98 98),(R Z4380 u93 93),(R Z4380 u93 93)⟩⟩⟩,⟨⟨⟨Z270,(R Z4983 u109 109),Z270,Z270⟩,⟨Z1183,Z5711,Z1183,Z1183⟩,⟨Z2313,Z6368,Z2313,Z2313⟩,⟨Z3427,(R Z7197 u80 80),Z3427,Z3427⟩⟩,⟨⟨Z440,(R (R (R (R Z5112 u56 56) u84 84) u93 93) u120 120),Z440,Z440⟩,⟨Z1606,(R (R Z5794 u107 107) u109 109),Z1606,Z1606⟩,⟨(R Z2581 u58 58),Z6656,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3666,(R (R Z7452 u28 28) u80 80),Z3666,Z3666⟩⟩,⟨⟨(R u7 Z723 7),Z5261,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1873,Z5974,Z1873,Z1873⟩,⟨(R u62 Z2789 62),Z6816,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3866,(R Z7633 u28 28),Z3866,Z3866⟩⟩,⟨⟨Z983,(R (R (R Z5562 u93 93) u109 109) u117 117),Z983,Z983⟩,⟨(R Z2079 u120 120),Z6160,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3106,Z6990,Z3106,Z3106⟩,(R Z4465 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31923 ok31923)
