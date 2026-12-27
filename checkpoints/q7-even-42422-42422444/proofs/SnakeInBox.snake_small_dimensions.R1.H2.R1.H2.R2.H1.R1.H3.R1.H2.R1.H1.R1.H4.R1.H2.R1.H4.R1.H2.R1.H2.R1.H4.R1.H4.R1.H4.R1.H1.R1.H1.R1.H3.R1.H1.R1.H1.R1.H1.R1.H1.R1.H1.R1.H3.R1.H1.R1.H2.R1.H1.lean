import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s34972 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 116553870131224) (lf 909818391173873702) (lf 90117)) (node (lf 55528894341157) (lf 8412634130898297126964) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027736546106405347334) (lf 1144026463994839116) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1144046262788145326) (lf 138002266783818) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 42334217805837) (lf 8264916049926136627228) (lf 42334217805837) (lf 42334217805837)) (node (lf 1417261) (lf 131948912115766) (lf 1417261) (lf 1417261)) (node (lf 14966972619) (lf 8855473108646722584676) (lf 14966972619) (lf 14966972619)) (node (lf 69826908110910) (lf 8781325793804024987656) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 1237139) (lf 8855446047466539712540) (lf 1237139) (lf 1237139)) (node (lf 16174817457) (lf 1144016568389795898) (lf 16174817457) (lf 16174817457)) (node (lf 1794139) (lf 1103486371706159116) (lf 1794139) (lf 1794139)) (node (lf 3244351) (lf 8781316788803793485836) (lf 3244351) (lf 3244351))) (node (node (lf 10805813397) (lf 954857687056285740) (lf 10805813397) (lf 10805813397)) (node (lf 1144019871287689390) (lf 13690830920) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 61029942616135) (lf 134700912672800) (lf 61029942616135) (lf 61029942616135)) (node (lf 125353386082376) (lf 7305676347593705472022) (lf 125353386082376) (lf 125353386082376)))) (node (node (node (lf 1204359) (lf 1080969471201902616) (lf 7969876242132420296752) (lf 1204359)) (node (lf 125905692565637) (lf 8265123228703135580212) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259970569) (lf 1026937271326900308) (lf 57729259970569) (lf 57729259970569)) (node (lf 974899) (lf 1103500669115629636) (lf 974899) (lf 974899))) (node (node (lf 918828892453707908) (lf 9371756723147742019612) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1062946280693907620) (lf 116556286296118) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 131956429406352) (lf 139646433427562) (lf 131956429406352) (lf 131956429406352)) (node (lf 3178761) (lf 747672311913824264) (lf 3178761) (lf 3178761))) (node (node (lf 99516339626117) (lf 7822230229749414133804) (lf 99516339626117) (lf 99516339626117)) (node (lf 1482805) (lf 8855464078357723643962) (lf 1482805) (lf 1482805)) (node (lf 123710025195727) (lf 1130496974890811412) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227993) (lf 7969786150348663422988) (lf 3227993) (lf 3227993))) (node (node (lf 1302679) (lf 8855464070661142249516) (lf 1302679) (lf 1302679)) (node (lf 106115624272032) (lf 15301640264) (lf 106115624272032) (lf 106115624272032)) (node (lf 1108016365720617126) (lf 1130525563267301412) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 983047) (lf 972859989864153110) (lf 983047) (lf 983047)))) (node (node (node (lf 4630683653) (lf 116555346771992) (lf 111063023288394) (lf 4630683653)) (node (lf 11208532105) (lf 1035926878395613236) (lf 11208532105) (lf 11208532105)) (node (lf 981897982156300482) (lf 15033368672) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 2056371) (lf 138003608305758) (lf 2056371) (lf 2056371))) (node (node (lf 1433735) (lf 105563585773596) (lf 1433735) (lf 1433735)) (node (lf 11879702695) (lf 123152416636982) (lf 11879702695) (lf 11879702695)) (node (lf 48384216547396) (lf 1130500272620437512) (lf 48384216547396) (lf 48384216547396)) (node (lf 3326223) (lf 7305766411889671651336) (lf 3326223) (lf 3326223))) (node (node (lf 10134634630) (lf 94566053494828) (lf 10134634630) (lf 10134634630)) (node (lf 531458844581576742) (lf 105561169920064) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 6510329888) (lf 1103512760522489876) (lf 6510329888) (lf 6510329888)) (node (lf 9060286488) (lf 7231844334202947633172) (lf 9060286488) (lf 9060286488))) (node (node (lf 87046200935750735069642768) (lf 954862082686631988) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15235375299) (lf 1080989262411497544) (lf 15235375299) (lf 15235375299)) (node (lf 60480320979018) (lf 1103512761730449446) (lf 60480320979018) (lf 60480320979018)) (node (lf 774704900767711256) (lf 7969849211738563002400) (lf 774704900767711256) (lf 774704900767711256)))) (node (node (node (lf 1122439) (lf 1080989262411497496) (lf 7969885260326791331908) (lf 1122439)) (node (lf 32438747504683) (lf 105557948629046) (lf 32438747504683) (lf 32438747504683)) (node (lf 15906480325) (lf 1026940568922259546) (lf 15906480325) (lf 15906480325)) (node (lf 17047675110) (lf 7305577260705321746440) (lf 17047675110) (lf 17047675110))) (node (node (lf 1187981) (lf 8486421093999130017820) (lf 1187981) (lf 1187981)) (node (lf 11216124826914795126800) (lf 1144046255204073526) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 53332287332377) (lf 1130534357481406472) (lf 53332287332377) (lf 53332287332377)) (node (lf 3227941) (lf 999873891047030792) (lf 3227941) (lf 3227941))) (node (node (lf 14698127507) (lf 1008900880974020652) (lf 14698127507) (lf 14698127507)) (node (lf 1564735) (lf 1008911877701107776) (lf 1564735) (lf 1564735)) (node (lf 15504007331) (lf 1130525562327777302) (lf 15504007331) (lf 15504007331)) (node (lf 1026919680147488820) (lf 7969885233938512265236) (lf 1026919680147488820) (lf 1026919680147488820))) (node (node (lf 1335331) (lf 8265006135112823734324) (lf 1335331) (lf 1335331)) (node (lf 125908377182403) (lf 954875278302806092) (lf 125908377182403) (lf 125908377182403)) (node (lf 69826572574823) (lf 138001058758704) (lf 69826572574823) (lf 69826572574823)) (node (lf 954857684640038936) (lf 891802893152731172) (lf 954857684640038936) (lf 954857684640038936))))) (node (node (node (node (lf 286727) (lf 139646432886808) (lf 7969786166841337839658) (lf 286727)) (node (lf 11611185315) (lf 9371864822732938641460) (lf 11611185315) (lf 11611185315)) (node (lf 1035941177349128326) (lf 14227947604) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129856913457) (lf 16443179112) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 81000834017453136196747268) (lf 8855211860285916020764) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 26941055082509) (lf 13690830902) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845519) (lf 125352379498596) (lf 16040845519) (lf 16040845519)) (node (lf 140203773386943) (lf 7969714090555602108424) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1728659) (lf 1026906484061798428) (lf 1728659) (lf 1728659)) (node (lf 1466419) (lf 8412670162993851039802) (lf 1466419) (lf 1466419)) (node (lf 6308978762) (lf 1130514566540247052) (lf 6308978762) (lf 6308978762)) (node (lf 3227973) (lf 6493929530858903093260) (lf 3227973) (lf 3227973))) (node (node (lf 87971467526284) (lf 125355869110316) (lf 87971467526284) (lf 87971467526284)) (node (lf 1144019321196232862) (lf 112158239719496) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 61029808136231) (lf 1103475378200330276) (lf 61029808136231) (lf 61029808136231)) (node (lf 13691314252) (lf 855785094336987158) (lf 13691314252) (lf 13691314252)))) (node (node (node (lf 1597587) (lf 589848) (lf 972881985465417790) (lf 1597587)) (node (lf 56628540137507) (lf 9371927873127721943092) (lf 56628540137507) (lf 56628540137507)) (node (lf 58829979623499) (lf 1035944470581657684) (lf 58829979623499) (lf 58829979623499)) (node (lf 64877763379250) (lf 1130514570432561222) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 385035) (lf 918820090991263772) (lf 385035) (lf 385035)) (node (lf 1433647) (lf 15301640246) (lf 1433647) (lf 1433647)) (node (lf 6107586627) (lf 1103463281693196296) (lf 6107586627) (lf 6107586627)) (node (lf 3293449) (lf 7969759126551875895304) (lf 3293449) (lf 3293449))) (node (node (lf 810733704834072708) (lf 8486313016404165951532) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 29140413874196) (lf 8855473085556978401338) (lf 29140413874196) (lf 29140413874196)) (node (lf 140202699612367) (lf 138001058529300) (lf 140202699612367) (lf 140202699612367)) (node (lf 3342687) (lf 7305793435686459179020) (lf 3342687) (lf 3342687))) (node (node (lf 14966579351) (lf 8855473077860397006892) (lf 14966579351) (lf 14966579351)) (node (lf 1597507) (lf 983112) (lf 1597507) (lf 1597507)) (node (lf 57731273498697) (lf 1130496976098770982) (lf 57731273498697) (lf 57731273498697)) (node (lf 123154362876000) (lf 7305658338692754096160) (lf 123154362876000) (lf 123154362876000)))) (node (node (node (lf 13221568645) (lf 15301640216) (lf 1071975470918910040) (lf 13221568645)) (node (lf 12416589989) (lf 1144013269855305780) (lf 12416589989) (lf 12416589989)) (node (lf 119860593516738) (lf 15301804132) (lf 119860593516738) (lf 119860593516738)) (node (lf 9224480056518695862450) (lf 5903588682303826657288) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1695919) (lf 8855301932278463594524) (lf 1695919) (lf 1695919)) (node (lf 12819226795) (lf 125351439925302) (lf 12819226795) (lf 12819226795)) (node (lf 119311307530437) (lf 1130507969201946632) (lf 119311307530437) (lf 119311307530437)) (node (lf 3162391) (lf 7969876220142187741192) (lf 3162391) (lf 3162391))) (node (node (lf 48929945346069) (lf 837764096744439852) (lf 48929945346069) (lf 48929945346069)) (node (lf 12886417588) (lf 116561118134336) (lf 12886417588) (lf 12886417588)) (node (lf 15101321377) (lf 1130494776001740822) (lf 15101321377) (lf 15101321377)) (node (lf 131950455947288) (lf 6272631656766815633428) (lf 131950455947288) (lf 131950455947288))) (node (node (lf 106113677910173) (lf 1026919677798301748) (lf 106113677910173) (lf 106113677910173)) (node (lf 55530505150531) (lf 1080990361923141704) (lf 55530505150531) (lf 55530505150531)) (node (lf 16175177957) (lf 138001058709546) (lf 16175177957) (lf 16175177957)) (node (lf 918820090991050776) (lf 882793494874718240) (lf 918820090991050776) (lf 918820090991050776)))) (node (node (node (lf 1122313) (lf 126451891093528) (lf 999906876395864132) (lf 1122313)) (node (lf 58827831894059) (lf 1026926274868150326) (lf 58827831894059) (lf 58827831894059)) (node (lf 1695823) (lf 1080983764853407834) (lf 1695823) (lf 1695823)) (node (lf 8121139288) (lf 5903633718300100444168) (lf 8121139288) (lf 8121139288))) (node (node (lf 11879587985) (lf 8412670146501176623132) (lf 11879587985) (lf 11879587985)) (node (lf 106114751783085) (lf 8043645209526441345082) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526963769417) (lf 1130485979237498892) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260711) (lf 6051198665889813790732) (lf 3260711) (lf 3260711))) (node (node (lf 14698373267) (lf 94566053642284) (lf 14698373267) (lf 14698373267)) (node (lf 69823350956087) (lf 9371972915721065496640) (lf 69823350956087) (lf 69823350956087)) (node (lf 57181383442500) (lf 1130493677161185312) (lf 57181383442500) (lf 57181383442500)) (node (lf 1105974) (lf 999880488116797460) (lf 1105974) (lf 1105974))) (node (node (lf 11208532131) (lf 918833285130944564) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182341) (lf 13691191372) (lf 125908377182341) (lf 125908377182341)) (node (lf 69826438291503) (lf 1130512369932877872) (lf 69826438291503) (lf 69826438291503)) (node (lf 94566053412888) (lf 828759099599880230) (lf 94566053412888) (lf 94566053412888))))) (node (node (node (node (lf 286739) (lf 102261695397912) (lf 1071957877793341482) (lf 286739)) (node (lf 125906229436579) (lf 954862084163272756) (lf 125906229436579) (lf 125906229436579)) (node (lf 48933166964805) (lf 8412697198885266473044) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584153648) (lf 1130512370872401982) (lf 7584153648) (lf 7584153648))) (node (node (lf 112711552868493) (lf 810733699665920028) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390292621) (lf 112158239719478) (lf 97318390292621) (lf 97318390292621)) (node (lf 16175079629) (lf 1144039658134372452) (lf 16175079629) (lf 16175079629)) (node (lf 1148555359906676926) (lf 7305649318299359805448) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 46731190542357) (lf 1035913684256079900) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959873587) (lf 9371900854828492554298) (lf 3959873587) (lf 3959873587)) (node (lf 14698569931) (lf 137998105378828) (lf 14698569931) (lf 14698569931)) (node (lf 3227975) (lf 7305631306099873546252) (lf 3227975) (lf 3227975))) (node (node (lf 6375612447) (lf 8265123224305089069100) (lf 6375612447) (lf 6375612447)) (node (lf 4362584096) (lf 1026937269984591944) (lf 4362584096) (lf 4362584096)) (node (lf 135805726941383) (lf 138001058660388) (lf 135805726941383) (lf 135805726941383)) (node (lf 116557293109332) (lf 7969849206241004863510) (lf 116557293109332) (lf 116557293109332)))) (node (node (node (lf 872488965) (lf 8053653528) (lf 972885284000301124) (lf 872488965)) (node (lf 10847144912193109417990) (lf 1008905280631341108) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 99739700883462732043010058) (lf 1144030862041235540) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007251) (lf 138001997692998) (lf 2007251) (lf 2007251))) (node (node (lf 647199) (lf 85769020948508) (lf 647199) (lf 647199)) (node (lf 7449485359) (lf 983094) (lf 7449485359) (lf 7449485359)) (node (lf 14295916691) (lf 1103469878763061256) (lf 14295916691) (lf 14295916691)) (node (lf 3244301) (lf 792708308187611144) (lf 3244301) (lf 3244301))) (node (node (lf 7822230220957683957892) (lf 94562832269356) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101716973625493) (lf 102262635315258) (lf 101716973625493) (lf 101716973625493)) (node (lf 1144037465621479582) (lf 1103490770289606676) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3285391) (lf 5903633724897170210836) (lf 3285391) (lf 3285391))) (node (node (lf 53330676293663) (lf 94566053920812) (lf 53330676293663) (lf 53330676293663)) (node (lf 13356277955) (lf 1035947767908483144) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642341) (lf 1130507971215212582) (lf 66528037642341) (lf 66528037642341)) (node (lf 1080989263955099748) (lf 7969786161343779700768) (lf 1080989263955099748) (lf 1080989263955099748)))) (node (node (node (lf 11074183301) (lf 17046683672) (lf 882809987549134910) (lf 11074183301)) (node (lf 828759099600830600) (lf 954865381221548086) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5167988748) (lf 15436021862) (lf 5167988748) (lf 5167988748)) (node (lf 2023543) (lf 7305541231908302716936) (lf 2023543) (lf 2023543))) (node (node (lf 2214731789) (lf 954848888547246108) (lf 2214731789) (lf 2214731789)) (node (lf 16040583343) (lf 126450951569462) (lf 16040583343) (lf 16040583343)) (node (lf 1098997070630109380) (lf 1103492968507588616) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3293463) (lf 7969885227341442498568) (lf 3293463) (lf 3293463))) (node (node (lf 18143619751945) (lf 8043645201829859950636) (lf 18143619751945) (lf 18143619751945)) (node (lf 4161232946) (lf 119859653066816) (lf 4161232946) (lf 4161232946)) (node (lf 6913040483) (lf 138001058545686) (lf 6913040483) (lf 6913040483)) (node (lf 954848891969896476) (lf 7969759133148945661972) (lf 954848891969896476) (lf 954848891969896476))) (node (node (lf 123705863938193) (lf 98964100005940) (lf 123705863938193) (lf 123705863938193)) (node (lf 55531042054213) (lf 8053932104) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906676909) (lf 1103490771766001706) (lf 15906676909) (lf 15906676909)) (node (lf 1035913683047514136) (lf 1071944679627227168) (lf 1035913683047514136) (lf 1035913683047514136)))) (node (node (node (lf 9740205143286557491204) (lf 131949449314328) (lf 972886378143219782) (lf 9740205143286557491204)) (node (lf 102816082665643) (lf 112155286896694) (lf 102816082665643) (lf 102816082665643)) (node (lf 6375989319) (lf 8486529217773582450784) (lf 6375989319) (lf 6375989319)) (node (lf 2056379) (lf 828744803935240200) (lf 2056379) (lf 2056379))) (node (node (lf 1543675923) (lf 9371900838335818137628) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607919) (lf 864793391090106426) (lf 132504104607919) (lf 132504104607919)) (node (lf 12691792317210304249880) (lf 1103473177566429196) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3195179) (lf 828743704692031500) (lf 3195179) (lf 3195179))) (node (node (lf 119859250954386) (lf 918828889097732140) (lf 119859250954386) (lf 119859250954386)) (node (lf 106115691405487) (lf 9371981922920320254016) (lf 106115691405487) (lf 106115691405487)) (node (lf 125909316706469) (lf 138001058627616) (lf 125909316706469) (lf 125909316706469)) (node (lf 102263641948218) (lf 7305631311597431685142) (lf 102263641948218) (lf 102263641948218))) (node (node (lf 11476983971) (lf 1008905279020531764) (lf 11476983971) (lf 11476983971)) (node (lf 1026937276495052932) (lf 8486529206778466173004) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 132507192058031) (lf 134701986414640) (lf 132507192058031) (lf 132507192058031)) (node (lf 12080021528) (lf 891813892429758502) (lf 12080021528) (lf 12080021528))))) (node (node (node (node (lf 1106053) (lf 981890277923356696) (lf 7969876238833885413418) (lf 1106053)) (node (lf 12148056197) (lf 123157382692916) (lf 12148056197) (lf 12148056197)) (node (lf 48933166964745) (lf 1008922871877861460) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175177905) (lf 138001460822078) (lf 16175177905) (lf 16175177905))) (node (node (lf 774704907479523460) (lf 8412526031313100505116) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 97318390243469) (lf 1008922871206674486) (lf 97318390243469) (lf 97318390243469)) (node (lf 131956429406412) (lf 9372026979807314968678) (lf 131956429406412) (lf 131956429406412)) (node (lf 3260675) (lf 6272640657369000624136) (lf 3260675) (lf 3260675))) (node (node (lf 83418980732527781374738436) (lf 1144000075715772444) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12148170899) (lf 9371927876426256826426) (lf 12148170899) (lf 12148170899)) (node (lf 12913153249393756454942) (lf 1103472078591655956) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162443) (lf 828753600296828940) (lf 3162443) (lf 3162443))) (node (node (lf 1319071) (lf 1008900881645305900) (lf 1319071) (lf 1319071)) (node (lf 106115691389089) (lf 116556286296136) (lf 106115691389089) (lf 106115691389089)) (node (lf 1108016365720846534) (lf 1103490771363348516) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 15301927012) (lf 7969885235038023893014) (lf 15301927012) (lf 15301927012)))) (node (node (node (lf 1409392645) (lf 112158239719448) (lf 999907981276201030) (lf 1409392645)) (node (lf 15503581351) (lf 1026919679140855860) (lf 15503581351) (lf 15503581351)) (node (lf 113813212455107) (lf 123159932829786) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023635) (lf 138002266128458) (lf 2023635) (lf 2023635))) (node (node (lf 1302673) (lf 8412553052910864777244) (lf 1302673) (lf 1302673)) (node (lf 4228243495) (lf 119854821228598) (lf 4228243495) (lf 4228243495)) (node (lf 1744981) (lf 1103473177297993736) (lf 1744981) (lf 1744981)) (node (lf 3211535) (lf 972878683709308936) (lf 3211535) (lf 3211535))) (node (node (lf 10256632915856673923078) (lf 981879282806997036) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1098977826827436180) (lf 954868679756546112) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1843297) (lf 1103503964429336596) (lf 1843297) (lf 1843297)) (node (lf 3187075) (lf 7969669061156398088212) (lf 3187075) (lf 3187075))) (node (node (lf 35736342700049) (lf 1144008871808794668) (lf 35736342700049) (lf 35736342700049)) (node (lf 13624729795) (lf 1026943867054456904) (lf 13624729795) (lf 13624729795)) (node (lf 13282160193960349040712) (lf 1130514568285077542) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 1080990361923141643) (lf 972878685319921696) (lf 1080990361923141643) (lf 1080990361923141643)))) (node (node (node (lf 73735) (lf 1080987063388209176) (lf 8191327250706466537534) (lf 73735)) (node (lf 101166882275464) (lf 1035930175722176566) (lf 101166882275464) (lf 101166882275464)) (node (lf 15906480331) (lf 17046683768) (lf 15906480331) (lf 15906480331)) (node (lf 8523800679) (lf 6124985639985762959368) (lf 8523800679) (lf 8523800679))) (node (node (lf 3288604689) (lf 1035913683047874588) (lf 3288604689) (lf 3288604689)) (node (lf 62126769446957) (lf 131948912394294) (lf 62126769446957) (lf 62126769446957)) (node (lf 1098997070629994644) (lf 1130525561388253192) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3244321) (lf 7969903241739952013320) (lf 3244321) (lf 3244321))) (node (node (lf 10671595667) (lf 9371810775139363586092) (lf 10671595667) (lf 10671595667)) (node (lf 12819325107) (lf 8412724209487914467392) (lf 12819325107) (lf 12819325107)) (node (lf 15504023779) (lf 1103490770423824406) (lf 15504023779) (lf 15504023779)) (node (lf 94567060275244) (lf 101165002719252) (lf 94567060275244) (lf 94567060275244))) (node (node (lf 1008894837821505680) (lf 837768493851426868) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 97926681079912863791333380) (lf 139646433427528) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129856929895) (lf 134701583761450) (lf 62129856929895) (lf 62129856929895)) (node (lf 1144000075715018776) (lf 7969786163542802956324) (lf 1144000075715018776) (lf 1144000075715018776)))) (node (node (node (lf 352267) (lf 7084324429206577840156) (lf 1071967769371410506) (lf 352267)) (node (lf 95669055742114) (lf 123151745351734) (lf 95669055742114) (lf 95669055742114)) (node (lf 1695943) (lf 1144037459111002208) (lf 1695943) (lf 1695943)) (node (lf 2089087) (lf 7453160220494521352200) (lf 2089087) (lf 2089087))) (node (node (lf 10134659219) (lf 10469965852) (lf 10134659219) (lf 10134659219)) (node (lf 106114751766673) (lf 1008908577555415098) (lf 106114751766673) (lf 106114751766673)) (node (lf 15034163412) (lf 1103478675124649996) (lf 15034163412) (lf 15034163412)) (node (lf 3211569) (lf 7453151215494289850380) (lf 3211569) (lf 3211569))) (node (node (lf 2147721236) (lf 8265096202707324796972) (lf 2147721236) (lf 2147721236)) (node (lf 140200686117023) (lf 1080969471739166784) (lf 140200686117023) (lf 140200686117023)) (node (lf 1099004218327990436) (lf 1130512368859136032) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 1144019866924613643) (lf 6493992586751244533782) (lf 1144019866924613643) (lf 1144019866924613643))) (node (node (lf 15235113123) (lf 98964100153396) (lf 15235113123) (lf 15235113123)) (node (lf 56630151028807) (lf 1035940072535146572) (lf 56630151028807) (lf 56630151028807)) (node (lf 140203773452463) (lf 134703329247300) (lf 140203773452463) (lf 140203773452463)) (node (lf 1144013269854748696) (lf 101166210678822) (lf 1144013269854748696) (lf 1144013269854748696)))))) (node (node (node (node (node (lf 155653) (lf 442392) (lf 8781559997477323096102) (lf 155653)) (node (lf 55528894275589) (lf 8486421107193269551156) (lf 55528894275589) (lf 55528894275589)) (node (lf 12027736546106338197510) (lf 119860995244116) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9372026984762097385646) (lf 134704671424600) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 80999653353768227677749252) (lf 8412490002516081475612) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131685) (lf 8053653558) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714443) (lf 1035953266674679908) (lf 16040714443) (lf 16040714443)) (node (lf 69826907979838) (lf 828750301493461000) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 12013723795) (lf 1008892086491807772) (lf 12013723795) (lf 12013723795)) (node (lf 16174686353) (lf 918836586618650682) (lf 16174686353) (lf 16174686353)) (node (lf 52232909905995) (lf 1130507969470382092) (lf 52232909905995) (lf 52232909905995)) (node (lf 3309887) (lf 5903633720499123699724) (lf 3309887) (lf 3309887))) (node (node (lf 10805813389) (lf 9371900847131911159852) (lf 10805813389) (lf 10805813389)) (node (lf 1144019871287689374) (lf 1026932871938015304) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 61029942616103) (lf 137999447556128) (lf 61029942616103) (lf 61029942616103)) (node (lf 126452897726536) (lf 7969759134248457289750) (lf 126452897726536) (lf 126452897726536)))) (node (node (node (lf 1335431) (lf 105561169854488) (lf 882802290967740464) (lf 1335431)) (node (lf 125906229436549) (lf 8412697181293080428596) (lf 125906229436549) (lf 125906229436549)) (node (lf 57730333745161) (lf 9371972926716181774420) (lf 57730333745161) (lf 57730333745161)) (node (lf 811091) (lf 1130525565414785092) (lf 811091) (lf 811091))) (node (node (lf 253969) (lf 837755296490635292) (lf 253969) (lf 253969)) (node (lf 1062946280693907596) (lf 1144030862041055286) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 131956429389968) (lf 1144046255204139120) (lf 131956429389968) (lf 131956429389968)) (node (lf 3211529) (lf 8781397851398063046664) (lf 3211529) (lf 3211529))) (node (node (lf 117108525670533) (lf 98967589650476) (lf 117108525670533) (lf 117108525670533)) (node (lf 29140480991253) (lf 1026922977675739194) (lf 29140480991253) (lf 29140480991253)) (node (lf 140202833862875) (lf 1103478675661520916) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162463) (lf 792710507210866700) (lf 3162463) (lf 3162463))) (node (node (lf 1564831) (lf 1026915281094344748) (lf 1564831) (lf 1564831)) (node (lf 106115624206496) (lf 15435874376) (lf 106115624206496) (lf 106115624206496)) (node (lf 9076870067985174806694) (lf 134701181108260) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 1106040) (lf 1071939182069088278) (lf 1106040) (lf 1106040)))) (node (node (node (lf 9463472261) (lf 116556286296088) (lf 1071967774337515594) (lf 9463472261)) (node (lf 12416589991) (lf 98964100431924) (lf 12416589991) (lf 12416589991)) (node (lf 113263389532354) (lf 139653010145376) (lf 113263389532354) (lf 113263389532354)) (node (lf 1859795) (lf 1130534363252768862) (lf 1859795) (lf 1859795))) (node (node (lf 1695879) (lf 8412580074508629049372) (lf 1695879) (lf 1695879)) (node (lf 12819243183) (lf 123153356161078) (lf 12819243183) (lf 12819243183)) (node (lf 48384216547348) (lf 134702523547656) (lf 48384216547348) (lf 48384216547348)) (node (lf 3178773) (lf 7969849198544423469064) (lf 3178773) (lf 3178773))) (node (node (lf 10604437638) (lf 1144008871808253996) (lf 10604437638) (lf 10604437638)) (node (lf 531458844581576726) (lf 1144019866924679232) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 6510280736) (lf 1130534358286712852) (lf 6510280736) (lf 6510280736)) (node (lf 1105944) (lf 7305631310497920057364) (lf 1105944) (lf 1105944))) (node (node (lf 87046201075363972919820304) (lf 12080037940) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8338874188302428700867) (lf 125352379449416) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 60480320978986) (lf 1130534359494672422) (lf 60480320978986) (lf 60480320978986)) (node (lf 810733698323546136) (lf 7305793446681575456800) (lf 810733698323546136) (lf 810733698323546136)))) (node (node (node (lf 1237127) (lf 125352379449368) (lf 8191246189211708604484) (lf 1237127)) (node (lf 58827026571307) (lf 918839882200645686) (lf 58827026571307) (lf 58827026571307)) (node (lf 13758931085) (lf 8855464095949909688410) (lf 13758931085) (lf 13758931085)) (node (lf 66528440295513) (lf 7969660047360073564168) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10805715081) (lf 918820093004709916) (lf 10805715081) (lf 10805715081)) (node (lf 91882494649641645491191824) (lf 139646433427510) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 66526426865737) (lf 1103463281961631756) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162407) (lf 1071931485487693832) (lf 3162407) (lf 3162407))) (node (node (lf 14698373277) (lf 1026915279751938092) (lf 14698373277) (lf 14698373277)) (node (lf 35738356244535) (lf 9371954901322555981888) (lf 35738356244535) (lf 35738356244535)) (node (lf 1035953273856082082) (lf 134700241584150) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 98965107179572) (lf 8191246162823429537812) (lf 98965107179572) (lf 98965107179572))) (node (node (lf 2617548835) (lf 8412580087702768582708) (lf 2617548835) (lf 2617548835)) (node (lf 125908377247941) (lf 8855392030659290234956) (lf 125908377247941) (lf 125908377247941)) (node (lf 69826438324327) (lf 1130507971886301232) (lf 69826438324327) (lf 69826438324327)) (node (lf 11543085080) (lf 8191327236412815376420) (lf 11543085080) (lf 11543085080))))) (node (node (node (node (lf 155659) (lf 864793387331960856) (lf 792726999885283370) (lf 155659)) (node (lf 12148056227) (lf 116560312827956) (lf 12148056227) (lf 12148056227)) (node (lf 126457193447558) (lf 131955623329876) (lf 126457193447558) (lf 126457193447558)) (node (lf 7584202856) (lf 16845832296) (lf 7584202856) (lf 7584202856))) (node (node (lf 95117487743109) (lf 774704905868115996) (lf 95117487743109) (lf 95117487743109)) (node (lf 26391299309604) (lf 981896874993221686) (lf 26391299309604) (lf 26391299309604)) (node (lf 15101190349) (lf 1144039658134257764) (lf 15101190349) (lf 15101190349)) (node (lf 1148555360443678942) (lf 720650714149552136) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1220629) (lf 1026906485001322524) (lf 1220629) (lf 1220629)) (node (lf 3691421747) (lf 954865382698156090) (lf 3691421747) (lf 3691421747)) (node (lf 6107578442) (lf 1103500665357533196) (lf 6107578442) (lf 6107578442)) (node (lf 3342661) (lf 7305586270103599759372) (lf 3342661) (lf 3342661))) (node (node (lf 1302559) (lf 11543593004) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 1144026463994478664) (lf 1581121) (lf 1581121)) (node (lf 65427854647335) (lf 1130496975964553252) (lf 65427854647335) (lf 65427854647335)) (node (lf 14228185172) (lf 882806692101259286) (lf 14228185172) (lf 14228185172)))) (node (node (node (lf 1597603) (lf 125351037042712) (lf 104465953521726) (lf 1597603)) (node (lf 10846928735012479320070) (lf 8412724202890844700724) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 58829174300739) (lf 9371981933915436531796) (lf 58829174300739) (lf 58829174300739)) (node (lf 2023669) (lf 1103500669249847366) (lf 2023669) (lf 2023669))) (node (node (lf 647179) (lf 954848888547098652) (lf 647179) (lf 647179)) (node (lf 3288719403) (lf 15435874358) (lf 3288719403) (lf 3288719403)) (node (lf 6107586579) (lf 1130484879457419272) (lf 6107586579) (lf 6107586579)) (node (lf 3326217) (lf 765686710423339016) (lf 3326217) (lf 3326217))) (node (node (lf 954848892909928580) (lf 810742498040643628) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3557064724) (lf 1035930176930496570) (lf 3557064724) (lf 3557064724)) (node (lf 140202699612319) (lf 1103486372243030036) (lf 140202699612319) (lf 140202699612319)) (node (lf 3228009) (lf 882782499758440460) (lf 3228009) (lf 3228009))) (node (node (lf 14966841503) (lf 1035922480349102124) (lf 14966841503) (lf 14966841503)) (node (lf 4765294659) (lf 17046683720) (lf 4765294659) (lf 4765294659)) (node (lf 66528037642343) (lf 1130500274633703462) (lf 66528037642343) (lf 66528037642343)) (node (lf 1080987064931844192) (lf 7010528447911373914144) (lf 1080987064931844192) (lf 1080987064931844192)))) (node (node (node (lf 10000375941) (lf 868376) (lf 130854232637544) (lf 10000375941)) (node (lf 11879620745) (lf 864793387331960886) (lf 11879620745) (lf 11879620745)) (node (lf 1679437) (lf 139653278580836) (lf 1679437) (lf 1679437)) (node (lf 2007269) (lf 6051162634893771505672) (lf 2007269) (lf 2007269))) (node (node (lf 927837191354318982) (lf 864776898415689756) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 16040452267) (lf 1080989262411497526) (lf 16040452267) (lf 16040452267)) (node (lf 119311307530389) (lf 1103489669972656136) (lf 119311307530389) (lf 119311307530389)) (node (lf 3211543) (lf 8191237149027105013768) (lf 3211543) (lf 3211543))) (node (node (lf 18143619768329) (lf 864785691287486508) (lf 18143619768329) (lf 18143619768329)) (node (lf 1531963) (lf 8265096213702441074752) (lf 1531963) (lf 1531963)) (node (lf 15101272225) (lf 1130496975025029142) (lf 15101272225) (lf 15101272225)) (node (lf 9060679704) (lf 6493992585651732906004) (lf 9060679704) (lf 9060679704))) (node (node (lf 123705863954589) (lf 1035926877187260468) (lf 123705863954589) (lf 123705863954589)) (node (lf 55531042021443) (lf 126451891093576) (lf 55531042021443) (lf 55531042021443)) (node (lf 16175177933) (lf 1130507971483648042) (lf 16175177933) (lf 16175177933)) (node (lf 954848888546885656) (lf 891800694129475616) (lf 954848888546885656) (lf 954848888546885656)))) (node (node (node (lf 9739988966106397196292) (lf 131948912394264) (lf 1071964470836527172) (lf 9739988966106397196292)) (node (lf 90067113590792198824411146) (lf 1035933474257109046) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5302214727) (lf 119854821359706) (lf 5302214727) (lf 5302214727)) (node (lf 8121024600) (lf 6051207670890045292552) (lf 8121024600) (lf 8121024600))) (node (node (lf 1319057) (lf 8486457122796149047324) (lf 1319057) (lf 1319057)) (node (lf 132503030849709) (lf 8412580091001303466042) (lf 132503030849709) (lf 132503030849709)) (node (lf 53332287234073) (lf 1130491476795719692) (lf 53332287234073) (lf 53332287234073)) (node (lf 3309863) (lf 6124985642184786214924) (lf 3309863) (lf 3309863))) (node (node (lf 102265185861778) (lf 1144008871808401452) (lf 102265185861778) (lf 102265185861778)) (node (lf 69823216705591) (lf 1035933474525855808) (lf 69823216705591) (lf 69823216705591)) (node (lf 57181383442468) (lf 1130494776672829472) (lf 57181383442468) (lf 57181383442468)) (node (lf 139646432886795) (lf 1071938082557460500) (lf 139646432886795) (lf 139646432886795))) (node (node (lf 11476967587) (lf 954862082686779444) (lf 11476967587) (lf 11476967587)) (node (lf 1026937276964839618) (lf 139651667968076) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 110620845065368920025317422) (lf 1130514568956166192) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 1144008871808172056) (lf 8781442903887011250214) (lf 1144008871808172056) (lf 1144008871808172056))))) (node (node (node (node (lf 548883) (lf 102262634922008) (lf 7231979454286396899370) (lf 548883)) (node (lf 12148121765) (lf 954862085102796852) (lf 12148121765) (lf 12148121765)) (node (lf 57729259987013) (lf 981901274113589332) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175194349) (lf 1130514569895690302) (lf 16175194349) (lf 16175194349))) (node (node (lf 95118293049477) (lf 7527082315773431414812) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577771) (lf 1144026463994478646) (lf 130304007577771) (lf 130304007577771)) (node (lf 15101173905) (lf 1080990361923174502) (lf 15101173905) (lf 15101173905)) (node (lf 3187075) (lf 7969732104954111623176) (lf 3187075) (lf 3187075))) (node (node (lf 46732801155093) (lf 85769960898588) (lf 46732801155093) (lf 46732801155093)) (node (lf 3959840787) (lf 123157785346106) (lf 3959840787) (lf 3959840787)) (node (lf 1126021967331868874) (lf 1130534357749841932) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3260743) (lf 7969714092754625363980) (lf 3260743) (lf 3260743))) (node (node (lf 4228112407) (lf 981879284820557868) (lf 4228112407) (lf 4228112407)) (node (lf 35738289045536) (lf 1035944469373550664) (lf 35738289045536) (lf 35738289045536)) (node (lf 135805726941351) (lf 1130507971080994852) (lf 135805726941351) (lf 135805726941351)) (node (lf 116557293224020) (lf 7305793441184017317910) (lf 116557293224020) (lf 116557293224020)))) (node (node (node (lf 1409359877) (lf 139646433034264) (lf 107764488405060) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 9371954894725486215220) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291179273090748661770) (lf 1080980466855444564) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007219) (lf 1103512763877933126) (lf 2007219) (lf 2007219))) (node (node (lf 647215) (lf 85769960472604) (lf 647215) (lf 647215)) (node (lf 3154468903) (lf 17046683702) (lf 3154468903) (lf 3154468903)) (node (lf 14698569923) (lf 1130491476527284232) (lf 14698569923) (lf 14698569923)) (node (lf 3260685) (lf 855785093397463048) (lf 3260685) (lf 3260685))) (node (node (lf 954862087519248516) (lf 918828887084285996) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1098979476296319140) (lf 1144016568390074426) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9371954918371161129118) (lf 1130512368053829652) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3309935) (lf 6493929535256949604372) (lf 3309935) (lf 3309935))) (node (node (lf 35736342732825) (lf 1144008871808679980) (lf 35736342732825) (lf 35736342732825)) (node (lf 13624713411) (lf 119853881704520) (lf 13624713411) (lf 13624713411)) (node (lf 62129454227529) (lf 1103489671985922086) (lf 62129454227529) (lf 62129454227529)) (node (lf 125353386246244) (lf 855785095008075808) (lf 125353386246244) (lf 125353386246244)))) (node (node (node (lf 13221666949) (lf 1026943867054456856) (lf 891817186803892286) (lf 13221666949)) (node (lf 101166882275492) (lf 981886979388424246) (lf 101166882275492) (lf 101166882275492)) (node (lf 42336164282380) (lf 139653412798566) (lf 42336164282380) (lf 42336164282380)) (node (lf 8523817079) (lf 630578721601978376) (lf 8523817079) (lf 8523817079))) (node (node (lf 3288473613) (lf 10469572636) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 1080990361923141686) (lf 1450033) (lf 1450033)) (node (lf 1098997070630109332) (lf 1130514566271811592) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3326231) (lf 8191246156226359771144) (lf 3326231) (lf 3326231))) (node (node (lf 48930482233365) (lf 8265006130714777223212) (lf 48930482233365) (lf 48930482233365)) (node (lf 4161232938) (lf 131954281152576) (lf 4161232938) (lf 4161232938)) (node (lf 7181475939) (lf 1130507970141470742) (lf 7181475939) (lf 7181475939)) (node (lf 1026906486007955484) (lf 7969786154746709934100) (lf 1026906486007955484) (lf 1026906486007955484))) (node (node (lf 123708011454621) (lf 1144013269854765108) (lf 123708011454621) (lf 123708011454621)) (node (lf 55531042086981) (lf 139646433312840) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906480301) (lf 1130512369530224682) (lf 15906480301) (lf 15906480301)) (node (lf 85769020735512) (lf 828753601907441700) (lf 85769020735512) (lf 85769020735512)))) (node (node (node (lf 9740205143287027277830) (lf 139646433427480) (lf 999907975907491910) (lf 9740205143287027277830)) (node (lf 102815948431523) (lf 116553870278710) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731143) (lf 1026943868396666976) (lf 7449731143) (lf 7449731143)) (node (lf 2056429) (lf 7010438362724686807048) (lf 2056429) (lf 2056429))) (node (node (lf 5570207763) (lf 123155772080156) (lf 5570207763) (lf 5570207763)) (node (lf 12953460909) (lf 9371810782835944980538) (lf 12953460909) (lf 12953460909)) (node (lf 12691900407449987481624) (lf 1130494775330652172) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3244331) (lf 7010429357724455305228) (lf 3244331) (lf 3244331))) (node (node (lf 119859250970770) (lf 918828890037256236) (lf 119859250970770) (lf 119859250970770)) (node (lf 106115691405471) (lf 1080969471202246720) (lf 106115691405471) (lf 106115691405471)) (node (lf 130307497435301) (lf 1130507970812559392) (lf 130307497435301) (lf 130307497435301)) (node (lf 102261695397899) (lf 7969714098252183502870) (lf 102261695397899) (lf 102261695397899))) (node (node (lf 12013854883) (lf 1026919677798449204) (lf 12013854883) (lf 12013854883)) (node (lf 8412670172895966150788) (lf 1026932872340865100) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 140203907735759) (lf 138000521297968) (lf 140203907735759) (lf 140203907735759)) (node (lf 1008905279020367896) (lf 909828290939273254) (lf 1008905279020367896) (lf 1008905279020367896))))) (node (node (node (node (lf 1204357) (lf 1026926274868150296) (lf 972878686393663536) (lf 1204357)) (node (lf 15369412773) (lf 12080463924) (lf 15369412773) (lf 15369412773)) (node (lf 57729259986953) (lf 1008922872817385556) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507124990128) (lf 1130534361105285182) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 918820095555379332) (lf 8486313007608072929308) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 130304007577741) (lf 1026937269984591926) (lf 130304007577741) (lf 130304007577741)) (node (lf 123159128408208) (lf 1144040757646000230) (lf 123159128408208) (lf 123159128408208)) (node (lf 3285391) (lf 828753600028393480) (lf 3285391) (lf 3285391))) (node (node (lf 99516339626131) (lf 810742494550982700) (lf 99516339626131) (lf 99516339626131)) (node (lf 12550824099) (lf 1008908578226700346) (lf 12550824099) (lf 12550824099)) (node (lf 12913288357932669026334) (lf 1130493676355878932) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 3195211) (lf 7010528436916257636364) (lf 3195211) (lf 3195211))) (node (node (lf 10805829783) (lf 1008900882584829996) (lf 10805829783) (lf 10805829783)) (node (lf 106115691323553) (lf 1144030862041055304) (lf 106115691323553) (lf 106115691323553)) (node (lf 1108016365720846502) (lf 1130512369127571492) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 15436144742) (lf 8191246163922941165590) (lf 15436144742) (lf 15436144742)))) (node (node (node (lf 2483134469) (lf 14227767320) (lf 108864000032838) (lf 2483134469)) (node (lf 1035923583015338118) (lf 9371972909123995729972) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410416455883) (lf 14630715482) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023603) (lf 1130534361910591562) (lf 2023603) (lf 2023603))) (node (node (lf 1433745) (lf 837755299711893532) (lf 1433745) (lf 1433745)) (node (lf 7449468967) (lf 1144034160575987766) (lf 7449468967) (lf 7449468967)) (node (lf 48933972369429) (lf 1130494775062216712) (lf 48933972369429) (lf 48933972369429)) (node (lf 3244303) (lf 101164197412872) (lf 3244303) (lf 3244303))) (node (node (lf 10256632915856606773254) (lf 1008900880973873196) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1098979476296204436) (lf 12885491776) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 53332690018337) (lf 1130525562193559572) (lf 53332690018337) (lf 53332690018337)) (node (lf 3219847) (lf 8191029990041315360788) (lf 3219847) (lf 3219847))) (node (node (lf 53330676293657) (lf 837768490630168628) (lf 53330676293657) (lf 53330676293657)) (node (lf 14161600707) (lf 123153356161096) (lf 14161600707) (lf 14161600707)) (node (lf 13282196222757368004680) (lf 1130525563401519142) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 126452897874022) (lf 999900283084193824) (lf 126452897874022) (lf 126452897874022)))) (node (node (node (lf 188423) (lf 123153356161048) (lf 972881980096708670) (lf 188423)) (node (lf 101166882259080) (lf 102261695397942) (lf 101166882259080) (lf 101166882259080)) (node (lf 13758980237) (lf 8412724223781565628506) (lf 13758980237) (lf 13758980237)) (node (lf 8523800631) (lf 6272559592575707807752) (lf 8523800631) (lf 8523800631))) (node (node (lf 9731940489) (lf 85769960620060) (lf 9731940489) (lf 9731940489)) (node (lf 62125695672337) (lf 8053932086) (lf 62125695672337) (lf 62125695672337)) (node (lf 1777753) (lf 134699302060040) (lf 1777753) (lf 1777753)) (node (lf 3277089) (lf 8191327221019652587528) (lf 3277089) (lf 3277089))) (node (node (lf 12550660253) (lf 954857684640268332) (lf 12550660253) (lf 12550660253)) (node (lf 12819325099) (lf 8486511185782886891584) (lf 12819325099) (lf 12819325099)) (node (lf 15369789635) (lf 1130512368188047382) (lf 15369789635) (lf 15369789635)) (node (lf 98965106786356) (lf 7305793440084505690132) (lf 98965106786356) (lf 98965106786356))) (node (node (lf 1008911880453079196) (lf 837768494790950964) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 97926681115941660810297348) (lf 116561923440716) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 69826572574827) (lf 138000118644778) (lf 69826572574827) (lf 69826572574827)) (node (lf 810742494416699416) (lf 792723701350400036) (lf 810742494416699416) (lf 810742494416699416)))) (node (node (node (lf 614411) (lf 774704902646890524) (lf 8781650096957661364312) (lf 614411)) (node (lf 102266259734699) (lf 125351037042742) (lf 102266259734699) (lf 102266259734699)) (node (lf 1827023) (lf 1080987063925211232) (lf 1827023) (lf 1827023)) (node (lf 69826975096895) (lf 7969669054559328321544) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1220755) (lf 8412724189696705167388) (lf 1220755) (lf 1220755)) (node (lf 132504104607917) (lf 1026922976333332538) (lf 132504104607917) (lf 132504104607917)) (node (lf 1777876) (lf 1130500272888872972) (lf 1777876) (lf 1777876)) (node (lf 3244337) (lf 7969660049559096819724) (lf 3244337) (lf 3244337))) (node (node (lf 2147721228) (lf 8412670155297269645356) (lf 2147721228) (lf 2147721228)) (node (lf 140200551866543) (lf 9372026958916594040896) (lf 140200551866543) (lf 140200551866543)) (node (lf 9003074083391570215076) (lf 1130514567882424352) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 116553870278663) (lf 7969732112650693017622) (lf 116553870278663) (lf 116553870278663))) (node (node (lf 8338730055520019054755) (lf 1144013269854912564) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027628456416746422278) (lf 112158239965260) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1144046262788341966) (lf 134703463465030) (lf 1144046262788341966) (lf 1144046262788341966)) (node (lf 102258474139672) (lf 1071957877524906022) (lf 102258474139672) (lf 102258474139672)))))) (node (node (node (node (node (lf 286725) (lf 126450682740760) (lf 8191327237512327004198) (lf 286725)) (node (lf 10773132750418740527108) (lf 918833287144243252) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 127007486173379) (lf 123159530176596) (lf 127007486173379) (lf 127007486173379)) (node (lf 1144045712428351662) (lf 138003206307928) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 81000833945388945089052676) (lf 8486276978811053899804) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055131661) (lf 139646433034294) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972615) (lf 9371981942711529554020) (lf 14966972615) (lf 14966972615)) (node (lf 140204310388927) (lf 7231844327605877866504) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14161207443) (lf 9371954881531346681884) (lf 14161207443) (lf 14161207443)) (node (lf 132504104607889) (lf 116560715481146) (lf 132504104607889) (lf 132504104607889)) (node (lf 51683154083914) (lf 1103490769752735756) (lf 51683154083914) (lf 51683154083914)) (node (lf 3350935) (lf 6051207673089068548108) (lf 3350935) (lf 3350935))) (node (node (lf 10537312397) (lf 119858310889516) (lf 10537312397) (lf 10537312397)) (node (lf 9371810785588751483038) (lf 1035940071326974024) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 57731273252903) (lf 1130534359092019232) (lf 57731273252903) (lf 57731273252903)) (node (lf 9060565064) (lf 7305703369191469744150) (lf 9060565064) (lf 9060565064)))) (node (node (node (lf 1597575) (lf 1144019866924613656) (lf 1071953475720249392) (lf 1597575)) (node (lf 8412526040113556504708) (lf 981883681927544884) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663051) (lf 1035944469642133588) (lf 1663051) (lf 1663051)) (node (lf 811059) (lf 134703328591940) (lf 811059) (lf 811059))) (node (node (lf 385041) (lf 864776894657511452) (lf 385041) (lf 385041)) (node (lf 1062944631225090188) (lf 14630469686) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728595) (lf 1103458883646619656) (lf 1728595) (lf 1728595)) (node (lf 3227913) (lf 6494019600652427411464) (lf 3227913) (lf 3227913))) (node (node (lf 117110136348821) (lf 8043591158634331406380) (lf 117110136348821) (lf 117110136348821)) (node (lf 3557179428) (lf 9371972912422530613306) (lf 3557179428) (lf 3557179428)) (node (lf 140202833862863) (lf 1130500273425743892) (lf 140202833862863) (lf 140202833862863)) (node (lf 3277151) (lf 972878683977744396) (lf 3277151) (lf 3277151))) (node (node (lf 1826975) (lf 9371972904725949218860) (lf 1826975) (lf 1826975)) (node (lf 869299194036617376) (lf 868424) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 62129454243941) (lf 137999715991588) (lf 62129454243941) (lf 62129454243941)) (node (lf 983051) (lf 7305649331493499338784) (lf 983051) (lf 983051)))) (node (node (node (lf 10000343173) (lf 1144030862041055256) (lf 999917876880851032) (lf 10000343173)) (node (lf 11879637129) (lf 1144013269855191092) (lf 11879637129) (lf 11879637129)) (node (lf 119860593524939) (lf 15301689444) (lf 119860593524939) (lf 119860593524939)) (node (lf 1859763) (lf 134706147213416) (lf 1859763) (lf 1859763))) (node (node (lf 1433759) (lf 8486367050803601473564) (lf 1433759) (lf 1433759)) (node (lf 16040468655) (lf 1144037459110920246) (lf 16040468655) (lf 16040468655)) (node (lf 46734747664404) (lf 138001058430984) (lf 46734747664404) (lf 46734747664404)) (node (lf 3195157) (lf 855758702970912776) (lf 3195157) (lf 3195157))) (node (node (lf 18143619768341) (lf 7084387488397454164012) (lf 18143619768341) (lf 18143619768341)) (node (lf 531454995955236886) (lf 7822338327135587500096) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 15101321433) (lf 1130491477466808342) (lf 15101321433) (lf 15101321433)) (node (lf 125353386082328) (lf 7969714097152671875092) (lf 125353386082328) (lf 125353386082328))) (node (node (lf 87046201075363972919787536) (lf 981883680853508148) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1613893) (lf 1144039658134208584) (lf 1613893) (lf 1613893)) (node (lf 60480320782378) (lf 1103478677137915946) (lf 60480320782378) (lf 60480320782378)) (node (lf 85765531074584) (lf 7969876233336327274528) (lf 85765531074584) (lf 85765531074584)))) (node (node (node (lf 1368199) (lf 1144039658134208536) (lf 891820485338775620) (lf 1368199)) (node (lf 58826892337187) (lf 954868679756480566) (lf 58826892337187) (lf 58826892337187)) (node (lf 15906480269) (lf 1026940569861783642) (lf 15906480269) (lf 15906480269)) (node (lf 66528373178456) (lf 8191020976244990836744) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 11879456905) (lf 918820093944234012) (lf 11879456905) (lf 11879456905)) (node (lf 11216124835161333678096) (lf 864793387868880954) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 48933972287513) (lf 1130484879725854732) (lf 48933972287513) (lf 48933972287513)) (node (lf 3211559) (lf 5534689831825006821388) (lf 3211559) (lf 3211559))) (node (node (lf 12550660243) (lf 1035922479140896812) (lf 12550660243) (lf 12550660243)) (node (lf 69823350956091) (lf 1026926275271098432) (lf 69823350956091) (lf 69823350956091)) (node (lf 1876069) (lf 137998776467478) (lf 1876069) (lf 1876069)) (node (lf 105557411676171) (lf 891794097059708948) (lf 105557411676171) (lf 105557411676171))) (node (node (lf 2885984291) (lf 8486367063997741006900) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289221) (lf 954875279242330188) (lf 117111747289221) (lf 117111747289221)) (node (lf 69826438324303) (lf 1130511270421233712) (lf 69826438324303) (lf 69826438324303)) (node (lf 1008900880973791256) (lf 1071946878650482724) (lf 1008900880973791256) (lf 1008900880973791256))))) (node (node (node (node (lf 286731) (lf 102259413696536) (lf 972878685991010346) (lf 286731)) (node (lf 15369281699) (lf 8265096207105371308084) (lf 15369281699) (lf 15369281699)) (node (lf 126457663250566) (lf 14228062292) (lf 126457663250566) (lf 126457663250566)) (node (lf 62129789796400) (lf 134706147819630) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 95118293082253) (lf 9371720694350722990108) (lf 95118293082253) (lf 95118293082253)) (node (lf 24741830492172) (lf 1026932871938015286) (lf 24741830492172) (lf 24741830492172)) (node (lf 16174932173) (lf 1080989262948466788) (lf 16174932173) (lf 16174932173)) (node (lf 1148555360443678910) (lf 6272631650169745866760) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 29139004465171) (lf 9371972895929856196636) (lf 29139004465171) (lf 29139004465171)) (node (lf 3959857203) (lf 8855392020763685584954) (lf 3959857203) (lf 3959857203)) (node (lf 14967070931) (lf 1130525561656688652) (lf 14967070931) (lf 14967070931)) (node (lf 3162439) (lf 828750301761896460) (lf 3162439) (lf 3162439))) (node (node (lf 2214846487) (lf 11543707692) (lf 2214846487) (lf 2214846487)) (node (lf 35738356162593) (lf 14227767368) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407143526567) (lf 1103478676735262756) (lf 131407143526567) (lf 131407143526567)) (node (lf 1026937272333533268) (lf 972878684648833046) (lf 1026937272333533268) (lf 1026937272333533268)))) (node (node (node (lf 873787397950718084) (lf 126450682888216) (lf 1071961177267748926) (lf 873787397950718084)) (node (lf 10847144907794593103878) (lf 8486511179185817124916) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 58829979639883) (lf 1080980466318524500) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056437) (lf 1130525565549002822) (lf 2056437) (lf 2056437))) (node (node (lf 385031) (lf 1026906483658768412) (lf 385031) (lf 385031)) (node (lf 3288719399) (lf 868406) (lf 3288719399) (lf 3288719399)) (node (lf 14698586323) (lf 1103464381204840456) (lf 14698586323) (lf 14698586323)) (node (lf 3178765) (lf 7305703361494888349704) (lf 3178765) (lf 3178765))) (node (node (lf 954862087519248530) (lf 810742498980167724) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 101716973740181) (lf 9371981919621785370682) (lf 101716973740181) (lf 101716973740181)) (node (lf 1144037465621479630) (lf 1130507970007253012) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3309929) (lf 891789699013197836) (lf 3309929) (lf 3309929))) (node (node (lf 1318945) (lf 9371981911925203976236) (lf 1318945) (lf 1318945)) (node (lf 5033730115) (lf 1008926169741606984) (lf 5033730115) (lf 5033730115)) (node (lf 62129454243913) (lf 134702523793446) (lf 62129454243913) (lf 62129454243913)) (node (lf 123154362990688) (lf 7305676353091263610912) (lf 123154362990688) (lf 123154362990688)))) (node (node (node (lf 11074117765) (lf 16107044888) (lf 7305793463174249873470) (lf 11074117765)) (node (lf 12416491657) (lf 102259413696566) (lf 12416491657) (lf 12416491657)) (node (lf 42336231399437) (lf 15435907174) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007253) (lf 6272523563778688778248) (lf 2007253) (lf 2007253))) (node (node (lf 1187857) (lf 9371810766343270563868) (lf 1187857) (lf 1187857)) (node (lf 12819226791) (lf 125352379449398) (lf 12819226791) (lf 12819226791)) (node (lf 117112149942421) (lf 1103490769484300296) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227927) (lf 882780300735184904) (lf 3227927) (lf 3227927))) (node (node (lf 48930482233367) (lf 7822284272944942678060) (lf 48930482233367) (lf 48930482233367)) (node (lf 34638576115755) (lf 954868682172563520) (lf 34638576115755) (lf 34638576115755)) (node (lf 123709958062240) (lf 1130500273559961622) (lf 123709958062240) (lf 123709958062240)) (node (lf 810733703893778460) (lf 828753600833699860) (lf 810733703893778460) (lf 810733703893778460))) (node (node (lf 123708011454623) (lf 98963160481844) (lf 123708011454623) (lf 123708011454623)) (node (lf 46734412161093) (lf 1144040757645852744) (lf 46734412161093) (lf 46734412161093)) (node (lf 16175177901) (lf 1103489672254357546) (lf 16175177901) (lf 16175177901)) (node (lf 10469212184) (lf 8191327234213792120864) (lf 10469212184) (lf 10469212184)))) (node (node (node (lf 79791760533807327459983364) (lf 8053932056) (lf 909835983359918150) (lf 79791760533807327459983364)) (node (lf 90068884478223274941366282) (lf 105560230330422) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989323) (lf 1144034160576118874) (lf 6375989323) (lf 6375989323)) (node (lf 2089211) (lf 6272568599774962565128) (lf 2089211) (lf 2089211))) (node (node (lf 1450129) (lf 954848890023739420) (lf 1450129) (lf 1450129)) (node (lf 12953460911) (lf 8486367067296275890234) (lf 12953460911) (lf 12953460911)) (node (lf 66526963769369) (lf 1103472078054785036) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326247) (lf 6272559594774731063308) (lf 3326247) (lf 3326247))) (node (node (lf 119857371906194) (lf 7822338316140471222316) (lf 119857371906194) (lf 119857371906194)) (node (lf 96111964126363120197550110) (lf 8855473088855513284672) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 55531914428452) (lf 1130496975696117792) (lf 55531914428452) (lf 55531914428452)) (node (lf 864793387331960843) (lf 828750302432985110) (lf 864793387331960843) (lf 864793387331960843))) (node (node (lf 12013838499) (lf 12080185396) (lf 12013838499) (lf 12013838499)) (node (lf 954875284410613892) (lf 8486511192379956658252) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 140203907735783) (lf 1103500667773452336) (lf 140203907735783) (lf 140203907735783)) (node (lf 98959670804504) (lf 855785095410728998) (lf 98959670804504) (lf 98959670804504))))) (node (node (node (node (lf 548899) (lf 1144016568389681176) (lf 7969849217236121141290) (lf 548899)) (node (lf 11611185285) (lf 9371900851529957670964) (lf 11611185285) (lf 11611185285)) (node (lf 40136939708425) (lf 981901275053113428) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507192107185) (lf 1130522266477199422) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 112711552835717) (lf 7822230220953321111580) (lf 112711552835717) (lf 112711552835717)) (node (lf 95119232770189) (lf 14227767350) (lf 95119232770189) (lf 95119232770189)) (node (lf 16174915729) (lf 126451891126374) (lf 16174915729) (lf 16174915729)) (node (lf 3195139) (lf 738665112659066888) (lf 3195139) (lf 3195139))) (node (node (lf 46732801187861) (lf 1144000075715657756) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550840499) (lf 12483231802) (lf 12550840499) (lf 12550840499)) (node (lf 1826911) (lf 1130485979774369812) (lf 1826911) (lf 1826911)) (node (lf 3293511) (lf 7969732107153134878732) (lf 3293511) (lf 3293511))) (node (node (lf 6375596055) (lf 9371927868729675431980) (lf 6375596055) (lf 6375596055)) (node (lf 4362469408) (lf 116555346772040) (lf 4362469408) (lf 4362469408)) (node (lf 131407143297191) (lf 1103489671851704356) (lf 131407143297191) (lf 131407143297191)) (node (lf 1144030862645379156) (lf 8191237156723686408214) (lf 1144030862645379156) (lf 1144030862645379156)))) (node (node (node (lf 2483101701) (lf 13690830872) (lf 909835988728627270) (lf 2483101701)) (node (lf 11745419427) (lf 8486529193584326639668) (lf 11745419427) (lf 11745419427)) (node (lf 99740291233317385855918090) (lf 9372026969911710318676) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056439) (lf 1130534361642156102) (lf 2056439) (lf 2056439))) (node (node (lf 81605370723245044590002182) (lf 1144000075715231772) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243499) (lf 119853881704502) (lf 4228243499) (lf 4228243499)) (node (lf 14698569875) (lf 1103472077786349576) (lf 14698569875) (lf 14698569875)) (node (lf 3293453) (lf 882806691161735176) (lf 3293453) (lf 3293453))) (node (node (lf 84022336846697872777953286) (lf 954857684640120876) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1098979476296319124) (lf 1080966173204283450) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1144037465621381278) (lf 1130514567077117972) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3342703) (lf 828744804740546580) (lf 3342703) (lf 3342703))) (node (node (lf 53328528777241) (lf 1080958476622889004) (lf 53328528777241) (lf 53328528777241)) (node (lf 14161584323) (lf 1080983764853276744) (lf 14161584323) (lf 14161584323)) (node (lf 66527500738633) (lf 1103490771497566246) (lf 66527500738633) (lf 66527500738633)) (node (lf 1144039658738401380) (lf 882806692772347936) (lf 1144039658738401380) (lf 1144039658738401380)))) (node (node (node (lf 13221798021) (lf 1035951066443415576) (lf 7969903271426765963326) (lf 13221798021)) (node (lf 96768164659336) (lf 1008908577555300406) (lf 96768164659336) (lf 96768164659336)) (node (lf 5167939596) (lf 983146) (lf 5167939596) (lf 5167939596)) (node (lf 8121147495) (lf 5534689829625983565832) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214731785) (lf 981870486714122268) (lf 2214731785) (lf 2214731785)) (node (lf 35737416622125) (lf 126451891093558) (lf 35737416622125) (lf 35737416622125)) (node (lf 9002984002601856041108) (lf 1103500665089097736) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3178785) (lf 891787499989942280) (lf 3178785) (lf 3178785))) (node (node (lf 48929945329673) (lf 864785693569187884) (lf 48929945329673) (lf 48929945329673)) (node (lf 3959832618) (lf 12885884992) (lf 3959832618) (lf 3959832618)) (node (lf 6778806339) (lf 1103489670912180246) (lf 6778806339) (lf 6778806339)) (node (lf 85770967531548) (lf 855785094202769428) (lf 85770967531548) (lf 85770967531548))) (node (node (lf 123708011454609) (lf 102266661453876) (lf 123708011454609) (lf 123708011454609)) (node (lf 55531042021381) (lf 131949449314376) (lf 55531042021381) (lf 55531042021381)) (node (lf 1080994217999302828) (lf 1130514568553513002) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 1080949679992307736) (lf 7969759141945038684196) (lf 1080949679992307736) (lf 1080949679992307736)))) (node (node (node (lf 79174032212100) (lf 6641602571436743295004) (lf 1071965570348154950) (lf 79174032212100)) (node (lf 102816082649251) (lf 589878) (lf 102816082649251) (lf 102816082649251)) (node (lf 7449862223) (lf 1035951067651424352) (lf 7449862223) (lf 7449862223)) (node (lf 2007277) (lf 7231799291609604079624) (lf 2007277) (lf 2007277))) (node (node (lf 3422740499) (lf 125354795368476) (lf 3422740499) (lf 3422740499)) (node (lf 11879686289) (lf 954865381221662778) (lf 11879686289) (lf 11879686289)) (node (lf 15034163412) (lf 1103475376589717516) (lf 15034163412) (lf 15034163412)) (node (lf 3309867) (lf 7231790286609372577804) (lf 3309867) (lf 3309867))) (node (node (lf 1286173) (lf 9371864818334892130348) (lf 1286173) (lf 1286173)) (node (lf 140200686117051) (lf 105561170198592) (lf 140200686117051) (lf 140200686117051)) (node (lf 1099008066820260036) (lf 1103489671583268896) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 105560230330375) (lf 720658410730946582) (lf 105560230330375) (lf 105560230330375))) (node (node (lf 15235080355) (lf 1035926877187407924) (lf 15235080355) (lf 15235080355)) (node (lf 1026937276964839556) (lf 1026932873280389196) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 140203907735727) (lf 1130534360165761072) (lf 140203907735727) (lf 140203907735727)) (node (lf 1026919677798285336) (lf 972878685722574886) (lf 1026919677798285336) (lf 1026919677798285336))))) (node (node (node (node (lf 1335429) (lf 1035933474257109016) (lf 1071957878195994672) (lf 1335429)) (node (lf 15369281669) (lf 131953475846196) (lf 15369281669) (lf 15369281669)) (node (lf 57730333745221) (lf 8486529211176512684116) (lf 57730333745221) (lf 57730333745221)) (node (lf 974947) (lf 1103490773510832196) (lf 974947) (lf 974947))) (node (node (lf 918828891648401540) (lf 810733701947621404) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 130303739076749) (lf 1035944469373550646) (lf 130303739076749) (lf 130303739076749)) (node (lf 131955221430416) (lf 131949449314410) (lf 131955221430416) (lf 131955221430416)) (node (lf 3293443) (lf 7231871349203642138632) (lf 3293443) (lf 3293443))) (node (node (lf 117108525670547) (lf 810742495758942252) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550824083) (lf 1008908579166224442) (lf 12550824083) (lf 12550824083)) (node (lf 105785658228184424664121374) (lf 1103473178103300116) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244363) (lf 7969759128750899150860) (lf 3244363) (lf 3244363))) (node (node (lf 12819112095) (lf 8486529189186280128556) (lf 12819112095) (lf 12819112095)) (node (lf 106115288670369) (lf 14630469704) (lf 106115288670369) (lf 106115288670369)) (node (lf 1071983720075411622) (lf 1130514568150859812) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 15435874315) (lf 891795196571336726) (lf 15435874315) (lf 15435874315)))) (node (node (node (lf 4630618117) (lf 1026937269984591896) (lf 1071965575314260038) (lf 4630618117)) (node (lf 11879637157) (lf 1035926877456089140) (lf 11879637157) (lf 11879637157)) (node (lf 120410282221763) (lf 125359358771296) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056419) (lf 134704670769240) (lf 2056419) (lf 2056419))) (node (node (lf 1695889) (lf 9371783744745506291740) (lf 1695889) (lf 1695889)) (node (lf 7449600047) (lf 1026943867054456886) (lf 7449600047) (lf 7449600047)) (node (lf 46734814781461) (lf 1103475376321282056) (lf 46734814781461) (lf 46734814781461)) (node (lf 3260687) (lf 1071957875511640072) (lf 3260687) (lf 3260687))) (node (node (lf 86871553228934) (lf 1026915279751790636) (lf 86871553228934) (lf 86871553228934)) (node (lf 30239992635415) (lf 1008911876090298432) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510329944) (lf 134700107366420) (lf 6510329944) (lf 6510329944)) (node (lf 85770966892568) (lf 675621314945531924) (lf 85770966892568) (lf 85770966892568))) (node (node (lf 53330676293649) (lf 98960878780468) (lf 53330676293649) (lf 53330676293649)) (node (lf 15235342531) (lf 1035953265466703944) (lf 15235342531) (lf 15235342531)) (node (lf 61030076604459) (lf 134701315325990) (lf 61030076604459) (lf 61030076604459)) (node (lf 131950455947370) (lf 101165808025632) (lf 131950455947370) (lf 131950455947370)))) (node (node (node (lf 319495) (lf 1144037459110920216) (lf 8781623061066245931070) (lf 319495)) (node (lf 1400875) (lf 102262634922038) (lf 1400875) (lf 1400875)) (node (lf 130305886871749) (lf 1008926170412744794) (lf 130305886871749) (lf 130305886871749)) (node (lf 7986798647) (lf 6493920521460625080328) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805715085) (lf 1144000075715379228) (lf 10805715085) (lf 10805715085)) (node (lf 62126769446929) (lf 139646433312822) (lf 62126769446929) (lf 62126769446929)) (node (lf 53332287332425) (lf 137997836943368) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293473) (lf 972852293282758664) (lf 3293473) (lf 3293473))) (node (node (lf 14698143901) (lf 11543314476) (lf 14698143901) (lf 14698143901)) (node (lf 12550824107) (lf 1008911876761583680) (lf 12550824107) (lf 12550824107)) (node (lf 15369789603) (lf 1130514567211335702) (lf 15369789603) (lf 15369789603)) (node (lf 954862086109429812) (lf 7969876226739257507860) (lf 954862086109429812) (lf 954862086109429812))) (node (node (lf 1008911880453079184) (lf 7822284277342989189172) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 117111747289283) (lf 8412670172889455689804) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129856929871) (lf 1130534359763107882) (lf 62129856929871) (lf 62129856929871)) (node (lf 94561624227864) (lf 101166076461092) (lf 94561624227864) (lf 94561624227864)))) (node (node (node (lf 1155085) (lf 7527046286976412385308) (lf 1071975465952804952) (lf 1155085)) (node (lf 102266125508770) (lf 126450682888246) (lf 102266125508770) (lf 102266125508770)) (node (lf 1958095) (lf 1144037459111116896) (lf 1958095) (lf 1958095)) (node (lf 69826438225983) (lf 8191029983444245594120) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12013707411) (lf 8486511165991677591580) (lf 12013707411) (lf 12013707411)) (node (lf 132503030833297) (lf 1080966172667084858) (lf 132503030833297) (lf 132503030833297)) (node (lf 1835225) (lf 134702523580428) (lf 1835225) (lf 1835225)) (node (lf 3260721) (lf 8191020978444014092300) (lf 3260721) (lf 3260721))) (node (node (lf 1946320908) (lf 8486457131592242069548) (lf 1946320908) (lf 1946320908)) (node (lf 140200551866527) (lf 1144019866925072448) (lf 140200551866527) (lf 140200551866527)) (node (lf 1099008066820014244) (lf 1130522264463933472) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 116557292929096) (lf 828753600967917590) (lf 116557292929096) (lf 116557292929096))) (node (node (lf 1351717) (lf 7822338320538517733428) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 1144026463994724428) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1144046262788341934) (lf 138001998348358) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 105557411676184) (lf 882796793409601574) (lf 105557411676184) (lf 105557411676184)))))) (node (node (node (node (node (lf 548869) (lf 8053506072) (lf 1071947978162110502) (lf 548869)) (node (lf 10773348923200854310916) (lf 918833288083767348) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 113263053914246) (lf 125358553464916) (lf 113263053914246) (lf 113263053914246)) (node (lf 1974385) (lf 138003608961118) (lf 1974385) (lf 1974385))) (node (node (lf 81000834017446539126980612) (lf 774704904928591900) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 954875276826345526) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714439) (lf 1080989262411546724) (lf 16040714439) (lf 16040714439)) (node (lf 140204310257855) (lf 7305631303900850290696) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1466515) (lf 8486529180390187106332) (lf 1466515) (lf 1466515)) (node (lf 8855301943827497320592) (lf 8265096210403906191418) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6308978770) (lf 1130512367516958732) (lf 6308978770) (lf 6308978770)) (node (lf 3195205) (lf 6272568601973985820684) (lf 3195205) (lf 3195205))) (node (node (lf 88521223348365) (lf 123156845821996) (lf 88521223348365) (lf 88521223348365)) (node (lf 1144019871287591070) (lf 1080976068271767624) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 56631493189671) (lf 1130494776941264932) (lf 56631493189671) (lf 56631493189671)) (node (lf 9060679752) (lf 7969786155846221561878) (lf 9060679752) (lf 9060679752)))) (node (node (node (lf 1335443) (lf 116553870278680) (lf 909831590682116158) (lf 1335443)) (node (lf 1368103) (lf 981883682867068980) (lf 1368103) (lf 1368103)) (node (lf 58829174317131) (lf 8855473099850629562452) (lf 58829174317131) (lf 58829174317131)) (node (lf 679987) (lf 1130534361507938372) (lf 679987) (lf 679987))) (node (node (lf 647185) (lf 85766739247132) (lf 647185) (lf 647185)) (node (lf 1062946280693858444) (lf 15033172022) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6107603027) (lf 1130480481410842632) (lf 6107603027) (lf 6107603027)) (node (lf 3260681) (lf 7305676339897124077576) (lf 3260681) (lf 3260681))) (node (node (lf 117110136283269) (lf 8412526040109193527340) (lf 117110136283269) (lf 117110136283269)) (node (lf 3557179412) (lf 1035930175990972474) (lf 3557179412) (lf 3557179412)) (node (lf 140202833862815) (lf 134702523645972) (lf 140202833862815) (lf 140202833862815)) (node (lf 3318163) (lf 1071957875780075532) (lf 3318163) (lf 3318163))) (node (node (lf 12819095703) (lf 1035922479409578028) (lf 12819095703) (lf 12819095703)) (node (lf 106115221553312) (lf 16107044936) (lf 106115221553312) (lf 106115221553312)) (node (lf 66527500755045) (lf 1130534359360454692) (lf 66527500755045) (lf 66527500755045)) (node (lf 1035951068658057312) (lf 828753601639006240) (lf 1035951068658057312) (lf 1035951068658057312)))) (node (node (node (lf 11074084997) (lf 15033171992) (lf 118759604682840) (lf 11074084997)) (node (lf 12416508041) (lf 1080962874669400116) (lf 12416508041) (lf 12416508041)) (node (lf 119860459299010) (lf 131956697071716) (lf 119860459299010) (lf 119860459299010)) (node (lf 1728691) (lf 5460866824533992112136) (lf 1728691) (lf 1728691))) (node (node (lf 1695903) (lf 864776897476165660) (lf 1695903) (lf 1695903)) (node (lf 11745452199) (lf 1035953265466703926) (lf 11745452199) (lf 11745452199)) (node (lf 48384216432660) (lf 1103486371437723656) (lf 48384216432660) (lf 48384216432660)) (node (lf 3227925) (lf 7305793433487435923464) (lf 3227925) (lf 3227925))) (node (node (lf 13745439023113) (lf 837764095804915756) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526453) (lf 918839885153534016) (lf 12953526453) (lf 12953526453)) (node (lf 123710025179297) (lf 1130493676490096662) (lf 123710025179297) (lf 123710025179297)) (node (lf 126452897726488) (lf 720657311219318804) (lf 126452897726488) (lf 126452897726488))) (node (node (lf 87046201075363972785569808) (lf 1008905279020384308) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 42336097181763) (lf 126450951569480) (lf 42336097181763) (lf 42336097181763)) (node (lf 58830449360938) (lf 1130500274902138922) (lf 58830449360938) (lf 58830449360938)) (node (lf 85766739034136) (lf 8191237162221244547104) (lf 85766739034136) (lf 85766739034136)))) (node (node (node (lf 1630343) (lf 1080990361923141656) (lf 972885278631592004) (lf 1630343)) (node (lf 58827831877675) (lf 981890277923356726) (lf 58827831877675) (lf 58827831877675)) (node (lf 1062962225558880396) (lf 9371972930014716657754) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8121139304) (lf 666607518621007880) (lf 8121139304) (lf 8121139304))) (node (node (lf 1187977) (lf 116558702215196) (lf 1187977) (lf 1187977)) (node (lf 11879702701) (lf 7822284280641524072506) (lf 11879702701) (lf 11879702701)) (node (lf 66526426865689) (lf 1103464381473275916) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227943) (lf 5903624713299868942348) (lf 3227943) (lf 3227943))) (node (node (lf 14698373279) (lf 1080958476085690412) (lf 14698373279) (lf 14698373279)) (node (lf 35738356211759) (lf 1026926276210622528) (lf 35738356211759) (lf 35738356211759)) (node (lf 57731139018789) (lf 1130534358420930582) (lf 57731139018789) (lf 57731139018789)) (node (lf 9060286518) (lf 972858890352525332) (lf 9060286518) (lf 9060286518))) (node (node (lf 2886000675) (lf 864790092555223092) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311429) (lf 9371900864724097204300) (lf 125907840311429) (lf 125907840311429)) (node (lf 69826438291535) (lf 1103490772168654896) (lf 69826438291535) (lf 69826438291535)) (node (lf 1035922479140667416) (lf 828755801064947750) (lf 1035922479140667416) (lf 1035922479140667416))))) (node (node (node (node (lf 548875) (lf 12482723864) (lf 101166479114282) (lf 548875)) (node (lf 125905692565667) (lf 8412670159695316156468) (lf 125905692565667) (lf 125905692565667)) (node (lf 1035941177349128326) (lf 139652204838996) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584202800) (lf 138004682702958) (lf 7584202800) (lf 7584202800))) (node (node (lf 112710479126669) (lf 810733698457960476) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390292645) (lf 112157300195382) (lf 97318390292645) (lf 97318390292645)) (node (lf 16175079631) (lf 9372026978707803340900) (lf 16175079631) (lf 16175079631)) (node (lf 1148555360443547838) (lf 6493992579054663139336) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 29139004497941) (lf 1035913683316555804) (lf 29139004497941) (lf 29139004497941)) (node (lf 3557187603) (lf 954865383637680186) (lf 3557187603) (lf 3557187603)) (node (lf 14967070923) (lf 134699570495500) (lf 14967070923) (lf 14967070923)) (node (lf 3211591) (lf 7231844329804901122060) (lf 3211591) (lf 3211591))) (node (node (lf 4228128799) (lf 139649520484396) (lf 4228128799) (lf 4228128799)) (node (lf 4362584112) (lf 1008922871206674504) (lf 4362584112) (lf 4362584112)) (node (lf 127008828350631) (lf 1130500274499485732) (lf 127008828350631) (lf 127008828350631)) (node (lf 1035944471588290644) (lf 101165136936982) (lf 1035944471588290644) (lf 1035944471588290644)))) (node (node (node (lf 1089541) (lf 131948912115736) (lf 909834889216999492) (lf 1089541)) (node (lf 10847144912192639614982) (lf 1008905279691817012) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 58829979607107) (lf 116556286476372) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007267) (lf 134703462809670) (lf 2007267) (lf 2007267))) (node (node (lf 385055) (lf 1035913683047727132) (lf 385055) (lf 385055)) (node (lf 4228259887) (lf 16107044918) (lf 4228259887) (lf 4228259887)) (node (lf 14295916739) (lf 1130485978969063432) (lf 14295916739) (lf 14295916739)) (node (lf 3195149) (lf 7969786148149640167432) (lf 3195149) (lf 3195149))) (node (node (lf 954862087049461892) (lf 864785690750533676) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 99517816152213) (lf 1080966172667363386) (lf 99517816152213) (lf 99517816152213)) (node (lf 1008928926708908190) (lf 1103489670777962516) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3342697) (lf 1071933684510949388) (lf 3342697) (lf 3342697))) (node (node (lf 35736342749209) (lf 1080958476085968940) (lf 35736342749209) (lf 35736342749209)) (node (lf 5033746499) (lf 1026940568519524424) (lf 5033746499) (lf 5033746499)) (node (lf 66527500755017) (lf 138001058676774) (lf 66527500755017) (lf 66527500755017)) (node (lf 1035953267681312868) (lf 7305703374689027883040) (lf 1035953267681312868) (lf 1035953267681312868)))) (node (node (node (lf 13221601413) (lf 983064) (lf 7969876249829001691198) (lf 13221601413)) (node (lf 12416589961) (lf 918836583665713206) (lf 12416589961) (lf 12416589961)) (node (lf 5167988804) (lf 131956831289446) (lf 5167988804) (lf 5167988804)) (node (lf 2007221) (lf 6493884492663606050824) (lf 2007221) (lf 2007221))) (node (node (lf 1140957193) (lf 918820090991411228) (lf 1140957193) (lf 1140957193)) (node (lf 16040452263) (lf 1144039658134208566) (lf 16040452263) (lf 16040452263)) (node (lf 119311307415701) (lf 1130512367248523272) (lf 119311307415701) (lf 119311307415701)) (node (lf 3277079) (lf 7453376393276635529224) (lf 3277079) (lf 3277079))) (node (node (lf 48929945346057) (lf 105564659515436) (lf 48929945346057) (lf 48929945346057)) (node (lf 34088820293674) (lf 9371900858127027437632) (lf 34088820293674) (lf 34088820293674)) (node (lf 1859683) (lf 134702523662358) (lf 1859683) (lf 1859683)) (node (lf 85770967105564) (lf 6494019607249497178132) (lf 85770967105564) (lf 85770967105564))) (node (node (lf 106113677893777) (lf 1080962874132054068) (lf 106113677893777) (lf 106113677893777)) (node (lf 55530505183301) (lf 131948912394312) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906676941) (lf 1130511270018580522) (lf 15906676941) (lf 15906676941)) (node (lf 1026906483658555416) (lf 972865487422292000) (lf 1026906483658555416) (lf 1026906483658555416)))) (node (node (node (lf 9740205138888510980100) (lf 139646433312792) (lf 8781560015069509140550) (lf 9740205138888510980100)) (node (lf 90068884532267569981440010) (lf 105561169854518) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731147) (lf 1144034160576233562) (lf 7449731147) (lf 7449731147)) (node (lf 2056411) (lf 6493929528659879837704) (lf 2056411) (lf 2056411))) (node (node (lf 1204243) (lf 954848890963263516) (lf 1204243) (lf 1204243)) (node (lf 16174686383) (lf 864793390150582330) (lf 16174686383) (lf 16174686383)) (node (lf 66526426767385) (lf 1130493675819008012) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162411) (lf 6493920523659648335884) (lf 3162411) (lf 3162411))) (node (node (lf 119859250970780) (lf 8412634126500250615852) (lf 119859250970780) (lf 119859250970780)) (node (lf 96114251522628260181950494) (lf 1035933475465379904) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 57181383196708) (lf 1130500274231050272) (lf 57181383196708) (lf 57181383196708)) (node (lf 102261695397895) (lf 7231844335302459260950) (lf 102261695397895) (lf 102261695397895))) (node (node (lf 15235063971) (lf 981883680853655604) (lf 15235063971) (lf 15235063971)) (node (lf 1026932878448541828) (lf 1008918474770874444) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 132507192058063) (lf 1130525564072607792) (lf 132507192058063) (lf 132507192058063)) (node (lf 98960878764056) (lf 882806693175001126) (lf 98960878764056) (lf 98960878764056))))) (node (node (node (node (lf 77978150488493595035746308) (lf 12885426200) (lf 855777394668585002) (lf 77978150488493595035746308)) (node (lf 15369347237) (lf 119858847760436) (lf 15369347237) (lf 15369347237)) (node (lf 57730333745223) (lf 8412724220483030745172) (lf 57730333745223) (lf 57730333745223)) (node (lf 16175194289) (lf 1130525565012131902) (lf 16175194289) (lf 16175194289))) (node (node (lf 112711552966797) (lf 8264952078723155656732) (lf 112711552966797) (lf 112711552966797)) (node (lf 130303739125925) (lf 981901273039798326) (lf 130303739125925) (lf 130303739125925)) (node (lf 16175079569) (lf 1080990362460094566) (lf 16175079569) (lf 16175079569)) (node (lf 3252619) (lf 8781388844198808289288) (lf 3252619) (lf 3252619))) (node (node (lf 83417800140907063963435012) (lf 1080949680529866780) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12148170915) (lf 981886980462428218) (lf 12148170915) (lf 12148170915)) (node (lf 69825498701915) (lf 1130491477332590612) (lf 69825498701915) (lf 69825498701915)) (node (lf 3342663) (lf 738667311682322444) (lf 3342663) (lf 3342663))) (node (node (lf 6375858207) (lf 8486511174787770613804) (lf 6375858207) (lf 6375858207)) (node (lf 106115691389105) (lf 1080980466318344264) (lf 106115691389105) (lf 106115691389105)) (node (lf 135805189808295) (lf 1130511269615927332) (lf 135805189808295) (lf 135805189808295)) (node (lf 15033491552) (lf 882787997316579350) (lf 15033491552) (lf 15033491552)))) (node (node (node (lf 4630585349) (lf 1035940071326973976) (lf 972886383511928902) (lf 4630585349)) (node (lf 15503515811) (lf 1026919678201331764) (lf 15503515811) (lf 15503515811)) (node (lf 99740291233317385788735498) (lf 1144030862041350228) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023651) (lf 1130525565817438282) (lf 2023651) (lf 2023651))) (node (node (lf 1187975) (lf 7084387479601361141788) (lf 1187975) (lf 1187975)) (node (lf 7449468971) (lf 1080983764853276726) (lf 7449468971) (lf 7449468971)) (node (lf 981901281160872082) (lf 1130493675550572552) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3162383) (lf 891813890416492552) (lf 3162383) (lf 3162383))) (node (node (lf 10256524826167014998022) (lf 11543167020) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 9002839869819446395028) (lf 1144016568390189114) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1144036915530023070) (lf 1130522263658627092) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3252619) (lf 7305586274501646270484) (lf 3252619) (lf 3252619))) (node (node (lf 53330676293661) (lf 9372026947921477763116) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235326147) (lf 119854821228616) (lf 15235326147) (lf 15235326147)) (node (lf 66528037642313) (lf 1130512369261789222) (lf 66528037642313) (lf 66528037642313)) (node (lf 126452897759334) (lf 891813892027105312) (lf 126452897759334) (lf 126452897759334)))) (node (node (node (lf 1105927) (lf 123152416636952) (lf 909831585313407038) (lf 1105927)) (node (lf 101166211170440) (lf 1026922976333217846) (lf 101166211170440) (lf 101166211170440)) (node (lf 13758980293) (lf 16107110512) (lf 13758980293) (lf 13758980293)) (node (lf 8121147447) (lf 5903624711100845686792) (lf 8121147447) (lf 8121147447))) (node (node (lf 3288473609) (lf 1008892084880998428) (lf 3288473609) (lf 3288473609)) (node (lf 35737416605713) (lf 1144040757645852726) (lf 35737416605713) (lf 35737416605713)) (node (lf 1098995421161226388) (lf 1130522262853320712) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3211553) (lf 8781541966586139164680) (lf 3211553) (lf 3211553))) (node (node (lf 48930482233353) (lf 864785694508711980) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015911276715) (lf 9371927879724791709760) (lf 105015911276715) (lf 105015911276715)) (node (lf 7181492323) (lf 1130511268676403222) (lf 7181492323) (lf 7181492323)) (node (lf 85770967646236) (lf 972878684514615316) (lf 85770967646236) (lf 85770967646236))) (node (node (lf 864779649745649808) (lf 8412553066105004310580) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 97926090784102505085681668) (lf 1144046255204073544) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1957999) (lf 1130525563669954602) (lf 1957999) (lf 1957999)) (node (lf 85769960259608) (lf 765702103586127908) (lf 85769960259608) (lf 85769960259608)))) (node (node (node (lf 106507) (lf 774704901438930972) (lf 8191327257303536304202) (lf 106507)) (node (lf 837765199746654370) (lf 119852807815222) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1695947) (lf 123153356243040) (lf 1695947) (lf 1695947)) (node (lf 16779215084) (lf 7305586267904576503816) (lf 16779215084) (lf 16779215084))) (node (node (lf 5570224147) (lf 10469851164) (lf 5570224147) (lf 5570224147)) (node (lf 16174686381) (lf 12482838586) (lf 16174686381) (lf 16174686381)) (node (lf 15034163412) (lf 1130496974353940492) (lf 15034163412) (lf 15034163412)) (node (lf 3178801) (lf 7305577262904345001996) (lf 3178801) (lf 3178801))) (node (node (lf 18143888187405) (lf 116559775957036) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200686117039) (lf 1144019866924957760) (lf 140200686117039) (lf 140200686117039)) (node (lf 1099008066820260004) (lf 1103490771094913056) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 105562176946240) (lf 6272631657866327261206) (lf 105562176946240) (lf 105562176946240))) (node (node (lf 12013887651) (lf 1080962874132201524) (lf 12013887651) (lf 12013887651)) (node (lf 1630279) (lf 9371972922318135263308) (lf 1630279) (lf 1630279)) (node (lf 140203773452495) (lf 138001461477438) (lf 140203773452495) (lf 140203773452495)) (node (lf 98964099989528) (lf 999900283486847014) (lf 98964099989528) (lf 98964099989528))))) (node (node (node (node (lf 1597573) (lf 105560230330392) (lf 7969849220534656024624) (lf 1597573)) (node (lf 125906229502117) (lf 12080578612) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166948361) (lf 1026937270387376212) (lf 48933166948361) (lf 48933166948361)) (node (lf 974931) (lf 1130512371275055172) (lf 974931) (lf 974931))) (node (node (lf 918828892453732493) (lf 810733702887145500) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 792728653582860428) (lf 116555346772022) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1080987069697327248) (lf 1144046255204073578) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 3318163) (lf 7305658325498614562824) (lf 3318163) (lf 3318163))) (node (node (lf 117110136283283) (lf 7527082324569524437036) (lf 117110136283283) (lf 117110136283283)) (node (lf 837768498751226002) (lf 1026922976736215098) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 12913288357932668928030) (lf 1130494775867523092) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3178841) (lf 765688909446594572) (lf 3178841) (lf 3178841))) (node (node (lf 14966595743) (lf 1026915280154820652) (lf 14966595743) (lf 14966595743)) (node (lf 106115624272048) (lf 15033172040) (lf 106115624272048) (lf 106115624272048)) (node (lf 1108012517094375590) (lf 1103500666968145956) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 16107233392) (lf 8191327228716233981974) (lf 16107233392) (lf 16107233392)))) (node (node (node (lf 2483200005) (lf 1035944469373550616) (lf 972888582535184458) (lf 2483200005)) (node (lf 12416508069) (lf 8855473082258443518004) (lf 12416508069) (lf 12416508069)) (node (lf 120410416439491) (lf 15033253984) (lf 120410416439491) (lf 120410416439491)) (node (lf 2056403) (lf 1130534362850115672) (lf 2056403) (lf 2056403))) (node (node (lf 1302663) (lf 7822284264148849655836) (lf 1302663) (lf 1302663)) (node (lf 11879702699) (lf 1035951066443415606) (lf 11879702699) (lf 11879702699)) (node (lf 48933972254741) (lf 1130496974085505032) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293455) (lf 7231979435594699227144) (lf 3293455) (lf 3293455))) (node (node (lf 86871553228934) (lf 94565113970732) (lf 86871553228934) (lf 86871553228934)) (node (lf 34638307581975) (lf 1080969471201968192) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332622901280) (lf 137998642249748) (lf 53332622901280) (lf 53332622901280)) (node (lf 4832034823) (lf 828750302298767380) (lf 4832034823) (lf 4832034823))) (node (node (lf 87045020344130017658339344) (lf 918833285130797108) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14161633475) (lf 125351439925320) (lf 14161633475) (lf 14161633475)) (node (lf 58830516477995) (lf 137999850209318) (lf 58830516477995) (lf 58830516477995)) (node (lf 139647037456490) (lf 7305766425083811184672) (lf 139647037456490) (lf 139647037456490)))) (node (node (node (lf 581639) (lf 125351439925272) (lf 1071961172301643838) (lf 581639)) (node (lf 25841543503907) (lf 1144016568389681206) (lf 25841543503907) (lf 25841543503907)) (node (lf 112713566560397) (lf 9371954915616207143002) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114783975) (lf 828743704423596040) (lf 17114783975) (lf 17114783975))) (node (node (lf 11879456909) (lf 8412634117704157593628) (lf 11879456909) (lf 11879456909)) (node (lf 11215908654132681342992) (lf 131949449314358) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526963769429) (lf 1103512759717183496) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195173) (lf 8781623031379431981064) (lf 3195173) (lf 3195173))) (node (node (lf 12550643859) (lf 981879282807144492) (lf 12550643859) (lf 12550643859)) (node (lf 1126004372998078634) (lf 8855446067257749012544) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15504007363) (lf 1130522263792844822) (lf 15504007363) (lf 15504007363)) (node (lf 12080701492) (lf 882786897804951572) (lf 12080701492) (lf 12080701492))) (node (node (lf 1008911880453062800) (lf 105565196386356) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 125907840311491) (lf 8486457149184428113996) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129856929839) (lf 134702523875376) (lf 62129856929839) (lf 62129856929839)) (node (lf 864785690750451736) (lf 8191246171619522560036) (lf 864785690750451736) (lf 864785690750451736)))) (node (node (node (lf 42333143932933) (lf 7822194192156302082076) (lf 1071978764487688286) (lf 42333143932933)) (node (lf 102266259726498) (lf 7114129462) (lf 102266259726498) (lf 102266259726498)) (node (lf 13893198023) (lf 1035953265735155812) (lf 13893198023) (lf 13893198023)) (node (lf 69826908110942) (lf 675614717875765256) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 14161191059) (lf 1008892085552283676) (lf 14161191059) (lf 14161191059)) (node (lf 12953460881) (lf 102262635036730) (lf 12953460881) (lf 12953460881)) (node (lf 15034163412) (lf 138001058463756) (lf 15034163412) (lf 15034163412)) (node (lf 3309873) (lf 666609717644263436) (lf 3309873) (lf 3309873))) (node (node (lf 17594132365324) (lf 954857686116761644) (lf 17594132365324) (lf 17594132365324)) (node (lf 864796144299262110) (lf 954875276826345544) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1892455) (lf 1130525562998865952) (lf 1892455) (lf 1892455)) (node (lf 1105992) (lf 6494019608349008805910) (lf 1105992) (lf 1105992))) (node (node (lf 29140078338083) (lf 112162266251316) (lf 29140078338083) (lf 29140078338083)) (node (lf 12027736542807803314182) (lf 1080976068808933452) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1080995317645164718) (lf 134703731900490) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 4832280600) (lf 7453376409769309945894) (lf 4832280600) (lf 4832280600)))))))
set_option maxRecDepth 524288 in
private def p34972 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa842c18de5013946361338b289bcb118c22d8de51bd6159c2de8c7ea2d319c43369168a30b0ebc2015183834645f48af8dab07f246348c29182a31719c48c5518d8ce201e46e3918ba1da0b248c3c02704fd460e8bd82bb00ba19c433680b50d761a5c37383890592371c0f39182a2ff19c4336917f070146168c39181a22a35ba8bec3f922f6457c6d582bb00ba19c4337866d229233ec88b80771b8e0e048c0918522fa02d41c480c9230e35bc8848d4d032a44f46f7918983a614ca8c3c18d221235328c2c1e70576017435d86970dce460e11685831be54606338866d070233ec0688d6f22ff0e646f0517d80ee062c0ce80b501a235ba8bdc66f08de11cc6f590cd1bd145e6337866d0a6d26de33689a9136e26ba8bbc19d071126de2f189b6a2eb01e414280d3001145ce8668e2ca2e31b3409a516f80d6000c09a42e385c602d28b6c08305be1abc37cc73b0df145ae23b80caa2d30e9c1c05167a2ca02d25bdc7370d992db63368b7b16e6178c5b651658d9a458e39b86ba85c71afc17186ff8d3e1bfa8b0c00707f90026158866f05be441c37b800900b6017c3498d4b1ab61bbc866826d0b7a35728afc2cd2201456e8ad8d90a2bb061c87e515b850637228acc7390d91455e02d803501aa052c8aac06b220702d488186a0a2a718246ed4d979b2e32dc20a8d9aa2a319c4894c1f104fd431e2bf84028d37431c16f43f987f237d4338866d22520e021fcc3f90d3619cc33882d30542452e164914aa29b0ab402e86710cda44bc88343f987f2062c8a6869b052a377403c82991bea0aac0d58e4321f6069c6b3805b033a361406c80b50d6e1a4c37b828105be19c4336912f87160e021fcc3f902ea44f2893d12f0dc544560c1913c87f344541fc915119c10fe68a6869b052a377489382cd1b86079c06082991bea0aac03c86710cda0e041c583f8a2a30934707514f8e721b8a8a6c1a30d36452416186710cda44a41c2514b84fe009c88551498ce619c415182a7059245128a3c2a7228b07ac13f51438e721c328a0c19d0ce219b4161839b07091a6e34d8e0ea27f1b540e0513d8ce219bc0b7469ba1f21a6a89dc6930d4201aa89cc6710cda06741cc83848d371a6c8805137816a1aec34b86cd026d442e0d190ec8d371a6c88b8ddd00f219c433680bb018a0aa416682c31b8637d40f38283050a369c689804d013205d41c0838b073236141fc824d19c10fe61fc81510296350c6b38e2781f204f21fcc0d9221601740df86d50db21a4c34b86b70dc61a9405a822d00e601ac2bf83f9006e38d42048e26a26b08ac899c6cf0e621ba2898c13500d61b24897c7390d4144b636b912b8e761b12894c3971c1d445e33891188d371a6c0d19108a1e7116c222469b834619c4337866d21e6390c34d8385019214da34dd0f31c86359c02d81a3222e19bc336838b2202032415482c3059237d46ee80790d3642a46c251278ce244963368388a1e7359c02d81a30ce219b487d90f300f6446c1c583890cde19c40b7911701920aa41618df50d36441c6c280d30306344a891c6d103ce08ac890c69f0dd543ce87989891316447e2a985c0a23b1bac05a869f0d7d446e338866d07014426338866f22114466164827aa22f442c88acd851c1e444e338866d22230e641c0510b831619c4337818d2215443e0f3822aa21b14dc72150f38ce219bc336838121ee440406280c905520b3416182c91b8637d46ee805d00f243cc8868e430a6619c4337816f02e6074c0808d85031a359a886c6710cde0654885cd67221304040b950f3871619cc337866d0c7a18b434d8d852152390c87d910701a6035c6898ce121e602742318574a20f0b7c882c0b50dee440e39c86b68d3719c4337866d01b20b7c37b86fd0d261a6c35b86db016a43ec72185330a72070c0ba816ea20319c433690ff83460e2287ec04b013143ee337847108da38d48668e3aa1f319c433680bf01820e2287bc6710cda43d605c80bb071143ce339863d0c5a011c024857aa1e3196434050ef8436432a876c6710cde05ca875c4850a6d0e0e329866687030e0c0628380a1d319c433682d10c0a031c1c241f58bda1a320f9c1f303ea1922873c6530d0543960f6802ca1c7196c34150e183760e4286fc1b70721437618282f10195158e01380290ac5436e0fc90d9859609e286bc63d0c5e19da251c2c704f1126624c80bd0945435632d83690681434e00d802907d943460f590cf859209e2866c47f07721122865c64f068e0cca864c2e1218f1b8c862c7390ded430e3368676a18302f406381d8880f019c20350bf8e2642f639886cea1770c5419941ef818600b20f6c1ed03de192285cc06708fe101a85bc489019542d623d90b3833e14ba858c0e30e47018403a41df8e721c8a0edc1df0172076a857c54908f61282856c66d0ce22cca851c64f043615f2298c3b32145102623c806707621022296c531018e14b2855c479094142a60cf854908f614ca853c06108f21022852c06101ce01d2851c45708ee1102850c479080d427e11182110059427632b909b89da19a284cc4290a09425e165827aa12b174c33b50938852142a848c5952105423e084816ca11b195c334508b895e12c401650898cd2188419245df8bba177c05a508785b21842842c31106c60d3a841c1f1058e08ea840c2d90515) (ReplayFast.packedGroup 6 0xcc6818d2d235b03ec0c28170a34f0d1c4e65101a202467616882c300114626188836b06a1457606e915ca2ef129c31451758c7a18d4336859f0c0945a623e80caa2bf0aac1568da89be7016c8b482ab220a37cc7168cd922be39028b4c05b197e376c6e9915f8296106c0394df388e211b46678df31c51117e238846d08bd453606d91a2a29703ec8854d1b9a3605146a3512fa22e0b44880511b80c6069c09e511785a6002271cc30d064933be39c86ee935b26b46778cf69be719bc8668d071ab600c46f2c14b00d5373e3378dd5219a374a6dfc66f088a341c2258031010936de39b86e69b0f352c6908cbf16db051c09a49b781ae034c65349ad85120a146c549a78db21ee639b86a48d2f01748df4693829606fa22fcdb9219a36da19ec05b016a459409d40098ce219b41c0845f22be2db46dc83f91bca460c34991171b5201e433790cd1b6e11cc31a863d0b4646dc6a4833d0ce619c41c583991ad60634004861b1b7e099c304858116511a4e33790cd1b6e11cc6a486710cda45a41c0819d22ee0e2c06482c9231236a48ba91b488bf19bc22f916922ee032434b845f16da380222fc05d067a2db48c183f91bca0ac48af86730c7a18d422f824d0c36166c3498d5d19a638e4304858310ce052c6bd9139059237548d389ac8d27093433790cd23661a4c4d3917d22911a4e33790cd2366445c6c382b10d2618248cf82671bb51a4e02e866d19321ee443391a70bca32fc6e98d4b1bb647340a3841b1ada34848ce819d22720e6467b80bb1be5117e19e8b6d1bca457c1fc86730c7a18d430d859b08be36746d291170c12160c1508d8b234e269a22fc63d0c5a19cc2bb8255225e1a4c88b82a108be18242ec8ddb0506269a22fc9b705060a246e98cf71bb6162406d8043190202742b3845f1b9d445e338866f0cda446a349c1e300ba0ac433991bb1c72445c11689a70c121b8c150869305921bdc8bb82e101b235ea897c0610cde433471c91170c1226dc8a480db2359445e1408283222e3752888c0eb0a9607726c3c0d701a645f4653433d8ce219b41c0833d16da457c1fc86710cde19b431e86351b0e43342d191111b52446e164827f00561124889c0c707114446337911101921a5a888c66f219a19c43368389018e1124015827f1ba631362c48c4c9b0f19c48a58dd4867b2db419e8e01067a45a48bb80c90cde1a5e224802922150cf603c8b6d230637948af83f90ce619bc31e86350732186c2cd8d87238a470c34b818d1c72036419e90cd08e638c2683c66f219a111422d8d069b0f19bc6dc8dbf219a18246db85811925344606c80d719652db66f2915f07f2361c88891130b7a2db406c911b07321a5a5b6c3f9222616f48e591111b0e11bc03d8de50562457c19e818b031a44bc1428697073219cc31e86350c36166c5b682d91926160c88a8d1096db19b45b58b6d0bc22dda897c1e70ce219b413686ef0d261bdc89782de8d2f19cc31e86350c36166c8e18d82867b017415886710cda453405a82830d6e1aec34986970dee1b9c8c5910f067a0e041c5834705ca17848a9c3251489444e8e591111b0e01741fc846f00f6379415891bd222e454c8898d6d031a02d435d86970dce473465f824d1bb6362c2c181e30459473602e818d016a1aec34b86e70d6e1a4c350814b00d600146ed85830459444e1fc8de500f611bc6c39111239646f48a99113222e457c339863d0c6a067489c83990176075c88a818119ee34841448d8b049a186c2cd8ddb197e18242c1814710cd454e88b80cd01ae034c65f8cf700c246b2889d11722a606348898d6ca2a701741589153220946f68e591111b0e01741fc846f00f637941588673050245248de82a1049a376c65f860901ae44140c5818d222a35b28e5cd8707f2460c6f2915f0ce2472c8a58d4aa39716f48e251c98de2471e37c82e0a38b19cc31e86350c36166c6b291c38c12160c6495111a30635448b4917701920674338866d0702470c0ca866f0cda444470351c3a30645a48bb82c90ce219b41c0838b033a0fe42378de51b9245d488a8cfe99df0a0c67751c1808a42c256cc66d15ba2b642f08ad09b0f457c6c38daea37f00cc03551898cde19b40ca8dbb2223462489e4d87a2be19c43368d87222235aa6c3c3f922be37948c191bd1b5216f46a4805b08de01ec158867301b2063430d8dbf0c1244141418d87049a32ec0a5886aa37b19c48a551778ce219b48bb51bb9b72162471451b98e761aba882d10505c146de06991b5a2fa33ca8d9c5890b0638c28d8c07900ba079c8c5826d0dca46be39d86f0a35b010c03a5163a2c61b9a8d5c1d3074d46a602e918aa34f19c48c68c92935b36e4669918b01ae43224d3c66d134e26b42ed89b6a34b1adc39c86aca347010c04c51a1910a226c1008906a33f19c43368b2d0bb62c9a8cec0310d3e01bc11686a1002a1a4c38683fca2fb11dc8be519b88de11cc714469f8dc61bac349869f0d421c548b051998d7602d28cbc0b50d6e1aec34986970d421c448b0d16100dd465605a83fd0d76464e39b8710a3231bac3938714a31f078413f518b83ce08b28c1c1a722ff018c0a1517d8cde43ca6f2d1831bca330406a917f1add37ce0c381d69bcb457c1fc917d0346462c8c180cd1bc2010c6d58dc70ce618f431a862d049a166c6f98d8f0aee)) (q (ReplayFast.packedGroup 6 0x1a8435187390e761adc36486af1b7e02a415682b31bc6372c3618e4104fe0a046818027010645260ba81709b7f068c0cc8d730296062c02c8dbf1a5a03c409b4dbf834606646b980d5034a385c0c580c700b219bc33891ad01f6340c0b8807702ea02d423684711b7e384a8a0cde3067e353237ac7270de9446e07c90c4851f07ac14750c580c606a409f47098e6e1c22856c1eb054541fe07c911a8e2f1c1438b4e418ce20a4413d4da5a34a02d26bec6b901691b1606a80cf1ad61b146794b1f81e244246a4428f8ce20a3c13e4a6d828e2c7a4d7ca6d135d357e02c80cf010601b43dc86b084d701e41354c9fa1da03ec0c44b7786ca0e3a5b9c2bf04fd2dae3388b1a965f1afc35a80b508da11c46df8d7a964f016406a818d037e04d45bd86d8963f05446a24b1b83e20b1c13f4b17962e043c08988ec962f210408a87d295df1c9c34e4ad9a21219b406381a50c02358433e8d6695a3006c021818902e129b65368d4502ae32ba536c14f029a32ca4d7cd5f1afa052c66b48118c2e18023b8c4a709ce130a3b7c6bf01691bbe8848d528d4b45048a4462d861a0c9a130c66f0cda19c4130862d220244243528de31aa6016c3778d7301b2063440880c5018e069470b87711b9609fc8a8802b1b6211241568e1300f611b488286070c021dbc70d477181b219b403c82ab0ee2386c30086050c0e15fc88291b108e236c42ca8e108ee311d43b84811a2121a946a986ef1ae6063402d8de30cde19c40b9816f004e008401480fb031226bc6e5881114da386c3b8846908de11247094771855601e406c877094db11f407080ca9023378c6e582ab00f20364337866d019211247098811059e36c48d881e70afe09b42fd86f10c0e471a408cde31b960aac03c80d91022386a4d7d1091aa6063406c805b0cde19c4361827f012e032415482cb088a386c709807b102311bc3b8d1050edf182470c46ef8d4a44246a9805b1bc619bc3368671033205cc0b79115004e00a407d81751a0634b403b80d30072020c35786ad0e761ce435c86ef0ede09fc06482a90596112470d8e1308de02d485481951c2d1dbe68180771bc6372c155826d03ce07946d88d93047e37da352c66f0c7a18d433686730ce21dbc40886a5073e0e8c1a3819902e605bc88a802703a60a8c153827f047e085c06482cb0b3614cc30d8771135e29141869152935f1dc4337836b156a2b6c5608ac915a22b6428b85a720fd1dc63378671215a2c5c5988b1b163e2c9c28b85a71c811dbe1c586710ee21dbc856499f8dde431416f4955861a0d52352c6710d49251e3368671128e26cc1b28954902319b43388811128d1a963b88aee8c5b098488086a50cda18b43b882f3102326cc1b5893e8ee319b43b8836306d62dda3b8c66d15ba0d94536462d90220b4c70c838f0c7a18b412486730aee267c12186350cda25545b282f705ce2dcc2d2877116d5267e1798301135e267c2d889b090231a94336881105e626cc597893e90231a94336881114da2ddc597c36b1bed2046352866d1bee0d941b18adc8d4b19c4856894705ee0bcc1738aef0d4a46fc3388b2f215a18b431e86350cda19cc12182490aee296c58f83691c32169459387718b36167c24386008d4b19c4336838583460e12130d1010d4a098485686711022296c3b891b715dd1dc633887710cde2c5c85683a105da0bfc0cc816f0196074c58d851708f6381a408c2d3215a18b431e86730ce209242bb8a5b163e1dcc577834706022cc44ec8da5165d1dce1b4838e8d4b0984856867122021a946f187730ede2bba3b9c2810d86371c8848d4d1bc6470c33883a314b606648de833f047e36aa352c6710cde1a9457783a314b62cc4408819902de074c84e8b1a8d4b470c85686710d4a1dbe1b48a5a8d4b0b5c16a82810d86442433887730ede354c6e58c9f05060a146d88d931a06079c12691ad04de332469686f32366051c39b86a500d5470e8568671073e2bbc8dfca5b236f0da46fb51a783a60e8a64fc23f0486364c1418de28d8719c413e827b004e0314876426184c20d8464f835506220c343618365236e469c53651b78c5a19bc320867114da27341d08335033246d607d8172993f0d341b0862d0c8218f43368673155a0dac1b18b77236a432c52291b7194246fc0cc83a30602327c2bb8c8b1b4b08042d88da4a37f19b4437864121962914884862d0cde18f4339867102e603ec8de85771916080468d8d68a37b09741ce9115135a33ec1438d8ea36f0e840cc911519fe0a1c6c851b58cde19b431686410ce207f48a983a1033205cc0b78ca101f6074c19a886f18f246d4522515383fa19b41a39152a36b13b484446c583324452361c66d15b90c4e2d3866684c30d441a9831306220c3413086c522020a0466491091aa646dc68180db234646b40c18d2d1ae605148848d5301b6468c0c18d73031a46b4696805b026a1b2436787390e621b0c37491b5221e00fc6d882411b2546de14382851b26092c6f146c58cde19c488091091aa646dc6b9819902e6445407d8d031a5a033c0a386c4a36f44246a980d502961b12884c1a122111b168d98059050201ac35086a30e721cec37186c5221e36c48da8d03050e0a146c9823d1bc546d63378671235a34b408b817502de05c405c801b013146b63378671235946ce33786710062) (q (ReplayFast.packedGroup 6 0x1b3409c470d96d602ac2ef8199034a068c0c580591c2e35fc6eb80d500f20ad438680b50d6e1aec39c87370daa1b343b6838d1c0e090c6f7470d96d606946eb80790bbe06646bf814b018e0314337866d0ce2360c71b90cd089238b401483b308e605c47118e4302ea00dc20a917d0c02343430b8d5f050a37ba055c5df015206640d281a30316031c06280bf00b219bc0558dbb1c2e35fc5b580d50296375c7038079056a08fc6d0803522ae01ac35087390e1a360c71b90cd089238b401583a9076608ec711857f082a0ffa6c1c0c7018a19b4235846f1c5a390c1b3c5950c0902ae2ef80a90332068c0c580c7018a0164337867101561b146d88d6b0296117c3b28d571b521b0c13f8281004e00ac0b8844902ea36e403d83670e761abc0418cf31c8236ac1c682af220d0d9e35c86d7016a0d9c0df4d5781521d9422f85df033235ac0a581a31b621b140c5805900f20ad48aa4765806200cc67991ad1a3d1b2602c8037084201b222fc66f08bd02ae2ef8199018e0314337866d0ce22dac36480ab08da11d423890fb1b9e181430085951c5238c46bc84450892341c0a584570c2e00a40188e1f1bd205c4210828502ea357a364c5df0332068c02c86c90e1a1ce43508765006a355c6c18d729aaf1d9401a86c90e1a1ce43508b6b0bbe066402c8d571ada360e06a8de49acb0af46ee4d578d921c4439b86bb0332062c02c806900f20ad46b280b501aa34446a9c2431add340e2de91488ecb1b2438887370d7606640d1818b00b21d9411f8d531b2635a403c82b51aad1d9636487110e6e1aec5b581990346062c6e4876500f235946c947658346177c5b58dc90d921c4c39886cf0e221cdc35d870d0e721a84356826103320694884818b018e031405f80690cda07a411d823d0eca380403d85bd1a0618042ca86071aca35cc6df8de301aa098c6f94d6580b20ad46b88d5781aa02d2172c38d05c91d9613080c7018a01a4337863d0c6a19b486685990c0219cc0cc9109018e19bc338844522fa124415184fd135e203c3f182671b911b2606380c5017e016433786c90eca355c0f4823f047638042bf90cd0892382c6fe83a908360ff26abc0c700b201a43378d9d219a11246cd83a90766365c1fd4d5396d6372411f8d8a8ecb01640d186c91aae2dac063866f1aa637546e784490eca376a6abc0c7018a02fc3378e13219a1124708802b0752431c11d4d5380f21b242ef81990316031c02c866f056a455c6bd90cd0892360c6bc87658752106c1fd46c996d6177c13081990346062c03d86c90b7a372c6b682bd1b9208fc8ab8d8a8d93016436487650afe461468185951b3608fc6fe4d039b4e08fc7074765818e031405f866d047618140f48da68d9301ec5b585df0332068c0c580c7018a19b43b2860500f62dac02c857f230a16547088d790d92374a3b2ce1b1b0a3774364c2b522ad177e0548261033206940d19109031601646a48d451aa635845b580d51a06352c03c82b5016a1adc35d87390e6e1a8438886c91aba16f42ef8d668d93031c06280bf00b219bc86684491ab600ac1d483b30476355c2bf841507f9177e06380c500b219b430285950afe356c6b2841b22c102a60cc81a5034644240c580c500b202a42ef8d451aa6358406a82b91a061b248a880b50d761cdc37380c50ce2443c115918f1a951b2688481a30bbe354c15c81991a8a0354054826100b20e8c6a6838d0eca2b622efc19900d2177c3648b2f81aa34446b746c9815206640d291090316031c02c866f0ce21b2415c915314da052c68b8d7f235a03ec675817100ee05d48d286eb0e4e2cba8d2c0c50ce2443c115918f1ad9454e02c916f0e4e1bac1158011000a44c22efc0a9033206940c580c500b219c436482b922a6177c6bf814b22de1c9c375910f0456463c6eb516f80b21aa4368916ea2a71b2415c80a90332062c062805901aa033c67591ad1c82345c6b6814701e2443c89981348bbf1b2415c80a90316031c06280590cda177c39886bd0dd208ac118800d0afe02d4302876b88ea43ea2efc6c9057202a413081990316031c06280590cda1de48a9876b234a0bdc3008ae11b0a17642ef9163a2c608c28d2c66d0ce2297c361894304ce35b28a9c199018e0314336867d229320446c246c98152068c0cc818b00b246cc6b980d5029601ac35087390d9204e2579c66f0cda19c455d836514a51de6367818b00b2052c09c476d831601643378671029604d40df80ef229102a605482610332068c88480590cda19c46a28d5301aa0ae48a983a322820e3456c876d06d61de256cd109033235140d18d53071a06946b08d03031603143368671016a441c35b82810e721b0c37b8d4b05ca099c3038ad915e5454e88481a51ac2340c0d18d53057206646a280d504c2062c06380c500b219bc336867122a202d435b87390d5a454c6748031234a29b468a80fb02e205d4042808308960a0422286c31aba352c2de88111acd4696884915319d200c40d28d611a06068c6a982b90332351406a818b00b203148a89154a27744ec35b5153a21206946b08d030346354c15c81991a8a03540c58059018a454405a86b70e721a848d68d1500660544035515180f201dc6a58e4119d1340e337846d08e235748668d5a815306640d180c500b219bc338833f236635cc06a814b00d6) (ReplayFast.packedGroup 6 0x11f48848d6d0d9e340c3378671015205cc07d8dbf18a60b2c52f8dc39b72362e6ae8d351aff0cfc0a391529adb02a4337866d0a6e3902681c0a901aa035c8c08d8a94bf0ebc235807b1b7e19bc33880a902e603ec077910900b202d435b86b90d761ce439d87370d421a5436686e714be340c68acd491aa6347a681c66f0ce202a40b980fb01de442402c81e7002e00cc68a833f221d297e3378671015205cc07d91091a42352c52f8da898a70fdc8ba4b199a062c646e34a5f828e1a5a367c261015219bc33888110d9e0fe40b9802914be16f4570cd9b1c25297e36790c7057e372a367c0a91afe1b3c1608dd28d9f35fc054866f0ce21b3c224802902e51b3e629881114da35fc054866f0cda374c29b86ce929701646b38ddd1b86064c19f912321f11b3e15f866f0ce202a40b980fb01de442413080590cda39046898cf71b9e252c6dc8d5d1a6a079c33e833f028e297c09a82670d9e250c39882eb0dd22b842ec823299ef19bc33880a902e603ec077910904c2016403d846f0b7a36a46908d4b028e0cfc09a86cf0e621af405a80d5019e35b488a8cf69a2739043378671015205cc07d80ef221201646ee8e4321f201e43b586cf0e621af468980b498a735fc054866f0cda14dc6bf80a90cde314c224802921d9314e31a88110c7a0fdc2d18a6d1afe0984054866d164e44246e982bf1bae01e471685bd2376314c71b4e2d8cde19c4054817301de44247208d671b860cfc19e8d1381aa033c6894dd38cde19c488e4d7f84c202a40648dd316d645246bf8e2ca293032406188110cde19c40548173004e08ec31e863507ee1662714c0790679374e23d80c904c202a43378671229238b40b9802704fe35fe6e985bd1afe11e47145149819202a46bf914898a719f462951499c82204453680c904c202a43378671221205cc01380ef01f609fc6c380d5019e375c68985bd1af644546844dd78c6a18f41fb85a31bae45448a44d8788d2098402c8d8700f202d435d87370d9a43e42de8db91aba2db469a50f980b2359c6a18b6d1b85361e23480c900b201a487c8da91a9601ec19f80b522ca361a8b0c1931ace35746c2c5bd1a952db619f8b6c9a27361488a8d12a2a337742c48da8a29319b46ee8da91a9619f419f8ad6a23b44f40b9802101f64474065513b806644c60a3806aa23b037c0748188a1f7450c350481188fa2042863c0a90cde19c48638dcaa1f302a433786711baa431e8c381729c83064c0cb91091ac137a6168847d1bd138fe29b8e168bbf1b142ef4e35871a177a4a5c66f12952066054866f0cda0fe47218533215215141d18d851c7e0e340ab88189beb45ec6fa4e3185020b7a716c47d08f238d26e9c4791ba533ce1d78cf29c47458c05a4e1f8566443a70dc0ed1c15204633682c51021383e387871b8e761c6a705c2bf0195381e02c80b50d6e1ce4350806f000a1de2388c0b50d6e1aec39c87370d421c44036800707f537f6337866d1be742a46b94def8cde11226f4d0f90195379603282c101950d9e16783669acb01646b24af3a3762bca6edc47b0a6d372619f91529b7f0abc15c8daa9b4f0cfc19e4da1857e39026bfc66f08ee03b46bf844887f30fe470d4d9b88ee11226cbc7b90de52cbe06b846b165d362e06b80cf19f5360e06b84710b0a2cba6bfc025019535e624a80ca9acb15fc3bc46c18d8202d21b7c67d06dd355e05a86b70e721a840374d53828e04da683c059029604da679c5bd086d2d5e15a8d6486cf19b41b34b2f883601648cb4b27a33638d42358e3a963f1adc05a4b199a060abc6e54af383ce1de2386c0c50ce207840f3870c95d319bc23684711c2643347084a6d94da0aec15e8db094db370c15c8e1a94cf0c041d1494ba2e638da3bcd11d04591c3613f8d6c8d8b19bc336867115e60d8c1b48b188bbf19bc336867114ce2d5c1b58ae88273016409c42638f721bea039c05900e504e601a806a8157052c06a82ad22a502a60c580c7018a19bc33881a3034a066405485df015604e43628db11b7635ac3b28d571b521b0c13f8281004e00ac0b8844902ea36e403d8263071a36ac3bc8e410e6233cc359808284c7052c3b286c5037e2c9c36d8b1f0e62347c35991ad010633ca09cc1990346031c062866f0cda19cc5b5870d04c604e4236847508e243ec6e786050c0216547188d791c2238a430b84451a0e45f422b83a3054637a470f838d050a10844a5426380f201dc03d8cf722fa375209ccb6b0156177c0cc81a30316016409c8dcb1ada03540a58a6d016a1aec1318737000645c2536cb6b018e031433682bd055e37744088dc684c7177c0cc8b6b1ada052c06a8cea8273177c0cc81a32212062c02c866f0ce2098c09c8a6d029635c46b9876d1a2e0ad401880fb016a05c435b81750e721ab404182851aa504e613180ab0bbe068c0c580590272000c8d98135056a459a09cc2630156177c0c580590cde19c409c817101de44c2131c19900d2035468880cf04c635ba09cc19900d204e459781a30272340c0c58d0d80b24552681c2b50556378a09cc1a30316031c06280590cda04e41318ceb016a0ad415b88111c3533ae02c913a8edb33ac8d68d1684c709840cc80c7018a19b406a8ceb22fa340c6bd413982ea09840c58059019e04e413191548273033c05585df0316016404186b10e6e)))) (q (q (ReplayFast.packedGroup 6 0x16148538e10885f0e8c8848abb069a01ec1308dbf0bbe10b421784290d5e064c3ba80c501721adc6b78d6b1ad20cfc38691a50dd61c9c35f869d016a034c3b680f119751ade0c98dbf22122aec4a391ad0d7203641c680b5220e1adc14087390d86468c36a81750d79251e5b68a5f128e0e344d69106928f33ec6c78dc7050e00ec3674775a2122aec6df86af0cde19c40b980ef01f61dd46b58d691a2e0cfc0f1803f0456251600b8aef0dd51dd6337867102e603ec89e8175032636fc8848abb0d7203641c680b5220e1adc14087390d861b5435ec1bf028a346c1418d208d732aec6d58d251b1e45040f1913519891abe8848d451a9a351c0c780d9071a441c14082830d86352a1a6c07b04c244240548cc9198232bc2df82af00b6064c1d18d1119660d341c686c305022d5c88345bf80f6066489e818102ea445488480a90cde19b46608caf136e329c65582af00b6064c01c85bf01061abc39d86b9016a11b48548cd88b7f02a414082850d8632fa1b3cb6b00be1dd46ad83671a250d3603d9109015233046888caf1966016c0c9838d069a32ac07881450b7e069466c846d226d16fe0549109195e016c03d866f0cda44f40ba81bf0db61cc435e80b508d211b429b8cd8869b02a465f8cc10cde19b43398671235a03ec65382a321da0a144a38951034a25644a285bf069a3362662c0f1028a04d2147c0a9051e090c1228cc499c306943b24cbb807e005a147c28f0cf709840cc866f0ce205cc0138b730cf6204400d802101d201d233dc24f0cf52dce3388b72996f32dc2ef4a6394c63542408c0a9198919ee0548cd3197e16f44088ce0851f02a4147867a916f22dc2ef428f851e03943918ad1808a19bc3388ad0916f10a46a88a63116d32de21488b694c70cfc6d748b7916e298a55dc05b00ba3522147c261221202a4337866d0ce232ec6698cb3195e017415c807b031e0cfc4088ce108de16f465f86c3051e368415f827f050232dc653802701a200ec36790ed0852069455d867d19b104f60cd813c98a7066c0654b6d81b2034467d4367890e0d9a5abc42d1c692bce02490a49527196c31448b78cda22dc1b28a9295c3036c03a4a6d80ba08b252fc6730ce2451c13d4a5b808642c2527c6bd0169252e02190a4916f19bc3388a5b14a610a4527481981da1dae23c80ca8ecb03b4373c47b01951b3e6d280868cf71b3c664450391460da445b434d8cf60d3428146cf849e37da362c2ed0195117e17780ca8153117c8ce86710152449422fc0a90cde19c422f817300522b8422f86ef0cde19c4054817301f634b40a386cf1a0646cc130866d00f61b146d88b6b1b962c642de83f90dce34340ca818d1be6385a373c46908d60d9c70846c588be1bbc3628195031a37f470b46c58d9e117c6f186ef0cde19c4054817301f634b40a38d030d2e1a8439c86b7055a01ec02c866d016a11a42368e3e88bf117c33780a90ce205cc0148d9a88bf098422f86c516d644248b0845f0d8a2dac3378671015205cc07d86cf1a0644245ab80590cda1b9c6ae8d351baa00cc0a3807919d602d4234876b0a6e38da373c45f0d8a2dac3378671015205cc07d86cf1a0644245ab80590cda01ec37380b508d211b4237910c8dcf09845b58d1300b21adc39c86a10dce16f489d8d208dcf1adc39c86a100b244ec6a146c594be02a4337866d22121b140c98e4121d6356a362c6cf08be29b43378671015205cc07d8d032212370c22f8a6d0d9e4424681866f0ce202a40b9802701de03ec629826112961b146fa846d08de10b440c46c58d8601ec3378671015205cc07d80ef1a06442402c80b50d6e1aec39c87370d421b3487c8af30d8a1d946a491311a3d1b1603d8059016a1aec39b86e70d6e1ce437b86ad0502098417091070bb21b143bc8231085200140f1833f010e351c14a8ce895e701646a68d2516da36aa4a5c66f0ce202a40b980fb01de442467b894a94bf117c367826114be2dac8848d0322c22d5c5794b27871a06fa579c66f0ce202a40b980fb01de44241fb8b2704c20164579807b016a1aec39b86cd1a2634542de8d531a85345602c8d531a41344e6c28d6695e701646ea8d5d1a6a01e40a3913694bf297c720847b1ad9297e367845f14da19bc33880a902e603ec07780272212340c3368c530a6e117c53686cf2212340c3378671015205cc07780fb07ee2c9c02c8d33016a1aec39b86cd1a2a117c3678a6d221234cc3378671015205cc0778d0307ee2c9c52f8af30d860a046894d338c6a0fdc31e85a300f638ec8dd879c9a270fdc31a863d0b4601647169107220a16248cf83631c452bce6f591411a9a01ec19e4a5fa212340c1fb8b2700b2297c6eb8d1300f22bca629c671019209fc6c3445f815219bc338847d08be0194167913d02e6032c07d8dd288bf11f46b6847d015219bc33685370d9e11f488480a9227a340c337867102e6008407d8d7f059636fc02c8c531b521d946a48d1f1b7601e40a3845f22a9314e367847d18a64424054913d1a0619bc3388173004203ec6bf82cb005236fc7218d33081e362c0f3807900b215fc6b2918b08da1bac6b08d3b0e4e0cfc0a3916e9aff02a46ee4d339ab635fc6994e439a4235fc6a545038a0618a2629c47d015219bc338913d02e6008407d8c53059e37760658dd381d6373e070818898a7) (ReplayFast.packedGroup 6 0x16c39c90bf027536760bb808286db00dc06b842100dd01d6157838d0ede01d41b64d97806e10541fe8d93a1f601b26c8c0430135363e16286171b1711f42ff4d878ba6119a6c2c50d211d345e0418d170381360e083831502d507b632481ed005a156c1124d7f83260cfc09a4d7b81f606640c0816a9ae705ac0b781090a2532fe14181e5197d35c6064849c9adf18ac33b4d6d88f614d214cd15d030e012c14d82991a4a35ae32686769ad30b0c18343bd877a0eec3244d67a24e29b26b2c6f307d9331614d8cc49ac317cc3454d5f833a0dfa6aec54903b9356e8ac913e9aa70e5c1bf4c5380c6314a6a8c0c503ad353630b83069a9715442b64d49819e00c40354d478192126a6a2c0e9093a350e30c86769a7706ac1bf4d358b9619da699c373019534b616181ab0ec9344e0d58d129a4b04ac09980fd066534861d583fa8d73069c03186b89a3f04fc68dc029080d345e8dc86d69a2b1bcc1f846038912180a689c2d1216d3436242840c9a131b1c35849a7934e0702683c3b1090a101a301c6890c05340e186834e99ff11e46754cfb826e42f400b4cf788f2126a679c31106a133ae1d8840699d315cc33b4cdd80560fba66cc2ad0b0618248648a6c99af1cbc89f460385a2180a669c4bf02313326664837e999f193c1a44cc985a21a2a662c4650139330624380ca997f0aac8e4826c99771a2429a4cb78d120b441c34103804e040c19a82249967435c2ba4caf8f7201aa655c3b107dd329e070846301392db61d883f096af038404c4b2f80d61a848ac8732963f365c03546b7850a0aac03c8a63000a1ada58cc0790506079435b46f3876e0ed4324429d853a19da370c2050dc21bca577c0d300760a245314ae981d6126a570c6e9217a04ea56cc23115a346441fe40b580ba02d235bc2ab0d6d298e03b916c8d9f01dc367477980ba1de2525c05d1c4526de0228722935b01ec597499f855a360a34fc05f0d3d25660c6915685cb0abc172481980f633ca39dc19d1bd11ce623691848e6f01dc6af473580ce2062399c18d1a0d02ae0c680aa8e630acc8d8406f80b201ba035c05900d501c602c807080db0164036422b80ba08aa043c077010d022603b808884db01e413643ff80be0ffa1fec05f07f9020e03b8082886701ec21943fb80be0fea201c05f0805100602f8400845f0174117423380ba08ca118c05d046104ee02d813a826f016c09b413580b604d2218c07b086110d603d8434810b01dc042426f80f209ba21bc07b086d1cae39b872a8e431cdc39046e18e6e1b82363c7370d8d1cbe39c8b1e8e331ce438c47058e0a1cd2396c7050e5d1ca638287288e171c1438547278e4e1cca392c7270e591c1e39887248db71cc436d46958e761a5236fc73b0e0d1a6639d86de802f1a6400b46958d2a005a4a8c05d1c3d07d633681f4928f019c850494581ce42aa45bc0eb215d15de3258576866f193c19b43398c9e0ce23bac065212108ee032823a8d2319b4348468d8cda1a32345c66d0d151a3e336868e89a7193426945138cde144a09fc063027d15d632585748afb192c2be45798c9615e22bdc64b0af5136632684d889ab193426a44d18c9a134226bc64d09ad0cd632783348677193c19d43338c9e0cca1afc67106bd102e033840a881b019c206476d8c9e42ea386c3b921711c0e02490b08e03019484146f98152336237bc0a919ad1bc60548cd28ddf02a466746eb81523302371c0a919651b360548cae8d8702a465546bf8152329a35ec0a919911aee0548cdc8d730b448b446b7933e09b235ac5cf0ced1abe0ab81c08d3b066c34dc0631c4d1a5e07c814180c605022efc0d70d2d04f6031813c8b7f174c150442f855e03641c682de8287018c0cd8142885b1be4378442b8a9242d2207c54b09410fe60cf854703b10d9e033840e851f2dec380426181d60772116c0eb093901d63938702807f01d401f8e00816b443c133869a807f00fc03a8df6807f02d40cc913d0302445403d910900ea0984147839f0b7e177c2168429045a2dac58c8d5100b6064c1b38241135a36446948cff007e034c3674367851e01d46f0422da21201d4130828f073e02d42df8199222a19cc531842b196d02d603a8df7051e01d4408807b04c20e7c2ef842d016a2dac1208b19045a2c646f08d710326016c06c838d22b6441a116c07b221235146a686af071a0d9a05ad10900ea0984147839f0bbe10b4408807b0ce22aec5318dbf116e10bc11680c503160fe46f0869d1ae2451433880d9071a441c05a8a4b0d76099c39b8d210d9a331234ec673235a10ae579846687f344246a28d4d01b22b62116cad100c219bc338913d02e603ec570818880eb0a3c88480a900ea334c7098deb1aba091c1268dbf00b636e46ce833f03c608ac37587270d6a08b40cc9115227a34240ba834d80ee034c144803b010508b614780750152334c1238db9049a36740f18e131b7e44246ae805b067e08ac37187390dee37ac1308671074635ec06c838d14960b7c13382810d86375203ac66f0ce20d340308247049a08b40cc80e302e6006c03a422da2122aec1a6807b0cda10bc3778db11ae6378c70c8d93031a0ab406c81e3045a43b406280c7034a385c57487790afe160c30283f8845b078c156807b04c200a407780fb1a5a00fc34e8779045a10ac4a2469d8afe)) (q (ReplayFast.packedGroup 6 0x2a401280191ec70fc41f685cf01ed3d864d381389eb702a401280191eb6133c1f883ed0c961ad27adc0630a8a152c7ca814b1f8d1eee75d84131d691ece21090708f5f188419345a18a661e5a2c5c58b0a6601840338e611ec6030c05f80b71eca108c7b085450f5a12842d787af0f4d162e03086c30b16105420d84191f6a3d9c7b485452485162e0308e650b16492c27e8e628b1701840318e550a92395c2c585451cc5162e0a687428a6714e493085a10a6613f40308cd52485161e2ac857681ef008400c91ad025d03d615680571afa48cc34a858b0b0e03d407b86288f1f0ae46e445a18b4214cc03387b30f1e108c21087bb1c56490a3ddc53300ce496c70e92428f1f019c9208e2f0f1d1ece20a841b08321ecc27e90668f67106420d85a10a66496c71e92428b43168420a8fb524821e3e29986768b43030c05f80b700ce3d8c7b284a10936108c2108f611eb61e3c2d087afa47614d23c7c5a90b5e1ecc1f184fe8b431eec2da87af07c6470c3c7459d8b4218dc2ce4fb5804a0064326864b07e234ba7c5cf8b02963ed2931c00f080534260bb8d089e87019c0318f71028e3d0a930c4e90f45497e0f19232a4bb009400c85cb0b920fba92dc4cf09fd48ee32f923aa4af030c0129256a4b30ebc2184533818602fc030866d0cde14cc37c4d09810a342408c52578b96110a6d4c015000a36a292ac5c90ae9494e17d83a6a48b018c0309244a4a31744861524f8ba219da926c113098d365e1d58d96a4971d0c3cb84eb0efd492675c814d1ce1491679f92451cbe018c0309247828a39c2922c0631e7e01847414f3f9e7e052c0a88f349e7f3cfc0a38f6c95c32b8411952438cee490606180b70942172c24d523f88b219da91ec36921c548ee03380650bda168291cc14b0e8548de1ba83a28af7174410f857b066548d62ac859ea4670ab43bc469f8d3e29b2918c6430c8e07ea917c3ab08220fea916c1e324570aec536522989a204ba26ac01f004a00ac84584d4a44f121c1b35225818e02f40ee52238a1a05ca1b7c197057a0dba910c3c10c91487e1598232a43b0b04148921b83e209e290cc18502651cc60c9813a85b701ec2de81e70ef229b439886ed05b61c142f551b5a36a062290bc4830782110a3fac657155d1d463a887f50f9e044c47447f5821e045441e47518fea22640888a0e8e9b485c3a681130ea1485e088810f0eb94856040817ea42719c433b52118bda483e32f868aa41b1954332520b87a248262a98568a40f187c2615205879e16d42b452038ad6480630e8666a3ff06748a251fd8a0a188c2e051fb8c4612f42b651f98ab215d28fbc5a923eb15442b450b78aee15d402a90b6a3e70c6408f83388a0b145c28251f18bb247be2ab85c0a3db174c04b82a2a3d70da41c851e9809e02828f3ce9b1fde10547f851e59fce3fcc2de8ffaa3c7084c14f51e184260cea6b3cd6700dd477e2748668a3bb19742ab862883eb197c0fa51db86c21a328ecc31106d607e28ebc36103f147561e98568a3a7172433b51d18a5e1a428e7c113064d473632b8666a3970c2c8e4c10f064d471e1858326a38b154c2b551c389be389a8dfc4290b81466e270919aa37b154c13391bb8852171a8dbc4a709c2044c26151b384ce0d528d8c0311b5711ac6d551ad8c9e19da8d2c5170a0d468e1b18390a33f137c846519b894e130a8cbc04f013946462f190f083f3099c1a741f783ee07e4324518f80f20aac3b7443788d60ebc2018e0f086d462e23783af0b12100a8c3c07b08da1cba8c2c2b9032e46628c0c0df052202728bdc1a306b605aa8b9c0e922e30674065516f88ba19da8b6c0e9033e032a8b3c487081945960ce82c307360dfa023c0470e452f262da85b117912f062d585af0b4e2f028b1c4a70a0d45862d8856ea2bb154c2b6515b8e0209528abc2d9071d454e2a885571591364e6c983faa2a33bec0a78ee4a2933694200514780a204ba669c04119a5451616480caa283119404e85cd093d44de02d9136a27f0a140f3826aa27b0154016513b83ca0a1c1355135817a02ec3448600885b0aac16f842d04d544c615581e5050609b2893c4730b020ff2892c1a122fd0fd623f83f4a247068c1ad82c906fd44760408454a22b0d8412e835ea21f025c0c4510d9a5a0e9a87cc5510ad543ae1098332826703ec0b5412d8266006c09650c98bb61a02863c6430ae942fe25684d087eb0ee41b343eb87d6007c1fa50bb8c7a19da85cc0e1013942de1d983eca16b0c2c192457b8c8a15ea857c4ad09a542ae25684d686a70d941a950a98602186a852c4df0cd1428610d833aa1230c2c1b48342a107190c2bb857500aa0ed41f64e4387c615ea720c5db0b8938fe0e983a09c7715740164e378a2e142271ac6530cd138b618083a69c4f130c711c61f0cd1387e0dd85429c33048c26b4e178aba156c0164e13895a144a708c6390a2538062fa85f31ba937f62fa80ca839707440e580ca9bef049419c4df5822a05f26f9c21b066537ae1b083909bd307ac13c4de38ca219a26f0c1ad074537760db817a9baf11ec6eac4970195374e2a985c69b97129c2854dc785920d6c87f4dc380ba1c548c99121233200345364dbf80f611bc3974dbb81ba032a6dcc04f013536c68dc870e9b570ebc20d8da987fa369687d806e9b43067c07586e68e73) (q (ReplayFast.packedGroup 6 0x1bbc0858d090cee1e7c74e81890e793426031806702a2035401980c3016e126c2258f9d08423e4c03584630d463c2c8dc87a28f4f1b0c054815101aa00cc06180b70f4e126c920844b1cea34249374caf806632ba684c10b00ce018c32585a11ab23874682818901e205dc68483d10ea539d606180b72482126c033846324de193470e841f09ea38aa3d3c6c30152054406a80330f4e394665786d88f4f14e436180a902a203540e0879f80ce02a4361879f02ee1e9c7ca8f2908423cb23d3c0671a0a49b23cfc17500ce018437780bf016e008400c809b08c605b43cf8e1d0f351e7e05b80190136116c03380610dde107c3cd86311c56151428946c380ce018437780a900c6333473b80f10d863a1c0a2818d026e2dec36c87a71ca203443cf4e518a72018403380631cee06340a28ccd0dde07040bb879e8f4f018403380631cee02a43618e87031a03c40a281370da21bfc365806100ce3a1c06180b70936128430387a71cea00e40208e5108c63b1a73ac44b2372018403380631cee03c40328e9f00ae1e8c72884631d8e116c73a8ecf1d4e0eb43dd4e75816e006404c828100ca019c0308e9f05223ab415680d905c11e8e0bb87a28f4f112c8dc806100ce018c73b8e8701e2019474f810b0182015c0118175221e1e9c728846308b63b1c7678041075a1eec13c8ea68f7701e40f386948f4f00e43d1c0d101091b0e0338061199a1bbc921806100ce1b0c2a58ed08d87018403380631cee14ce0a4874285b700e40688d088453190c26b40f787c6431c26b40f5a4761e9a054c0a901ea1d24114924281eb02a407b8fc700ce018407a82db0a963a1a16dc06105b6152c74242db80c2104c2a58e8a81eb02a407b806700c203d43dd8eb681eb1b0c05480f70a66019c030822901ea3b1c76a806700c21bbc16d879f9ca21e6e74e867685b7018403386ef0322034401e86770182019c03080230f3618642e6861324ae3ab413c8ed71d9e0ab475384750b060b6a3cdc0c3018202dc033806100ae008c24e844b0ba6116413c8ecf1d4e11b415986cf050a0a1c75682491d2103d6361806700ca39d407a85850f361e8c2ce85b70c261e7a07ac0a904521d2473a80f51d3b030c05b846520c6127207ac0a900c203d47294e758e9202a411486768e9302fc01090ec8453018401080190c9e19340978ca881eb03dc05480611d9a034403b853301ee02a436181910e8a11c40308057075600f43a482491d620ab436080f50e2e08a23a4c03d01a211c40c880c3018202dc032806100ae008c66d86bb04aa3a546a18677093a112c2e982791d560acc14386ce8e8b018c0308e75082639fa361c0a901ee019c03280611d3e3a742098ea081531d243a284210d8602a40338e2f0ced3d6e19f80aa934f052c4d3806a8e931d1421086c31f8e019c0318f9d0e8e48e47e540878512021a3a3c54b24811d1607b86c301521d1492080671c3a19da3a2c06701ee1b0c7e380631f26152c7e1814b1eb61d2c2d785b70b6a1d1c3a487451ebf17248fc4f5b81ee1b0c03390648d873f1c7ad854b0e86106c20a80f70d86052c7e44f5b8836105405480f71eb63d7a7b1c14b1f2d3d6e7ad92428d87018c7cb40f7a0e23f1c012802100321b0c2678f6307e204bc19885770c7a03da93ac41b1e7908a6201801104520cf2361c0610d86496a939c267210949962f0836921e1496e2d08fb4a0e33e5403088111f353f1e7e380a91f32105420d841924ca496a7cccfc700ce018c8388f9908463e72838cfc70152019c3a1814f20e149c606b82ad0e5e44dc350800300d53f1e03380611f8e3b4466a86f71dba104c7da8ec89f8f01847e385a11f2a49c420b86bb0ced49c67e385a124df019c936c0610dde19da935c417083a3b1a934c0c3018200946f79139a27200fa930c41b08323d9a830c79f0b6e1e8a3d9c7b320c2108c83247b3883e1eca8bcc58b1c56107c70e458b882a106c20c90668a6714cc2c5926122f1499e0f38778a4c3105420c926124cb168471052618832106c20a80a924b719dc7ca9066a2f314cc2c580a900ce45e4838ce2b20e210847da9060a3530acc8d451798b16108c20f80a900ce41947178fb58cee3e5606180b708c2497424e458b8a66162c06180b700ce01847da849d22f2496c20b841d1d8e49747ca806100ce333433b525ba2f2496c7ca85a1016e030c24e925d0ced496e033806124973b542088ecca2f302dc061849d1f2a018466a80671da219dc76e925d08263b22831c01921723f7e2e686769f6b14cc03380611f6a3f7c81cced11d92104c76e4fdf9f6a3f1e03380611f8e3b1c20e8ed49f8f018420884171d993ed6299858b1f2a11847cdc5a10ced3e5606180bf22f13da637f82de9ec305340c681c49da70a141448e8c9d970a1c75245a1804a0064326864b07e1162e03380611db63b4c20b8ee08a6716842c5806700c2009400c85330a8a1be47698ee108263d8476540f7899e03dc7b1c4cf1ec53d6e01080190c9e193409745338b4214cc210841500ce3d6a7b2c45909393d6e2a290728a671684299858b0a8a3d6a7b1c02500320fc42e783ec9eb702a401280191eb63d842a58fc69ec3133c7b14f5b9eb6019c0318021003203547b2906320723e6c267818d025e04ac19881751ec23f7a7b2c41b1eca133c8344f65a0d2) (ReplayFast.packedGroup 6 0xb23a6c11523851cde337867686ab42344564131822a471a02bcc79233e2b7200cc05706aa00643a681310cde109412e843b09221cdc8c289d913ae1d4c33b478d922e045461947538c961d4c6e987910f621e3408a8b0c8f632554592475391761d4c3c6811516151e3669c8d2b0cfa35023a9c955166500661ad866f0cee18ac3478355087609742128493231e0064098849113ae192c3c680650c5e18ac03385a30c961ec43a987bd0f7e1edc08a85e11a81487e2f090f093b312443a7475f8332032a1aac42504ba19bc33b843b0ebe1cdc8c2862b0d1e192c1aa89d88ebf10ec3af8493231d47f60fe832a9a3b16c41c14d01822a0c9a638c5af18e122e608a832a8eb702a43ad47b589ba137c5e147b19ba61ed472087b090370f448ae479192aa22e23aac1b510351d4e3a98dd30ea91df6054877c8f1b1e446e9878c99e316cc9054ce7836e05e2663c9d70b39015e22d843b00ae1cdc25082f7054e07ac66347c383761f0a663c27f0596186a3cac64b0ced1d3e348868f0cbe36a23a6c01d003609fc062816a8e6f02ec05c827f004e05aa098c0fb02611b3e0db8b788d6b137426f8ba880af116c21d843d0cde0a040b4835b04e619dc315868f00ae463c01680ed042a0a9a02bc44b003204c422b875f0d6a019c032806100ae1d3c367874d022a02a439b46cf9a7234ac6978d1d1a6232a40cb803d057211c406786ce8e9f01940318d0119c6339c6788115067e1d3a35ac7930f2a1ad471a473780ca018c03087370e9e331c65c833f1959463e138816701952c364aa8b111c822c328c2c2c922f6068c01080ca961725545854a0f941e374c508517386c20e8a4ecc9d9148a46244e65141898644fe31383269177255445d49159c6a24524ebc2cb0c010d562e386250aa60d544eb5071a11a274a831c4df09c21fda830c1b70a85345e0688d16820703e40814a6381a6298a3a2c5a70e8941061e791f6a01f01748c246af81aa1aba39cc1950e711ade06986b68f77039c4db40878076021a3d9c05d0f75162e2c587b29f8f176c8fe4fbf832a04ea7dbc0e122812f262d38bc89f6b0b0c8b94d9d80723672172c0d905c9206623588188e7703ac39d473780621cda3ccc1a50f311e8e01c87a29f5f169487c4cb7835632da7d6c347214133160708cc49f5319bc3388171005205bc0638449034600fa7d2c31506bd35660d28d589b0b06946c24f9b888a110c25683b309ad3e662c4869e9f2f188c2854f9388ee110a7b8c0bb017a09e401584429e87122416580ca9e5b155c2e34f29805608ea788c63b06bd3c2e1e984529d9f08041464d9386ea1a32388c7110002003c6c94ec98c8a167a763c14b0f1d3a9e06b869e9d3b0eac1ff4e9181c2027a73ac283085d36a624182cb0bfd1a7e6d4869e9b23079c90f4d7fa082412c2de900e9aef0f4c8ae47cb8f961f1c27187d697a716cc2d685b719052f366bb8bcd0bb22f4a6bbc5e10bb62f1a5fccc2907a62fe25e5c5a50b6616c45e54bc197862f045de4d598212488a6a7c0db1b212c7e43e888307a621fa3cbc1a502651e2e32486f30e8f158401644a389be19920f8c1f1094517f60f4823a8bf717ec06485fc8e8b195433346b58f16137c3cb45a1861618a2299c58924550f1e20b8e7e815302a41e38533083610540318f9700c60184366925a8a67018c03080a90d9a0f1c65686771f2a1d12054c0a90d6a168429980a9163e0f1c3a1814509fa13ec3268d4f00c2152c3a384131d09342625384c08b4314cc58f80a91a121d0c0a385a11a9e1d1c6ac925d20c135667cd8d4f80c249a4371474780c21d1c7454d09815205143a14caf8dca29b23ccc50f02d91bd60c680d9226d09ae13586f5231d1e2625b86488a6702a429986b5828e1d0a299c0a90a66018466a86f70152042c6578ec909b21e2c1e683d10f121ad43cc4caf80c2335437b8fb4963f02a40308743163e32bc0a381491d7132be58f83c700c6018473884191f192c7e054810b0e864914030881100c62c7c6a78746963f01843a180a9028e330c085924510221d1a4d3c18d0f3703c409b46ef832a04da1e3c3c71f311b0e22b8531215e0fb21e3c6c30b420f1c03380610dde1d1a361c3c70d86019c03086ef0f361d1c3d9479f85b20e523a3c7470ced1e6e03385a11c5e177e2108e1c878f1b0c05480670f3e3edc2ef8faf078e019c6bb80610dde1e6a1e3c06700c63dc407880651f52042c7a1803300ae009400c8f1100ee033c4d38b1f0d62021422582491f4a04e40f186a30d2a44ac1e381191f8612e41f64b1f80ce3c44067810b1e8632ba4d3c0671e22033c0318f7100ca3ea40858f43006605d44d38fbf03261e3a4d3c021017e05ac1a5806722f63eb44d3828704923e924d3c06500ce3ea40f382b3019e2c7c13545df8152019c031879f1ee203c40328fa902161b0c7a180bf0042177c15686a119de45646bf8fbf134e05d46848f1122f605ac7d6834b227d342605486c30f3e019c4d3817500c63dc4078810b1e8601947d485df0d4245646bf86a90dfe0ab406b80b700320264140839105bd269e03380631ee203c40858f4300ca3ea42ef86a3225646e406b8033023212e44d38fc308423f2a4d3c067004a00641f6844b08c6021478847a7831a03544d3479f8f4e063403180671ab21b0c054815100c2))))) (q (q (q (ReplayFast.packedGroup 6 0x4a244858a2b244221f2944d29314564a2443e5293920e22b42ab865d06161684334929189760c9a449c163084a224c5158898a50f04549228e26963f015c1e08b1f084a4a1a49ed1c712794a3e8e38a8ca50f04548e3928725062aa258fd211084a23ac5038a2b147123ae4358971117f280c3a28a0090d7249c3a289288783058c1e0886b11e2225445f8a8f11d122fe21288ed146e23ac23f911f0bae167411390a9117e2c7c455486b80ae0f04435897f17c24a36040897d884a1142435ca8f0782015c43548f5809a0282435c42508fe21aa370c6e1223d21ae43588f512fa4a2e4b88bdd04022f9e192830b150d25f651b897b12fa447c2eb859d17ce42a44a64be7844e24d458fc30b21a923d65f38971130521ae490897113f90f060b183c111ee2a3c02b8163078221ac21288f525162c7a549c30b15254a2e2128bf391ca114c4854b1f884a21f458f844e91eb058c47a8bf2a513237c910c8a91e17080485a48f59e16114c47a4f0b91be0804941890d1beb12fc8ae4bf382c621f4515888290d721d45478425113a224c44c845387a6374c22982871aed0f065478057078237d408a8425131621ac0408f0b188921ae4358bf2a14b0efc9104df5884a2a3c49543c1951e0f0402b90a52512045494580811be94a2e9418bf4a51310944b98a2b1345429621290a5084a4a24329897117070454334832b09c608045c15289822a25c45fbcbf72507080419550a5a14a4a0a943c93d145624ca852c653022a4294942c669064e138c31384c507a6258a852c96f07060cac193856721494a0e4d28a2b12e90f061e08a8fa3863e4a51bc5570bc61702515c3d3089d28264f190df145501fe03f8dd28783015c1e046e18bae42a21e0c425151e0d2c51b83c100ff0f4c88f82b708a635dc040807f03ca1b8489d43c1946e109423f8a090782447c2eb859d0c3611dc07681671bc928de2128a36951f374c51bca01124e25c6040845090d725c4547820110d5281624180ca851b0204146492b925628dc502928187a60204229527f809a026a93dc2d30c35496e16982a0a41b471c5614f2d8b4e483202bc01902c6015c7965257822a463e19390a58c4e1312796c2f7184b0a8415182151667038404d490d8cd2187c329866b211213042b3890c8783280450185e3223d015e00c805708ee110c1e090b6947b096c3a9cd4f054d0d5633883750ea5015e12e8163084a015c9088355147a374c5998c2f0e8a3092599cdd31666244c0988ada9667374c90892451ba6389c3a28b32947b48441aa8c45147a3cb460e4a3d9e5a241c0988ac686ab3e5c1aa8dd30e8a28f21aaca371e5a28d202bc25d084a015c92d8c0680af49ec12e801902c6109402b8dd306aa34e69228c5486ab374c1aa81151c4e2fec48ac3d3098d0d5648a891280af49ec12e8163084a34e41aa84db0a9a03ac23b8057231d0d56852811506a942967138c489a73311412e8d3924ae312269cc25d1a72045471390a4a4fb32441b48acc9a7334e447d527b884a006412e847f242618ac3178a1b1ba6171451d85d70bc6166451a527989be38d223fc3b908fe110a92dcdd31811495e26f8c3f1ba630f2852cc551ba631227cbca391ba6290a788c21705413866788868e9af70da434140198032116c17b82a29a3b11dc2504853836e06cc4294c698c9a484a631c5b10b6a27da3aac7551185318606383868fa706dc3e94c2d89fa134a609c5b10b662f422b7c5b30add217e00f83b310bd30461f28e1890bf135c3c3c0fb02511e166bd854c8f0302a43c3405780ae374c054878080af02a43c240198032015c42f81731447009c014827f0192112242fc0c5018e495a3a7c02702e5015e00c80570ce21e5442f825d084a1d3c7cb8c6290d70c2c194485f8ce2315442f886b0f2a307a435cc2d0b62199c32b8a9e90bf19c43ca8a2318aa30443a7886b18261dc468e885e9827322c2d8866b09ce21ba435c77110d5304662a8c6118d21d3c68e8c6c81870094061405780320974212922324b6015c6088c13214a301c12e8dd2a14b10942828dd3092230f23b8c1130ee1304e2128dd318953046911825d084a304c93c90a51ba63042852c653092209742128dd3214a316a93cc4251ba6319a609c4251ba6319202bc01924b610946098057186238dc2488c18a4ef042c19340578922109462a805724df141461f4c13a4b6304c6368c6b0ca642942488c5ca4db0bdc15352698cb60da4340474f86b61d3a92dc67106b61d4a720c029003e04ba511c6710f2a288a061c0c30891288e12e8425141e109412e8dcb1445289633b862b0d15288e5128dd31445318e6e98c631c82319a7cbcf970b8d470e1e091c2a4af09fc0158448a48b138c5d2524389be30fa920c36915b548e631384c2a45703ac25052238ce21e528e1c3b30ae946161ba874e9a83120c3004d399ba6171c485861d214934ae2d8866a98571ebc3334c27a33e223a599c115121d2c360db817e961715442d2856895bb129c2d049d9985a178461249d78bb6178c61348bb822a044c3ec47bf89d22e32282c4a70a090d561aa890a8f7b19c41be87539ade1a3a00cc01902c610ec21e816102ba025c3a982a70f7a0bd470547bd8046030413f475383d61d4a3dbc2f9054d1d4e10a87528f631764615479185e60a9a3a9c27f0182) (ReplayFast.packedGroup 6 0x2e323dec0c3180d0c8e2538c3a80ff172403f40c380ae0c8c392848d01861e4c2fa85cb0f7a35e23c9c0c30f261a42191c0570646172c0f647278e4e1c523e4c5530b4224ea191c8970646015c3e4807f084a22749378c6b24f2317244ecc8b148a26cc650888318f122661e984c086470c8c44bc0570fb9225602a83f08647015c03f8322910b1954334487b879a137468443238f92015c212887b110a372c1914505a3f618a2191c4250646264c2828201216a2ae2191c653112a154c4ef8e35097618a425f832322b9225693c8c5a910b372c5109279144d21ee212887b1b96317c6378c67132a220e26f887d8402422243dc9d3149121ae0898e268fbb11dc24884448f93015c00c81ec8ec709e41af450598e61414632475184024712392c05703d91b8608887f88b8b18ac317859886ab18ec322859883db11dc222407fa386366a02bc07f00ae172c2e6816303da0d545f088ed12fe020458b817c86ab07b402b816300fe0d542e488e90b9a21fc10085c486ab0d540f6805702c601fc2e484250dc21c944b882010b962f9a392c5cd13011b863928a9a86ab07b403f80570b9617241aa842525150d562e685c90b960d542a9896d240a256a1aac425251625ea0f6c0570b9a172c0b1807f124227f444a80810b9625f44fe407f80ae172c2e485cd084a01fc908816303da286c1aa890912261d144874355a50e2fec6449281136107b602b807f02c607b41aa86e10b9617242128bf32422172c212875108a6238418988a88ea348442e4816325251b862e686e102c6222a370c6e1242217343a2816311091b862e485cd02c6220a1aac5cb242217242e684250dc20d54503845314710d561aa8453117d0d560b1889883db015c03f85cb0b92173421281ed022a0d549469283251d0d5608a893d1ba6097470c837502f2253c8e381b30fb907b690885cb0b9217340f6835508a622fc503443b86ea38621aac8eb147107b62e6892d0b9a1724908886a80ff015c212816300fe23dc2e585c90b9a311446b892a80ff10940f6835508a6015c2e48163087601fc456872586161d44193443b86aa4a340f643c18e4a1c521aac1ed00fe015c0b183550b92172c46f82010656044c3e4435580fe07b402b85cb0b920d5458f8bf50ca62e0a1aac5cb0b9204545fb41ed86aa07b402b85cd0b96058c03f887d022a471c499435580ae17342e5816300fe17244d2888312de268c08a8653250907b61e98425089d01fe02b85cb02c61724212807f03da114c2e589fe83db280444c808108a2280203fc16300ae1734212834b0b92172c43a892700fe247a02bc3c103da015c0b3887b0bea10ec24a877d0195015e91181ed02c6015c1aa8763113a221c4848f0b11611d8e43d85d702c61094908911f23de241a1aac1ed0782015c1aa84250ec6225c46bc115250604548e3893e912f238c644476390f6175c88f876290f719c45124763822a1d8c51d479386f60df46bc435586aa484421284910f26279c4f089e313ca137c79647938dc21e4c43d89f9147216a4520487b9456137c334908d0caa272a3c9c793146228e45208f97036e43e414183948f27199c335865509be28b2370c86b1259171685a88aa83db07b42e2816311cd07b637085c500ae0f040b4877d0c9610f4338875d08ae15d432186450c6e08740f6475d8afa15dc1f38e3a8dc30f0424880570782171443d88d70eba10ec21286e1112e1e4c61748979812301c10091c50b6a0c941858a728f2730843c98897169923ce180839e8dc325ec4bf86e112991d7621280570782171443d88d708761d744ee9213141e18cc12e835f02ce0dc46bc48d79416302446b897711e6308410091c522ba10745cc48f38ca6199c3df8c170b6a2e3a46bce3520c2306a43dca151862260c6118201238a30dc2da8b9a8f87137c46b45c5a44617123abc4e3173d144628886488b8b0f0424888f30b8a0f043e1875702c6244a3abc16310f610ec21287571196225e88f85d7139121ee0b1890a8f8723cc62a88f30b8a015c6248163084a1f0c43d820122ba0f4419581130f8d21ee440887b07a2137426381130f811f0e44b911f0bae186c16987c3072923ce51985c5078212440b1890d09be23ca519c5c5078212440b18c27112d274e4e9919f14652c7e10088b8941348e419448e3822a389c2718bbe8b8b015c1e085c5022a238c58f9283022a282258fc1151477471c5664a0992d20f4426384dd0922266a471c3c10b8a045447189df86560c9c3138621098a159c33348e3878217143b1c4910e9a30f22e2ca1b084a238c3b185c491270b2c1af476388761094449911f0bae277c3b189c982ce437430d4893912626f484684df092228623b0d08d1395171621288e3087628ec3b089c913c6196c909863302ce437430d85d70b8a445434048e39412447c24885d70c360b4c1ca838f036e238a515c9f11456271a504c38b147627241b48491141128ae271908c88bf0c0c22f48e3938e0da451948938b6a482a1e0c05702c62a3c44983c110fe22ac4748f0b11290f0602b83c1151e224c21288e312fe25c45f048e386aa1094471894d12e22d12471c42511c6447c2eb869106c249ec1c748e397ba25c44bd43138cba0c4a449c0570782058c9088b1f112628ac4718887121e24241e982011a9528ae21281632422)) (q (ReplayFast.packedGroup 6 0x6ec6f5835e94570864105908b1859250e1058219005924260c083348f7f0f2c2f287bf1c6917961e58c3d0bc91c66838908d1bea250a2f2d1fd09be19ac2da8505a11a2a12270c38705a20b342ce43cba5060f2c4cd84e1121228c21e5c98d181a138461e83cb061214149588a4313a2154c32d816322ee289a282c309256229221e5cc0d09c230f40b192d90796469463543cb8aa64b640ba8a1f04022b041e5825d14562ae4185865b07ab141419443cb840245741ea83cb0aa6374c2e18ecf0516179406980850d5a1c648d2843095832b046bb8201144d4b665248c6f236e21ca270cc41187a30340b184e1234a058c61d44e1994231bc439864f09c230044768ca319e22f62963d0b5154130f65538a33187a4b1c5198aa7180e137c519908d15514b1e5539283946631226fac201250637d484452a58b62421a947c4df211234242b3866a9273423449c49c590fa27128cfc5150a0d2ade2f692111a5a186a55ad08d15692a2e55b88ed1515352e1e98d77258e131a61cd1c50c1a0a0c9594add8242086419c426b855609aa553d19f02c6352c96c8c4117ce30fc50c8aa71872154c56e4d4b9a96056c0b18375233e4b8426f92a5251e4b9c8468aaca5cf423449b87510b4e16c455581f5155d4b8696c92daa33f467c96ccd4b02b6058c952c375062a3e9495281eb2195352e96c8d4b259e261a6a5cd4b25b2286296ed08d138d4b6696c92dd09be4b84972d08904024b8e8468936a5c3352c96c928f25b94b7e8ae84bf06554b766a592db943e2ac4785898ca5b3352c8cfca0b233e08044bb519fa16a2a526a5d19f25b24b6c3ab8d4aa5b7467c62052d9980a467e0b1864f25b623b496c92dd233e2a9440184e115114b7661d884f09c22fa296dd2d925b6467c26f8d2b155d4b6e5aa884f0376315c3cf898ca5b32a5441d909d18194b5e2ea8676a5ab28940654b8787a60f445c352d3946630f2968ca4f0e0e1462967c201216a2a9a4eec4850b39262e4ee898aa59b26147858aa4a59708047d752c98a2a1a0a229c42908a54b1e08581fd06714b160dd91ea9457145c1af836114561a0a270c4e125554b0e1e2856ca583176c95952bf929609525a8c51716a14af605c80c709414aee60883dd06394ae60d68390a56f16cc3a852b58b664822959c5530b851206240852e9983019c66052b184020c92957c113238d4ab609284d90672015437983eea5570f4c6844b9b8ce22e6a954c4eb17314a9e063849aa54b0dd47d2827901920b2c8e852a3820a0502950c36104ba3e9294fc48108894a7610d8578818300b462f80c1070e3e9294dc12104460ce294cc5db24d14a5e0fe90b4a3e308fc2cf42d7885247c216ac2d705aa293a94ac2bf06bd4a4e2408442a52309742e1528f89be38da4e7d08d139d4a3628a853ca5174a448ee5289846e167a435c4e710d52b168468e3515894a1e2e48586a50b17242be51fd954647f484652818a2a14224e2d08d138926fe84689be9c47388c260527b8a2a4842937c01d00560fb291cc04904a9469625391a4a46708742be5205a40a4612911c4df0ead488632b86551539481627084e5177547f62768844a3a72b0c26e8a829697474c5a551f9a3f227e451884dd142547e68fc906309d227aa8fcc9f109c628328e9c4e91671470e54c84e314f1461642d883109ba210a87cc5892465418618e835e8d6b418435a8c231819418660287571881317e62f8c1e9f8f03247cbc4070b391dfe054877e946726945194e3b84360ce271bc9c30cd1389e2ab8d9b8bb2170a6bcca311a972f9c33449c38cae270a520c5b70b5a2902633c59f0b3208e43004c6583da0f0a62fc0c104f131766228a1898b70e8412483a2988b13b43f84c278b6e27d2611c4ed09d220a260fc15f0059211e42384ef173d0c7618d831d0059305e1ba83a097fb366c2334bf7857e09e25f9c2cb0d192f9e32b8aa697c30f0c0164bdd89121a325cdc35f21b619225c7c119225a07025c1c3750d1d2d1632591d2962f0ecc2214ac1885238da51dc64b0ce20c6c2ae8648947310a47e34a3393fe1262515c61f0a0d28960e783a29423136c26c4a0f8852113a500c10b23f927fe2e4922293cb167c2cd89e3890e101a4f0c5cf07c647e24efc5db0b82187434049dd840242d455649d399160f4c5fe49c989d242324d2c64b0b9e484a4c1c081161925c616c897092ff0b64307497d8ab215e24b8c1b7072925be144832a888f0ecc223496d92da16c42db8bbe92db321c2da8bce8877461421d494f830205b24a6c3e3127b173c2ba492b9e162b6a493cf0b1581247e2e69212921f0ecc7c9490d89fa1342475c4e91749217e17782508033243400c8163095a217c4758f92921b23ac0f6472584021c92484cf0b1585241e28b8c4091ef1c8c12d48ed8b96484a475c01911d3172c63448e389b619a2392c3290e4a15b2470c4ad09a242bc1d988df80a60fba46bc55d041a15da3d7c7af0cd122fe2e48a8e9153157410785768f7b1c342ce4793846e15840fd4725878a042c26b40c3895a015402bc05109ad006602b807f0e4a172c06187931422307c00c87bd12fd22762e491c28f7b080485a8a9e8f27015c03f87bd0186015c0f684250f26175c88f8c068f2711dc3c947bd80ae01fc3de4897870e0d7a3dec0c30f7a303460783830b6a) (q (ReplayFast.packedGroup 6 0x263462b879f16a928a671a908d1565285e1e78be8938b2f644dc92b7194524ce33880f50c9a19dc230815b09a2191c256893306ea1f22060c0c125ca2712060c9c5018238da3f9c0f502b61fcc3e449fb8b6a16c44b3475981521d624e9c4af00aa0fba499ca2f1265273632384d118220f743c0831c938b030496d49bf817602e41c349b3948e24b44fc8a27149126564d8892b9256290a4c5d25d1bad1f2607a815b06be1f2413a82cb0d1a18e42688c1107ba317a499c933030215324bcc37d06f625e407a4985891e37524baca470b6627e2229c259008e094a060c453062a049419a8347018124d62d48c968183114c49a898b018219344768315024a19c44ca831501ea056c4c289749317114c49a898b018319c43268677062a049419c815b066a057c11f80c1095e135c37983b10cc2184c2ce498b8c9a23b418a81250ce2262c4cac4d30c724ab24c5c31501ea056c3c08975891e125c2a28991019524d64ba8453062a049419c815f0c9a19c433b85d515ba24d44c2c0a9211a1d9a4bac93908a524fe2148be88f530c54092833902b6057c3d449398c9a19c433b85d5062a049419c815f15ba1e0449ac20b1316250a499c46109b11eb60e98898804703d40e983750746057c0b1815b0ce20d7c15f8279003a008c01584b70eae17548c08677031218ac3d649259a860e8a44cc3471c59114e44c893f062a114c1848a31142d114e49a893f062a18cc44c8a4511da058c2299089040224e4684908d07a624ca229c9bf07a6114c684892488a7114c4e24935927e0c5444c8975211a24d24bad08d10fa270249fc93f148a22644ba8985132a38d44d949958c9e23b40b18e3518da274c68449859c6a30c24bac93f148a22644c28163139a265495589fb1c6a25d24fdc49101e9265671a8994939b2264522893f130a27345148d0907a237d471a89fa94532264522893f130a058c4e68e3510fa28a24e6c64f11da352c334865317d5261649f8899211a38d4551493f948a22645448a87130a24fc846887d139926165448163130a4b8c8468d0907a237d44de4985938a2612543c899153e22645228163152e03d42488a869513058c32788ed15822a2c5448ab49517193c4768a8b15134aac8468a889517181c327908d1a962a2a560c163153e193c4768a97150f423454384291e5a2a749409210952f423454b4a4591321fd469588989367291443e89b29573250c19947f58fea19a254fd08d153d2a9e1e98be8953326d41008a468adf0f442b74a278b66176c61c481b9326289c5db82011035226644c80f50922315462b8c0d19e22ea2519c65b156128be2458536945702f429b4a2186f617d434649c78a4a1a423d6c3750f5a193c097489982c630ec4938899138e4aac68483d117112266617889917f5283649389c7a1262f924ccce010d1526461bd835f05961a424bcc7810ead1f263e4827892770d1c1d04927894e30323f9c37b0ead1f2601187568f5b2e6c34647ab8b4a176461c476986f62fcc1af47578926122c06543cb8c8e4aea07ac0f507964b4a3a5ce3518951c6618587ab2119179608584d287970f2c51980f51552427442443cb9466312407ac71901ea0c541e58a2f124e26621e5c71901ea191c1e585e50e96136c26883c50eae1eb43f284ef12c11d5e07a874b0bca1c6418a87f309de27c23a5c74b0796154c38c80f50612191c39289868e9703d418a871925ba17921e5c9c70e960f2c38c81630eae25e449d89910cae129c3e447578ed21d5a4e3c3cb0aa61c6407a83150612271c506865702c645dc510474b879630f456287198e321d2c475886d09d62f423a5c0f50e3228ac3a5830914630c94100893e8e9728ac38c89b10e9603d43238aa494571c6407a83151486285e84689cc8f5b08048ae47ab89b649dc26947198f561c642f2855301ea0c2432387251bd64b8a3d5c5e501ea0c546228e368e331c642f280f506124ac455c92e28e3330f42f280f5062a2b045058e350e3117964c685e50796154c07a83090c8e1c922f2c0f5062a287a07ac5e5130e03d42f292ce8e8f157c3a3476984024b7a3abcf0b15311d0e2b0928881eb03d43a18c5d0ed103d63ab8125066a0d1c3a180f50eae0494329833902b619e40af866909b61ea626984af01811d5e3a185e50ed21d5c602476981ea38d43a140f58f521d0c3b48c5d09b6179409284d9078a310c3a28125067207f42f28a2b22c203d23d4c5e50f5628bc3d48c790f5a2a9a3d5c7690e8617946bc85530bca049419c81fd0ad6169c2d887ab1885262e84587bf87ba135a3d5c125067228ac07ac0f50f551eb60928a2b06711da62f28c3d18851d0e2f28a310bca0f2c09283390f5a28aa2f2c5e513161d0a2f2c76918d61d0c50b85e50a2e1efc6f5c4ed0fc51efe10083250c4e141a2f2c76918d613b43a185e50fc6136c100832b22ba042c3df493fa11a24fa635c74325ca1da23a1c76918d61d0c6224c6b8ed21d0c71b4ac1a0c6282a55cc4df12ed285e50b81632599285e3a18163142d2a96100832b064a042c31292c309ad1efe1e284d88ed34b6c3a1c7430e970f2c2f292790f7d0306105821901811d0e09283390e9608641058743211a1da4515474389b613b4269874321151dde32b8aa48e97049419a8347024a0ce410c820b145600943a5877718be) (ReplayFast.packedGroup 6 0x172432590a921ae19dc2ba846308ae1d2439d803e913b00943f5c64b11d900962e4864b004a085c1c2d0bb0aed036e06d809c83df156c1f08574804b172432589ff004a07bc51387eb1ebe0e1430d85ef0be2125c6358e890e4619dc3a4913910210e162e487eb0b0e07f40128f5f07c2289c46b83850eb628c21c2c0250fd63d7c1f08a270b92235c26483851516308a1c2c9ff0fd622742f78e890be2175c7af80250992136c32585c903de45dc1f08a2711ae15643258385007e424408386490ca219a403f8a2f16a922762e481ef0c351fae0f785c91822192c3f5889c953f05440a28e6e913b1724247864b153e19dc44e8dee982317240f78e36944f17241f492328fd742a48bb81d3091e317c1d141ef804a17245138f5f0b0e15641f083e9041a08f43f589e50c72134c08e81ef0c2e3e5a3f5c5c9144e161c124824b1ebe00944ff84db099e13f42a587ea944f289c125824910222d12513c2ef06060c0401285c90afa15dc1f4855d047621ee1a4872304ad00962e4802519651fae89287ea90df139c271882880ff2fac513402590f617240128ae7091e186c4ff807f21a6420c32590e915e61fe41c08349007e096412d81e9059e15c418f8605102b164c32447f983a606223b3c5150a99009618182ef10f627fc2e48767043a15c4125823d04920fb485b802507621fe426d8815091e072a40acce10a991fe68cb8ecf09f630423f5cf3f1a9638d440a886f0fd631f43fc47fb86ca1fea608d047206e40347928eb9207e3fd4235841b0b0a033c159869e90f7434c2e4908313fe192c63c9177070246140fe8571041a42dc18f803f0c92194435a8a8b1e3a304443d51858c9617248bb85770c7a191431b8d6500920d2412d5177958202e40e780e1193d31e686989ff0c961d9c10e820d049608f412483ed063e20441d886f30cc2185c2ce476786020bbc2e4864b0b0e15dc31e86450c6e15746b2823b00921d9a608ce3518f2287a43dc66910f51d9e1a482568eb71d6c05490b50ecd27ee60889fa950f0fa45435161895a12c40b9512f833205ca896c18901f6451a874c053025d31166228b7c9a8f02ec6a3509d888a00fa848c173017e00b2838c2a5054e0bac13f4a65844629921a9c26706a5418e5a484e316753cfe79f8e83248e397a80dd12d0231402689786ea9fb307b401f4fd585060e3a7b9c3e1095e135a79cc5c90aed1d3e3a782769e43403480d82851e4901fe03f889d25263c762e49083117e144a78acf1520123c841438fd89e2b3c5414182891e393c5678a82851fa93b3e15f827a993f327c33b4e89913a110a731c0b9254d38de5608ac50c3537d60f5827c9bab0c5419a4d79834605ca6a5c81310da1fdc3f48c7d84ce255249fcc3b127e31523a0cd390e811d263a4818919e203ec8a58053007e2fce1d9802c960f2fcc57c84e3160d2fce26f8bf290f730dc43d8c7c9a7334cc7a28e6302963ce2699cc6f1cf605447b94c6f828a051c744487b97b2300443d8c6e9487290c496426d8b7a09b2678c02b004e19bc0b9910b018e329e6f7803e98f30c9471c830b14b931b64838c3a9823470c2748c10945702e45154c6b892242e262fc2d10c092fae5f589b89897196c8484c45966e0d8c5714c4386ca0e4261ed029208a19f48244c238a26110c0b081ee924f249c61d4c1194e629e426f8a8295832b0430d4a65a13e2cf4608497992f22992608c11b06692a5e54b8c0986ca2bda601c3b11679211e611884697e713a457a4a4393b6099c5214beb9942099c59b4b9b8aee19142ad855d06722d4608d802c9697258426f895a967b0c5c18c802c950f0f845434ae7809e329a56ec969133613744c04ac5817602f43024ac188fa126a55ac47b09352a7e33b861b21d200fa54bcb5116792a2e296815d1ad92a2602e9270950f04945294a6595e20dac5374a55a40a46149548c1a94a747cc19c83170059291659885e3165528ce092833a945f1a04517867e9463422c016811d09a528be934836514aa145c5294a27966e255452449fba3a62a824e6c9cd16822d3426e8b60939b2d2c27184df167927161b28b04936740a480d838d1f7126561b2834e93230d8c40a471180be1c424c7cae706d629924bcc36906ca297207fc0fd01fe1922499c6531465206e0e580cb011a46d21e5c3711a65008e06084db079603d40e9854d02b6122c24984911266206c07a81d306ea008c1d1863b0c8a379434682c50bfe1cd42cf481b82c614da3f9cd3918111ea6606884f09ca2ea21e5c0f5092203041e587f30f52263c32989fb0ccd1ea606084db07961fcc40d87a912f1206e1e5881b01811f2627187c88fe71fcc4bc895d09de1f8a4bcc979174a13bc425497992f216d427787510fe125e653a89399e1627b23f9c4db062a206c3bf87f29037206c495c97709c6257241dd2451811206e40d84e3174e4a9459d481b971a1f26277883a8eb3300c2718b9c879724e41e589950eb226e44ab89b5253225023acc995136627147858adf144e2a0a1e5c81b0182136c3ac8a2f12ee1f2432383cb09a1206e49c80c11256136c4bc8c0d10360c2450f91cf109d206e07a84db12f21e04606816302b61d5c40d8991124e467a4bcc9cd0f9325e43e44a2f8fc613944ae493981ea058c49c80c109b628bc2a685151876249c2834a2f835a)))) (q (q (ReplayFast.packedGroup 6 0x15147d4873d035a1ca448785128e5305b40b880b9018e2492360c539071603442798039026e054428cce51038d13ce09b807d0ff2234c0d680d115e601f43fc8137071614e4892924309b61514279851903861b0436a8e6503be11c428f8e3511f11b06279841b224a1f34354c14b1e7913ce8928cff1cc23cdc01887a6878f15140d484d3096204fa09bc1ad02ea0f1c921813712760f1c29c854502ee449427985198322063479d44f382ee449467f838b09e649d479b44f3806203449524137878e33fc0d680d115e64a240ba8fa902ee0e2c29c864d1cc244940d18e55031a490c2a28e6508e213cc90281c50db21b545bd81df026e1464077850102d913ce67f8e610a8a399423884db00be01dc1c58539072e19dc72e846109e61b0488387290102147c71a8be889e70aa415582ad1cb639641ad9128878f4a2457981751f5224ec0d6838b0a72193425c84cf0a9a11ec5c592a706960dd41d3907f01f645ec3cc8cff05be1aa427983c71ced13ce28a836101a20e2c7b0814d0db21c8427990e710a11aa606880771cf63b4476c8eaf1d52016c0c6846b050a0aac88342dfa0fe014c954803101a20b7c0ab84191ec201ac0e28f851f021aa405782851ed10b7e01880d11ef601ac0e286a9015e063437f8f871f060a1416f4f7b829604a47c38f83066210b47bd52a9806241fc06886d90dba1ee437f806b02ae052c7c18f87050a0aac16f426384c60b7a953c1ad099e15340ba8796a51305d47d481ad0c9a4a242a684c91bc219dc5c584610192031c23b85131ae605b4013801b0052041c1f7835f0ba209e2952c14b1ca20712944c1ad0c9a05d47d4924588f62e2c1d1523387de00a40944b8b8cee1184953493b835a4a9449d9245254a047c9448461035a133c2a68f9503560d8428a817500fa04cc8bd8d2d06ea0e9c5c58331053d2e2e5c590e724654a9e6a180ed09394a96922805302ea1e1a492c49d07962492944c1ad248a133c2a681750c9a4a0e9098796a4f300c40365245a48a49de26984db24e32ea4334925d8cae29d2923c0b9018e1272922c1ad02ea13246c2854ca48715346c284d2a46725a40408b88a45f218c43892b510d92e2e4b58081171548b60b591c38036470a902d1252409488e0d4917e9d9f3b3c54f8e5ca40b06b479f51fd80aa00b41f09138885b0794141842c8f670acc3d94b199dde3ba458c8eeca3a726340408be8a03703c480d51c380520fba8d2c02b0052469280dc18d028a05dc01c901b0389469618f86f28d6f16f435b4b63828a3bc2462c8fd0fa206ec4624905808a04ba460c0e303b9217600d87228e5b160c91686ed0e5a16e23bccdc307fa003e00780150ef1205e40b81bb036e1f3240bc817036a23023ecc7d916c620940da88cc8fb31f6448281b310b91f660dd81b70fb1467e1d992928e4f1c9c2f54caf8b9242a21a2c05b00ba0d123d9c7b3195d465e2e682a0a30b2dec3cd45218a4211dc2895177859e17f289cc0550449438e84584d0a1af097468150bb86024a1c30d857d08fa181456282cf04aa42de0248722a123066444e508380aa2fca822c5890b0640ea753c2ad1d4d40fe0cc80eb22d540e60cc816a9aaf01646ab500d832a1e6a7abc471245d3cce073806103561b9a792c46b075e0fea357c53b03221aba080c1010f313c76073854515691106070847708b6026c00f84409d9f05440a58f329d13052c7bd4e439fea0cfc8144e3781ae01ba702c4f91a7137f60fe82548a6711cc0f185329bdf0c341a84da5822a131a6cec147028a3a2a6c3c31106c60d026a5c5cd05f6186a678c09b054d32ce326864909960ce24d3c145134d31e604b8d8698bf19b45a24c3d8b9e390a043c0d3010d308e0688d9c915317444544c198ce233c203ac18f00e902d613480b495a336941fd45338b122b4429940058dd21a9c035800514d93046248844292df25bc1ca42f985ee084c12d42e985f20ba40654bfd80a6434c0954a978abe101a545c2170b0d295632f85f90d1928be6c7869093ff172455b81f491ef014c1f6489d81d645a23dbc769020e05b23c0c1d50ae10e4e16c83928efb17cc6fe475b8222130a3a0c2c522d915c61bc83770195145e9218b9509d230621c2cf571d72051c7c641598a2e438a05fc08d0f6d01fe06280c70c01009632585c9004a086c1c240258b92009403f8097042e49b203fc025092200941f385c911ae01fc1f181ef0afa15d40fe864309ae04743ad802c80ff009444e89ff07ce13fc03f802100c2018c05b80bf025e07743be87810152488c3a0407f804a0f9c2e488d700fe15d42ad81590b92009403f85750ab6227427f89ff17fa252c35a857090f7162c81c45718a5a0d241c09031208e40a475c904508422a5c517407f804a22744ff83e70b92235c03f85590ae20d2443d80bb05de23da43dc349047621ec181825280ff01fc01285c911ae0f9c1ef815982c200b203fc5c90aee07f444e807f23f2295471c8b0680ff22742e488d7004a0f9c4ff83df005a0424083810102b213fc3258a8b069201fc70286510c912a2e29685c911ae09f43258a8b0afe0d241c0900d20523e348228e05187a01e415a81930c92278c2f885930bde40dc7fa80cb08e2079c06687789517192c1a486611c0a1922517c50518b101fe334807e87cf17241f3923293ff) (ReplayFast.packedGroup 6 0x3a0c0a78f6c924325e4622487f829e05540ab8f308d270354349487590ea0a1c1418f0890eb3c141428f78908b2d34465811513cd1f8637088448fb71f6c3f0887f022621d23f0c10f022224823edc7e10f8204543ed4f29859e3ca41b34eb59f163ad27b0c3ab224d2fe65fc8c829c8b14946b04e339c8a38bc2c48dbc9c0f01541f94dc18576381a6dacdb50b0616147194db59b8216046da48bb809e39ba009c01307f522860d1835e8ffb3b3c32447fb8ff61ff2370c8bb0dc222827aac3cf22393d2e20a8fc8969f041c0b54b118ace2e42551caa316220d8c5a74f3d81ca42da79dc557237d3cde180825a9dbf080471c4ed984364a1a3d7c10f0f5d3b5e14382851e953b4e121829e9d1f3ecc0a58f889c9f051c7aa4e4d8b0a3b5a725ce4d1d1e392c1418e4e9d1f0a141438e8e9da3172430d4ec98c763b22752c2831ddd3a3677485671de939367268e8d05123a923aec5cf0eb93b3e0158029063d08a61f1822918790c3e10982a0821b0c3c08683269003038c02347ed8fda200408a87c49d97193427d4eaf8c4a0c92756d1430e3d3aa617492d49d3348042b44e97a1f63c9274ac4e70fe13a4e0e9854c9d13107c7124e8181c2118c6dc4e7d83261e6a73dc11511b539e633a861a9cef240c08a8c1a9ce7193435a483d89c620f2737c64b0c9a2db2736c64b0c9a39b241ec4ef0b6a20f2736cc21186616cc5cc4e6b91de044c44f4e658bea186a730c4e71091397632d836b0d01396e7fc8f8f067e40aa72cc34711e539461b19085071e097492d4e3186c60e3a674c267210133761ba839e8f2f1e5c2894b8f8bae476a5c5c20124052dc600e8cdc95db012c0504ad9842e2a7e2e8857695170f8c268474189121d02535c2b705660aac7f54263871a0abc577413984c604e2531c64d0e6d26be078818d171d036e02180da9317013485c493b994e0ecc01f49258aa647522aac05309a10d3e1b58311069d14462ed85c2879319c428840878ba22a2a00ac289002a001c37291b90d32021c1038555079215a2446c5cf0af92226165889c910f487c4394231857208c239fc58505722b62394cb7115da0dac53546c188e63e6235bc5fb0bfe122434746ad859609fa28ec479081913262b8868e85bf0f3c2b4429781d615320e3c5b1241104de057900120da162483c40af815e3ffc2c09002815f16142c1906e810706b41c585390c9a2bcc09b84c9099e153428e81c7135e1f1c3568125023a19dc360808305be02bc1cb872906e102be57984c9099e14740e381ad135e1934922854c810706b462d87c7035a153423d805301a20e2c29c8397047e24941b8873f0502173414b8083038602bc0c686dd0d6e00c453146b79cda39e435b8e808dbb0b443004083852e0a041b880d10dae46e436e808305560ab40188e988e7f15cc2308cdd22711b7636e86ff06e2034471846ad95e61324267851d038e1f1c0d689af026e0e2c29c864d0e7e0a0433b85d30d5a221c16f46fd83861b6c37e46ad81a200ec04186ad0d6633bc36d81c3031602bc0c7818d01f604cc1a5913b1112055c7c1835b1f212226739917b1cd91f1e924815702963e3239fc73f038e14740d684c9099e1534579864d0f8d1cfe0e3851d0992133c09b8af3071614e41b8873f035a0e9c0d68af30992133c28e81c7135e014c32683310252009c674913886e30dc40ab814b1f0d0dc61b88e6e8f8f06b44d7847b17151cfe39482df85be055c744472981a20d3457786b3015e1b6c0e14371829a3aba16fce93029a39aa0e3c1ad0992133c2a6864d12764a0c49d8cff0e7e0e2c29c813701a2071c36b91b9035a1324267854d08f62bcc326867308c22e2c1d383a3153e0d2c1ba8371110e1f1c07d835b05be1ca23e3c46108f606ac4c5849d099e03446e387c6910f014c198857324651f1e8dc807d053e44d43e38083110e222444680310bb63a5a64fc3e10ba92a7e26787970a9928ae01880828f8f01f478a87c71d2a10647f0493b835a1324267854d023a01f4326847b034a43b45c58c9f234e2494230893b0b9a127405d81a50712058c515493b835a1324267864d00fa15340d28c9f1f2a118408e812500a624ec2b98cdd23f924ee0d684c9099e153408e807d0c9a11ec0d290ed1716327c8d389251f2a2bcc49d816314560f2a49dc389059a0952492c1a50a460dd40b947c7882e108c7698eac8e7f33fc41880d1071614e409b81c70db21ee493c89250e421b5428e81ad0992133c2a6847b15e601dc32684b90f8e04740d290ed1716469c278873f1c6a24ec757883305621a2476f493b9cf63b4476c818d08d61cba492c1ad0992133c2a687998a1e14c239ec0ff025114760d684c9099e1472394c03b069a3b2c041451da2361532279c1f704ed132657981ad09e613240a9851d0a9a0f1c69c451d8a8a1472360d16f233d147627984c901a22bcc09b807d0ff200e425c85390716406c36081ad00ee193467f91251cfa1b3473b8f3f0322017c23881c30dae1b548dc81df0e5e020c28e87291cda1cf473982bd055e3a04767847d17151cf60d1835b1ae51ca615a82851ce60e5c767451d83221b3423b85311716140454f851d055e0a1433c8e731b8e39b2264c0d1026e01f43fc84f3007212e429c838b035a19340e386d90dae1b1c8dc8119010a03bc22592430992)) (q (ReplayFast.packedGroup 6 0x62c6d0847b1dce032c0c680e71c8e052c1478efd1a363bdc4a88ee5021203bc89b871100f6105477c87991de90cf6010818b019a1b9a147c28f1dd6254477281951a363bdc0848ad11dde3bc43838247047e0cf47238ee9006a01bc3558d911aae1c5c2bf9262867b091c77f841b1c8d0a3e1478ee71fd63bbc68d8ef7067a3c042c489511dca0424778836f01aa400a1b7c195001d0a3e7f58eef1a363bdc19e8f010b120dbc4a88ee503160a3c7c38739067e354c779436f92a23b9407782bf05863bb4779833f19ca3efa147c33d1e023fac77789511dca03bc1a5815f15c20b0c779833f06de0a3c7df4ae19fd63bbc0748d1b1dee0cf4780858912a23b940c58f870e720cfc7798ef1072e075a19ecfeb1dde25447728195021203bc0c582c515c2370c19e902b067e3b9c779839b01d20dfc0af81d69b8700a4013807900f63bb46e18ef8a0573fac77782c515c225447728195021203bc89b814b16c6400e1278e46a00316240074feb8e0e3e1e4a88ee5032a346c77b81091f0a003a6e1c48304fe05a4224400f9b86003c2014ea5a0023bca39ccd1b1dee254477280ef0042062c06680cb08f611dc77e87391df13a36160823a9c3711ec2a2852e8273052c09c47158e2a3baa6e0cef3228a3bb26d4c9511dca00840c58d2d01da3bcc6f2833f1dd5364608487011dda01e46ab4d1b88f2346a6b3cd67149533968998d9099c7062c39a4c5395a23baa115c33f04552b86010818b019a45a24a8c18b22fd163e2c785970c910c760a5830381d63b9a084c95102123c041588b2e821311f44a882a90042009c0c580cb021209fc77682ab1dde0c0c8018fea86070c0c2ff4109855200844a880290036009c6728ce3063a042411d88158b1a20524a8c0211dd61de615d8f01031611f470d472d858a45a215bc0d502ae01b2003c6ed229e1c5c35083fd000e01c2136c2b704d9081e8908d908317081c777818b1b52391a103c0b915c23bac1568eff0316391c0628af30e46011c746801d003e00bc77481e30e5a29b43728699040e0a0414182791dd91cb62bf8585214e3bda0c5ceff03160354629419b8c2e12820c5cea515c23bac0c5819b1dee161420d8779057225420cdcae11dd63a940c5870d1df201ec396819b1e0237047798f871dca278e4f1802902813e1e15c833f149615fc8b34dc1833a069c773814b1dc91cb63868ef91b823bf475280c71f0e1b243964f8780f62b8477587b9201e2542763c1f704fd3a960538dc11dfa11c477b846d1df537065708eeb031606a40d5819f1dca3bcc7638ee68e0f036406b8ee7045e391a28fcf570a3e1c1c389419b9e0a3bfc5708eeb03363b940a58c5283370aec0c5819b1dce03547528dc095c32b840d08ee49e0b11cc2378ef71df71c3477c4ea58836108477b8e9d99fe3bd2570c1a30e2a391c0cc8ee702962b82629c1991dcd2cbe5688eee95c32b440628eef0273391c779838d055e03545968ee902720a04141921b1dd92b461218ef092a3068c779473f806a2cba396cceb1de9029620d80b3014a0aa41d7872d0afe17f4774803515a11cb60528dab006a3faa1e0cef507560f02117c22f0e2b091c778422f9dfe038c775872d0e0608bc77b902b2162011c776801f005e3ba474681e71d4908be39f8efb1f0e3bf43818ef50e5a3bac77f80610b0a104c1d5847107fa1c5489091a91dda0b2c1178ee503362272117ceeb1dfe161439f8efb0e063bd420983ab1f0e3bf423883fd0e2a44848d48eed0e2642f4396822f067e3bcc0ce8ae0845f08bc0088fbe8e7f1cb47758eff01c601845798ef5083a11f483c8ef70756254477691ff05963bcc6d08c531dfa3b94238833f0e7d25467758eff20f23bdc2c2872d15e63bd420e8061212203141688ef31e0a0cfc4a886ed0e2e3a7283cceeb0e5a40ac77681e71dfe2bcc07180470e463ba4746801f005e3a96913857f23521b9434c8ef1040e093c752472d95e63bfc7758f011dea41e48408efb083a3c2439650818a9613f283cceff0c123dea396cee91d1a1cb2837c42120db0d9c1d88ef4a057121c071806105961d7a570c061111108ce0c9805b067e2b848cc833d1b6e00441194ae180160034570501b9ffe0712801d00301ce391a801c1e503fa165477b8eff0afe033405e8035083601bc6d586a31df203b434c8eef0506081c74683b308ae110a800c397196d3ffe0a58b689aa7354c7784feb9de208fc7744fe19e123ba27d9c34b02ea05aa70dc2ad05663bbc70d8eec9f3311f434485450a693e561de89469f171bcc89e4f878a8e13f27c2c5851dfd3e0e0ca91251dc93e061ce8ef09ef73bbc6d4c24f1de116e616584831b52110c015827f123e09e2170c28305c10f062c08ef51d1a104c89383c10b713de63868ef69edb01e49334f69a2463bb2798cef5121f115c4874dc18b06359c6e04f09849a3bc2782d17f1dc9359e000800d1acd3a0e0338da10bf2067c24285490a69372677291511b912da609f8ee4965b08fc7784b25831645fa575c589075611cc20146fd885e0e340c786fc95af02340c44acf88f63582534c31103f10c3e2e682f7061d1ca63948b2d06c62b5a52ccacf16d20d8c5924a5794ae29a41b58aea94af0da41b28a5693231ca41b4836514b120963fd8991104920262fe825a8ff71fec4044c459f72) (q (ReplayFast.packedGroup 6 0x62c0338207032e451477685bd02763bac0f38021000e0ab400791a90dca1bb48d7871b0e0a09bc2f5834b0c0e127422584350a0205ca103c1351df201ec0018ef708f20084033800702763bac1568707031608c47b682071b8108c60018ef7045f15fc28e42078042001c09d8eeb055a1c1c007818b040e292a0cbcef308f2062c0cb818f1dfa3b9c68688b70a9207d429a413580063de2010c0031dee0084780846f1df50086010822f1df90086003813b1dd60ab438380611c8e254401081351de6000c77b8067031611d42368f011df20b448b5402192a23b9423480031dee019c00380611c8e062c7828f0104623bf42368ef922d60fd401085f1081e3b9a118cf051e0208be4a88ee500063bdc03080051d06459a001c00f031608bc058813f000508be0308e47000e1c1c09d8eeb055a3e141178efe8007001c09d8eeb055a0184723870703163b94119857f051e3c0477f847d083608bc2388efd000a15240018cbb1de5000e19f82310dd2453c85e86a10e62000c71b428f800e04ec77582ad0e0e0a3a119c00702763bac156870704663c04147c473200108ce772800702763bac15680611c8e062c77f847d0b0a106c3ce8ea7135a267c77c8efd000a15241198eed2352453c350836d1dea115c24d42338f06222209dc13b058e3bb41678f01000e1c1c0308e471dfe18245968ee9197e02d42de86fb1df21ee4487836d1de904ee032818b22d63be4119813b1ded08ce032818b0ed504ee032818b02761b9c77e413b80ca3bfc00380611c8e062c065847d1e0216041588f83135902d615582e0800f001c777407188ae1272003c0071dfd018e7ff8ee6800f314c003818b0b0616147808ef7058a3302003c0611c8e001c031806500ce01c47758ef708363bc41248ee903c600d403786a12286453c53680b30801001e05a8f0100c2391c0c58233051e3bac2ce82bb0276382c0658eed000e0b0c03c91a91de636dc17289511dca064c19f8f051acd0b960308e4708423bd46838f05201e3bf2147c0611c8e003c0c58de505ca3bdc11e8ee9051e04fc03842e58582338a119c23318a50a3e0308e47083600d42349148846702d478080611c8e062c15d813b1c16032c77680072352453c35082331dee11cc117423380c2391c83780611c8e01bc01b906c82770aec0308e4703160324234813b045e1cd477b422f88361a7a09dc0611c8e254403840b5831601ca030cf7b1e1202d4780806101ce062c09d847901963ba438a8eff0c120aa4383822f1dce160c0f18a6d19b236dc14186fb1dda0b941648ef2816b0184073818b027611e4065870705a608bc773800f059e0b2c1688eeb1dda3bcc1c68f091dd22c6421680b5040f0cfc5b4413b81ce08bc773806103163bdc09d82071e0211f406582cf05960b447758eed1de646a46db86fb1cea3f82103cef71dfe18247848af3078104ee0738eff00c2062c2c285811dd63c04167916882730eec26b41359dca064c6e4407180e21c1c777818b00d2001c39a8ef7083620a2038c0d51dce1c1c777818b22a23e0488840079c8e035477387071dde029c066800f0316032416282c1057e3c047758eed0b0646a4376871700e23bdc20d8139000e0ebc1d58ef91dea04fc22b91510a96126a038ce4712a2035477387071dde062c7728ef1073a01c4888915080e31c1c77782c11dd60b0c779833f058a3c042c182bf1dda46a48a786a10dd242f40518135000601c42108e9c8273106c89341098322461a077c193164a3b92039c0ed0e5900167738e47029600140398eef1de23a9405380b100ca02a63c78eea800b062c00282c50ec901ce0a580a70162003c0c580651dd63d6c0548ef300e632dc353838b0db6406c29c80ee800b3b9c7238eef000a3bac0848e47004204e2084cee71c8e001477584690316008434485351dce391c0a5818b0a8a375c30185951dee498441440058042052c05380b10166003c0c58f5b1de632dc1c580ef0a72375c80d86030db615fc00240ef8d1211a429a4021859e0b447758f5b1de5003e0148d1b1dee003c234847108d63bf477c850f0891003e4a88ee5021203bc010818b051e3bf409d800f1e02370c24480cb01d633840738ee71dde391c0a586f4801f346c77b836f1dd616241478efd02760cf44a88ee502120084007818d1b423b9a09dc36f1dd6346c77b89511dca042421b813b0e223c042c482331de60b2477691a90dda1c5c8c58aeb1df214c477a413b81920dbc775828f1dfa346c77b89511dca03bc05187071dde36a416282bf02763c0477686d10b12081a388c36f1dd62544772810901de0b441658ef31dda064c19f8e28886f0dbc775828f1dfa2544772810901de143c77c807b0e2210dc78082d11de6064c6d344378e220a3c77e850f1df214041b78eeb1a363bdc4a88ee50212162411984371de616f41648eec8e2303241478efd12a23b9407780a30e0e3bbc6d482c5057e04ec7808eed0d961c6c388454783ce43e21b7c36f058e3bb403c810905823bbc38389511dca016c1668ef3032646645bd80ef0a8e3b9c89b873316c6091c72347119a363bdc280850f10323be22a3c22f1c8e0dbc1608eef0e0e254477282cd1de6064c1638eed00f2032405d828f1dfa0424077818b226e45441fc854702c214ba1b7c28f1dfa0cf44a88ee50042) (ReplayFast.packedGroup 6 0x23341b588a4852f0a5c0eb854c8fef1fdc7358111021e284a3fbc8430fae04543fb4b2d81de21c2592c36319e525d66318974916b0d941b188b489bb0f3426e84c70a8605dc22a48ff821e44fc3ad4859861a473a42bcf471b3a3dd2410c1b718850ae68e184d6856b0ae415a8fe68fa71f4c5ae88ff0366215a3eac859104206dc3ea46cf98f61b3c48b4a59a42e144a52bca5714b12c661b28dee95d718ec31986410c8e3b1a570c6450c76190432381f716361ab42cd4ab3820e05c2329c6570ca62aca3c7c0eb0f1d2b460d58f9884570ae41154ab7833e3572544c5c921751d2633887488047159401140c18aca0302502ca0503e929b62359258807703b401d400581da0012525c0cf24f10c0e0a4900c830f061c181431d83020c72515c5cd20e1242618a8908940b48ec55b41038036040a4d6c14918dd1ea63ba87a882730ec409c4809901209624cfc0dd1b71030e28780c292a301448724129825204b402990be929f0a14515493580a200b48a3822507c2438a038c47700e1231e0d19144903f104c7b04603a422180c0fa47d38fa606d40dd88c68fa71f4c40f48b78b4e2f1a1a8c62706a121d62e68d6a904b1e7407a481985fe073c1d3480b88f602e429a47fb81f2041426947d9a21a38fa3e4c5d31ad51f1e24486008f6716cc843479d8ba6484a3ccc64b249d1e3e23e800e8f070f8c7af46e58ba20bcc7884699852e12722f0c7390e020d7a1a6d0111e4e0a1480e4205840a325c2f18c9c840b176c2f08c948337326c65185d9194104367478eb280bb173c21e83df08cd00ee23e819a802b078c02e8289007601dc372801523721a6434a834d021a08123bcc01f128d1dd63e4882909ce2e323b5c54b15d11a7e34f88751e0d03a607481dc8e9f014c26790d3025d1cfe7d38f7d02963a6a39cc2cd04751cce0d1838683cf079c3d94731836605e2374c6e90d1d1cb61b589488e433abc2b5471f8b6616c45ec4715970e2e5c1e78be28e230bfc1d347078246133c5f04705831a070230ac6150ced1bb632f85250bee1a2a374c3a1073e1d04346406780ce300a373c16b02e2069428946d180a639041f8469f80fa21d47bb82891efd1a4e1de84068d130074013812a8c070b3469d45eb81763542278c027005649bc3ae83f0890327a41e989ea8893048408d8746886f014c68a44358662451a216c0dd013d029e278871f0e42450c36c83fb0162029c0e0440f88e214ec1fd8ead09e1100632f868e87833324347439d86c60dac5a1438584ce389a1b7c5cd14c50db610f8a52867f03ec0b6433d80962cca18ec0fb033205b2181c0dd05cb012c04d42e186320502159c7d903b63ee2001c00317a60acc2da85af19010ace5e982b319190b1e315863521290ace2b28bd312690ab6015827c851f0d6c6ac426f835607d2119ce170af108c62e6821524d908be0908006840f0bbc73241978af2191419c419387ca135a0c5c1b3072104ee014801f0251019603282cf140904d623b90f28017002c7918f1705063c7a077c917021e291a061c1a5090102de1c280b71e6a055473840b7829e052472f40b385f60e7a054c5cd0ba61272052c2b31ed901d63e38c4480c7042c3164061878a109463c402f824e030c003402183321d3c6ea80fb129d003e1689170801b1fec412836906d6202a005c00b20160a1c7ed400b85120a147eb4005858a3532001cbc117922f2c5ea4001801a3bac568800d1dd6254477280611c8e002c773814b000202cc00180cd1dde0aac0028eed1dee3bfc38080a50afe3be46cb8f30801b000400180b70ef1002e0758002800b00041558eed05623c0415687751dd5000600180eb0002001477c800b1ef100164a88ee500c211bc236800480172544772800300c211cc23880eb000b3c040028efc80032544772800300c2391c18e8000800f0c5419c400180ea001c0008eeb001a002c7778003019a0184723805922aa00bc01b8035001e3bd2006c0791dda0d6c58d400192a23b9400180611c8e0c7400389511dca0184723800d0716000435380630db63b9c0c6817d0d25000600180cd00c2391c035807500020082031c3991de1003600389511dca000c0068063004101d600189511dca018e0c683028043002c77789511dca01845448e46801b01e47b4400b81da000a003c9511dca000c06680611c8e3bcc0c980071dde03a4773814b01522cbc003c003019a0184723805912a23b94779819300161cbc36a800d1dd60cfc003400d92a23b94779819300c2391c02c8003019a002c39786a1001a3bd4010802f006a003e77481e9000602ec05b80611c8e003c11d857f005a2fcc1d88ef91dee26b477f402192a23b94779819300c2391c02c8003019a002c007818b00424552006c0611c8e00dc031400b9de625447728001001a002c77480630d42453c1158b2d1dd5018e00180cd00c2391c007818b00d6008607580628017000c18180611c8e002c4a88ee5000603340a5873e800f25447728193000603340308e4700b2003c0c580eb01da3b9c777838d00ea3ecc34940038042000c77b8067000e04ec77582ad00c2391c3838059031611e409a8eff01960b2c776807901de46647b687b90afe0db42048ef481df04d40018ef700ce11e40c580cb05a203bc779413580063bdc11781351df23c040018ef708f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ea42e68664838f1dfc189850b038e148c24b848f0ae2132434886390bea144c81f84fb0a99199633285a7140a2e8a3dacba90cca25742d38ba514ea2e8c18891d703e9171e3bf89612186186424b848f0ae2469a189c31317421ad43da84c10c3e19a45d443138a162bdc0e3866d0a4648444418cc90626171a441c8831c9d0c4e29192110625171e2918bbf177a258c2ab82670b86171c2eb84251c22390a441c99915ee220c4ae49998a1626645d0866d0b9a19dc1f586b509ea1ed471049998a162bdc0e3866d0a4648445d089611fbe0c4a4b0c77f0a4618ac0ae899886270c4c441cb3b174a099c8428a74862725a44b28313126120ae13385c28f6b0f4c5c046658f6a19923bbc5230eed1ed630e865723aa29c23bbce550d3214f631c85208a172e9c5d08ba90b623302283c77f0cbe1bb426444df960e2bfa1a8c5151e5a137a163d21103ea14541b083510a0d071e16381c70f522e64442877724f62e4a26fd21114f9071e285882b038e0b1c2e5866d235a137c5d78bb713de257c4418bac89bf071c33682c70b9646b457b850b105614f48fc84df1dbe1dc63da8bb88a7b1dc433685cb235a14f446ac9f91dbe25a229ecf2d0a7a4a3c4b0453d8cda172c8d689f10a7a27d23b8c5cb17861d364428a051779142e4158af7058e071c5d089f30eb2142c5db89ef175a1d3446a450b8d6a142a3acc66d212a18ac17b81eb99e647b40f582c984fe1ab4164868c8a17129c68483c50a161d641868d010ee1142e63c84250a1527ce33689758b9646b229ed27b0a79259e3368cc8924b28145d8482b838e1244163477191b64224335856709811d6625389f90a0e1454796921113e91c86273875a8dd3080439042c7971a2cfc0e3875900061dc457f8bc30dd225d454182c712d22f0c00186e91e1625d2163c2c7176d1ba63bf865f068e2bec374896906c22a0c18881f917a11dc60018925105616c44b389750ee22ed24b3c77f0cbe0d1c57d86e912ce0d84540831103f22f3a415cafd13e629ec957882a95fb1dfc32f834714f61ba4188836119762bee1a382f3042639d2492cafb0b622bf23acc75917510b1e41782c7177646dc41842c78efe18ac4fc82c711b6391c492868f0a4e14940bc82e91bc124961bc816e905f174c8614759838e2cfc5d9875910762ed44fb87718ee220ba163c2c7012e39c241dc7a91a551d6657b8759176a129c5408bcf0aa624923acc83b14ee195c3ac483b894e2f1c32b89250cca154c41d4bc7978e24c453f91c50e8a30e40fe8a7d0bae197c34690cb06c20c240fc4bc78ba62f1a738c77f03a646d405c80c70a4e1322735c64f21292cfe57b8ba11ce22cfc73585b1164a2a02738caf719822d04735cb25150539962e98097054933068e68a74978f193c8614bb397862ecc33547598eb2199259fcb3f0b622d025c8c77f1bad071e0e38b80924b0c4432b8628838f2e7457b81c7172224945ca8b990852154c2e3826712b61d142e68a051725249649292110a2a129c1e9909917a220ec6844925894e24945e3909317a12f1e73588b6924b0f4c49291f5178d2e465c884a721262efa5d9ce651785071e5c08b8d038e2ed47358bce838f39c41e98cc1176e071c5d94cc19ce20f4c6608a0f12d933061e9920919822f4273ace7523c139c67388bbe9ceb096c8e083a69ce32ebc735c4a721253996273882a998348048ea4b5d8efe330417f8b5c9cbf0f4c5854aa797322a9c5e1496190fa258272ac77f0a462f7c7214e4f94ea27b446981311719391e73d8b989c87148c3454ab98efe2ae271bcb830c5618e41ba84010d22386428990c30876172c2dc4e298a461532707d12f0311382e1ee84d096a31dfc0908b509bcb17fc3484dc987560f5a6e1c1ad0a81365e6cb83349b83172c6b54d57824a355a6dcc1251b2e37da6dbc14b028a32a26d4c64d2185369e18a8be09b2f191c2694d91824a135a6b3ce4b1e2a053c34f4d5d8bfe1a2a6acd1931e49355e6fb8d538c8e135a6a8c5d11ad535360fe856c9a770d8c7ea90849a37049426c4cf3812e174c15340a3814601b2672c1910381338e7218f8c99c3049466cc4d70c8e0cd2664c5cd235933062b886e8997f066c82f4cbb977e07e44b14cb785922baa07bc5cf01ed325e2ec860a9903417c82b85bd202d0f5608a83d498272cd42d98afe92db25b46448c1319392b7632686b51c79137e26f8adc98df173c2c34c638d160e22629c26705191dde334861f0a0e1dda622d08b09ad300e02f847323292fc6337864917c712d4259802c97bf1a3c3c7854c909b13bc4264b85817202ec291837f0d212d3e7278eb2917b068c1ac8b4e914b2e145ef83d117e1140e28188a511792f861ba835e97a7006470944df89c6137c4b04bc9832206547ba497789c625da5e0c0011ea20a147a94b879dae00023a0c68d0e821a3a5b4c03301aa0544035420581da12820cdc20503352d8e5368e0f1e492d761cf8781074d2d0e32384af0962250c6fb4b33908e213c5d484eb18812cbe31d86450b352c0605e80c703ad128e34985a287ab137c2a984c7240e0f542b384a294a3302458049bb842e0bdc9428e81054d23c60ce83c0919b053472a47e19a9e0a7a370c6e10fc223c40878a14914726ec451811514a1140e4528502916b000c82342158412085401648a5916a) (ReplayFast.packedGroup 6 0x13bc5d54829905216d44244a0b9d2a282a432c8650b6a20ca528c0fb02e127d608f802c93a7122459f45f78bf217dc06549bd83aa1c424d7c31521960d1c4b2c2191baa257e07d812a8c230b4c30847ff862a0d1c87547d9836647aa1b5c145135d05661b581588f8742a42e58ae88e2b1c5453a918915ed16c61c881ad0b611d9e3e188d08e8b0e440d6876721cd141671a80210a091c7e092871e8b634b242a6450b8a1616c45d0471f9686134a285c38300422a1428591cc8e2b00845d5461583a61f64749450b80422f1438f8bd6873b142c1ce8a60806b00d43d3439d8a160e74572450b94a20d8c6048a8486a33e44761814b1f810b1e0fb827c838f470c3bf402197522e74163850b06ea07d43ff8ba100421d1440683508043142c5ce81c7058e18543368dbb0041185647483750c9a2ed430a8715234e24e6847816d067e0ae230ac3750cda149c0cc86910c2a0e8a492c64d098a136c4e943518e8a29f2163c2c71742071c492835112ca24e44af496594ee26f449884ad1549249628581c706de17343a2892492bf24744af84ad0e3120364fa8f0b12c90b1e33681c70a162e84163880d0ffe14fc4988dc114fe46f453847ff9bae142a1a8c50b058e2e840e38cbb06a20b1c29fc65715f10d464538a790ffe13b40da83510a7d2be65998668901b29341638af90cae426c4064dd7838e19b443a4dbb90ea03d22f2c4a50bc92e764148ba11b76142c5d48b3b03660e441b0874503ea2e8a163cba10a161d1457b8ba3058e197c2f68e431739373e27e8fb8997719343368125199219dc07a85cb197536ee53a8dbb038e142c5d0864d0cda3f7c4aec9ed1e1625726ddc8d3038e04945a1927694230f140858a1097731adc34640219772008214bc1670a460a5a6d3c77109a52e965d2868a8f0b42bc29187849b4306cc3cf4d7186c637ba6afc0bb1ae10bd617382f5019534b657982549a57357c3484d13960217fa3a0c39b0e81342629184591c2534062938de499bb35e40b985270d1d330623287f8997713f485784d309b212c425783ef009e383a622c5250a4e0ddc40d47fd8ffa110a61cc4fd09b1274e0928db909b2274c2694c1f824a37525f9c5d521850dc61b88fb097e323847094be3846e48c25c6c771046e2792332c2570cca094a533c2571e7a094a332c0e50e45128e0928b43185910ae321864709450f56381894b03110bc60e58dcf01950a6e4a5829b04a9071e5c681c707aa19941ba82f10332299a178c1c707aa199421582f106ea0c041d18bc381d60762512c68906711c5618287148857071c1ea8665176a0dd418083a303aa07343be842b0d210bc61788301138f058c1ba83a3144a07243be91d10ecb11ec34842f186ea074c1d182f10ec91c563f7877d138d199638a86b517522e840e383d50e2a2f0c5f18bf1025a13fc2d88f670cca234a5f8c715038e0f545e1802117c70dd441286330c560d7c0ad8b830d1a2ec40768a2480430d1c0108cdd182e059c17f81d897bf0bfc3624bc38e2a12622d8c5b1174d1c563d48714977702ec24e4715838e0f5438a8bc317760dd427d812d11a619947b38003080229542938756978f07540654715838e0f545d08bbb178613ec09688d307d619947ae8aa71a561c525e1c1d3246e0bb43b2c4fb1d26149c3b24bbb838e0f545dcc021176b148c71b40219b4e0c541a38cdd182e43ac176802087ab0f545c640df81be027a5d9c0811e251dfe3bf8c4497631dfc7a1475f8efe1d7a5d7c77f17e12eb63bf8be2974b1dfc5ef49518efe25425a1c77f16851d063bf8740842b1dfc10a478f8efe1e3a463c77f118d1f663bf87d8926b1dfc49a445f8efe117a383c77f0e0d0db63bf836c84671dfc11944f18efe13c23a3c77f0e8d11263bf8448973f1dfc8b54b9b8efe3e2a5c0c77f210501ce3bf8072801f1dfc0074b3f8efe3aa259ec77f1c2d1b163bf86c493ff1dfc4ff4b078efe438a444c77f11112bf63bf906085d31dfc17445718efe15c23c0c77f0f0122763bf889c95f71dfc81f477d8efe1df2543c77f173529963bf8c1e94a71dfc5f94a318efe29921e5c77f079527c63bf8a3093df1dfc59e49998efe2a1a3abc77f0ead26163bf898492c71dfc529481b8efe206a4a1c77f12851d763bf875c8f171dfc3c549618efe45b247fc77f228923563bf8fb4919f1dfc6dd41cb8efe072a441c77f1c0121f63bf8da090d71dfc689483b8efe34b23b2c77f0ec91fbe3bf90dc8f6b1dfc84f40cb8efe032a016c77f00591dc63bf908a87ab0f5435a92708c3f173450243d587aa2cea262cfdf01810f5641483d50c3e131446d89f90f5223fa262c86b13d90f560e383d51742187c24881630e4213144188745105913165d0877113f22edc08984a7154e13123b8c4e710d63cb44fa47218efe197c9088a210a4e375a30fc66d07aa071c3278d3517421dc44148ba10c3e236c08887308c3f139c711866907a6187c39088ce8ee3193c33687599fbe1ea4060474d8f5219aa332c11502221fba264c429223d0f565d08ba910762e9a189c79d0045071e5c6850b038e0c4c2e5866d235a124457b8ba117522e7c4698ba513da0c341ea431395ee071c28585cb0cda1d648d684910626235435a895d10fa27b2189cbc30ee21d320e3cb8d038e142c57b86b506261ed45d043139742)) (q (ReplayFast.packedGroup 6 0x14fc27e8a8a909316bc4578abf09d21ebc402483f85f6271a41ac5cd137520ce6f082a0901b29f44068bbc8eeb477c5164587879a229229fc7750a7e161a414c63714b1209e53e85ab150114fe0be85af0a7e198e27184ef107d16c662f80248b0f42340be888514f914fe2d7817d0a7e1d842d785b702fa423454e8ad32112388c0fe83c5250914fe2d785b5211a2b1a26ec207047505f60be808709b914164138ac089bb13742c3817d0a161734634871482fb161c26e85050a1605f441a821b109905f62c384dd0a0a142c331817d24ba278433484db0b62197c3bb8ba50a4e14fc19f88488b63161c282882902fa29d492e866909b62e9c49185b112d620cc6d088dc9093134c7b98849000d14fe26e85870a0a198c43b850a82fb161c28284dd0a16278429f817c912308443b846638b0e1374282850b13c2198c0beca7f1262229c0be8a70909b26644be484989621ed2414c4dd0b0e1414285874b1069198e2c384dd0a0a20a428589e10ab225f41e283e907c2198c4484835909a20d42c3882983fa20a241ac58709ba1414285855912fa0fa41f089ed0cc720d438c417d8102114488e8429078a29dc855810b02f9141628292870436161c26e850513c24a1c0fe8f5f078a27fc0128663105342d44f646639262229c88e8a708a0b20a428284db0cc622c42c3802114ea2cec2d88848916322c442388289163161c5d0858712ba21362c38a74908f0c0444c83471c6a07344c24829908e14162c385048feb148c41445878b0e16dc42687f490ef156410d895110df0fa41f0896313de27d411b81fb212e3f1c13d47f58b6e161c3fa48358c722e32414c8bd0d1d1d2e4a88fad21de18761f0831713e9161e30e80870c3a187c2da85870e95209e07082a28f9b252c12d461d89ba137c7af83c50ab225344ff80251db2187427787678fc620d488e87cc8c3b4a1c26e864d0b92484c7af88770bae187494347458cbe17b40fa92110a4e29e4166872106fd16c61b485b089bf137c2c3c4ef1051137e84685b51551137626e808709ba15643258767139a29cc5ca895b0e8a4a7410d83c50b0e19cc2e78827167222c426f886f24e62bd226fc4df211922c64ad8b7f223a2342413c767139a1d145398657068e209c46989fa904f1d141a384dd0ab24a7410d88b08e8b1d9c4e68a7313d64a5c3b389cd13d629cc1858745172e195c26e897d0b0e173c50a8b39211a256c193879f02a6209a50ad0d313d627ec50a90e9107928564688327021e209a4fdc6b50cd1273e2778668939b1d143b385b7181521be0038315045e058c0ad8d650302197c27d8ddb0a991d9e3b384dd043613744be83c510de388a458c5870b9e434c45849778222000248dc64b0b9e430a473ccdd02ba148c1e048d389f61852458c97d0676014c0954517843631ba26fc9fb0a2e27345a580f524e6137a3b3c86f11621d9c4f648b191621d142db84e3139d22c6271876789ba1d9c84448ad83fa22b23b3c1fd0ecd22b61e2897c914704b4000483d95ce1fe23b3c8a312f91d1626e808709ba4a1c10d876709ba27fc3a2928703fa3d7c1e280250d6a1244456897711ce44745ed476789ba4a1c10d84dd13fe4a1c3a281fd14291d1626e8ed90e8913867d281a309c11d1641e84dd250e07f44ff80251162138c3b390630e8a2eaa3b3c4e30ece22e48fc48b189ba3d7c451c3c51c4521de30d823d10ed20f626e928703fa20f4451821b115b29cc85a89ea914713744ff8025250e086c41e88d313da04c453a487799fe167241ec4dd0b92192c909883d09ba27fc54a8c0f23122c1241ec4dd010e13742e4864b2426137465785d709ba27fc0128f5f078a138c943821b211a20f450d8da5116120f641e88a31236369443b48a384ce130431185c2907b228c26344dd945200842db85b5188e28a4010883d0b6a197c50285ed03ea484430f86750b9629e41f582cd1ce2180c39080f509ba423454d44dd8b6a42345468abd09ba22b2738c66d06ea06ac5c8887d08f63ccc27a889910f639863498ecf128d28a63ba8a288e8b136c3a28a748ef31de43914e4f81d61d7a723c943000d38de1c48e35817608e42294b21a3b22c823a2c3690e892966321852314b2390a70bc8c116a7036c0c449d5817a0c1a3a9c75304a924f61ef893c8c3b07f430e4923967616dc5a940ff81fe04aa30ed089143619a430e85c313aa099c4914c278ab248d41d889e4947f076c69c475d8b9e1d724fbc9f70b56309a4fbc9f70b5e28fa4a8c21b12a122362e780f7111a04742ba49e985e646aa10ec21d041a00b24a8c579032e24762ad855d13e90db64fa836c91c7238c2694891923a27a488e88908aeb07bc32585750c8618f431b89509c031ea43344a159c6a422450a4855918a06cc0db88549bc349fc151478f87c6431c545475d8afa0f7c3ae40b39a961e3c0594495892a123406544c58ce21312603ce61180d375e33889748bcb155c1868655110a18a419384db0bc931c62da8c709977117c12a4c09803602725e2cbc50b5e32121d2c49b15d203b41d24bd7a45a42aa3cbc4ad0f2d2e763b88648967f193433784ad0c912be613982a095ef12d481c4ae589a627d609389f4952f069429a4a85892e032a53cc59d0b36121454b4a61823e1d1a2aac55509a525464a884d690cb015491c484990ca) (q (ReplayFast.packedGroup 6 0x99c4c04a15840a48ac1d34a038192444a4ffc2c50bfd264681e8ffb0b0a412a4b6c19b13211ffe75c8415206d1d2e5e88c9d12da16b43a588b7192915ee860922a843f15ec10f86238ffe0cea2b4c3d10ad2188c26049dd82b614dc2f789dc93f700a40b542fd85fa026c51549f7859e1a32334cd830cd10d5e31d86ad06ae1a324f6c7f50c9127ae291920e939f0c6c13989cd91420cfa46ec02b05ee08542e68af88f6b230c3da875c9163064c19a480391ba200c45888dd09de29d2114c1fd021608a24a9c1b512a5272e0d9836c93930f844f749c7821630b217ec5cd01760bf457582a09377099c2f192b29333321c63f92651915265e10d8f390ab617248518dd711ee001a4c8c5fb209125de3279212929f17442bb86451191233e2f588ce923b172485149018b92232694d8a8691532d0c6c842238436088a429cc3d123a08a23e7c5cd04260bdc153864d1ad6247c861838122fa00fa1b6c8c9037624020f7c5d103de22a42be83e906d91d563e788530eaa2d620c9c647032524f63388dba926318cc57048fd819e253a111c99904451fd631d87f491f703ac55b48c38ab624f21abc357196d1efe25787be914f19cc1538b7305491c1e26587068a33035428c47b7818a1eda278c01d09e1147e238851e8d830aec36046639462198a407d24722fd1f3e46187cf037623ea3d6c1251f5a0d1c40787ad114d22de1a3855904364a747d687ff80a634923a6c34723c2049c3ff82f312622c6c3a6425184720b9c12846fda09e408437e8fc4912f0f0c31c859e8c07180c47e48479142225a301c6030426211c00381270ce2193c18a91f30e8e2034324865f116d25ae8349073082a3b824b2d0531d8a1054828427f854e09fc15249639cca33cc13fc2e704fd256e323832d12b524c6875821304a2252c39191e301762baa484c7970886031c09948f38d5a1672428c6f300a60fca425c0c717ad211e301808712621c523e6c65f0cda258a3a6c2130f9a478a301c8b70cbe180c10d8559253a03dc61382370e9a47cc1f083e90059203e5a187bf0bc9180e4288603068e2264479819d0cae203c48488471785203e47983011c6d195e908837710f9180e42886570c061c8445b460390a2180c38a88b109de1f8e4258803001a1f8c534880e8c0717b432f92110c0629e232bc0f70cad258e3a38b9c92bb082c10c83311b4d25360a38fa090a325341c1c50b116203dc277838310a100be32f886709f60c540178b3f02d21d1a4adc7bf03252536010893181ee19ac07b84ef239a200a494c9f512860cea21bc3150c9e345421b8219000d064e18b89f5032627ba491c9650ed923f607b874c91e30df40d2840091c723c434748dd81ee473246cc65f0cda234c1a3864f21960cd4324821914c1234e1a38647096223462578ab8916f03dc32946578cd613b6333865717ce13b440148b181ee19aa329c6530ccd0bb617683970ec5224607d87f890ef08dc43b4223824a355c26b8223112122be1a38614914f0d1c8d58e3f0bca0bcc01485d5221646b2452c34711191fee3fd8140913700a4221488d8cbe1bb45ae48858a46384a43bc27303f52036406877090cf197c72a484d86ea10023c7c5cf0f1d212651783a2906f11ec23e8c62906b176c642482d8c72190c63348278c721d0c3b8480d84e62f8a404cf89029e3aca300c47d0c01201641d868a8fa3173430d47af8ce23322118c0930461022e04582308ea70bdc2e6830f0e02084c3a94775803a082467847618052006c57e827102ca032a394c9910e511cce1a488088cd304cc19a45e58cc6086410585e48cc70ccc19d812113dd17965a889ef066916ae1338faa8b4f1ccc274c3150eda37a41af44df8be21672228c317144905f62de845081ef05f42d584df01ee2e9a0bec17d1746137e2db80f70b5e05f456987af10cd03de0be84e901ee137c2e488d704363ce4321855b0b4e195470089f511c5169e53e882d211a139c26d8ae5172515d6731889c89bf03dc0be84e900421c5441a8ba30b4e155c5e285e323224a842e140f782fa13a429f80f709be172410d8a871e72191494d453f8b9a0c3c10982f70e024afc15340f781ee16bc0be87d10cd2195c55540f78bca13a407b84910a7d03de2e583e301ee4a1408f85748bcb16bc274817d09be172485183c50cc6179238cc08112ed17963348e23244114fe2d785b502fa2b1c4e48c7089d314fc27485e502fa209c4fb8ba30b561dd45e745e58bca13a44f645e589d214fc32687610bca16c448f87148bcb13a429f88050c9a1724909817d0e3229fc53e85e51499201629f84e902fa20d440685a7100920d60be88b7177d1d863b0853f106a1c6638c8643216a07f479c483589d229d23b0c7610b4e13a429f8bbf100b29ec3bac30b23ba129438c476189d205f453e88d906160c9c087882c89d305f42da85af09d227dc51a85b10b6a16bc51a88350b5e226c4948775140602043b0841d08a91d862d787608eeb16bc4e5865709221dd2274c5af0b6e05f42748c4e8fcf0f8c44644e989d216c426f47af8cae273a274c4e9106a137a274c17d09d212443d787d18b5e107427787d1106e44743f347af82fa42342d788af100a13bc3d744e989be17242d7853f02fa289c46b8771109a212420e84e911fa265c88e8bec909305f48468848909b) (ReplayFast.packedGroup 6 0x218c7aa883885670acc10d8853248e19a217cc51d18c90ace34b80830e2a0acc0fe880307020b0462b88b5040a471452b42b38e2a200c62b88b50c22096a102c10d109d0396041880301ca43ac18a8205056613dc102c0e521d619041098647062a18ec4a682f9062e47844fa82050c8e10e235fc8e10f2d081607291e121d60c5c4fa84cf21d619041098647062a18ec4a682f90c8a081412d40e581ca248c07286bf0106200c159c6b5070240a44bc82b28d7f039427b44f38ad2471442040e58106200c0ed80e51baa169c0859125017628c427e80750fae216c673882281cb020c0ed838109fa039419d83350432191c3208309063227bc70589a10142050459984f281cb049c08f80e509fa020c0ed87bb1f521afc10589430ee2382c4de87e28d7f1eec32786be937b398c09f80749367204c40383111343200c00687e9102607e443645358e622d1a072c08301ca1db46ea85a70416086c08f89f5018a03240b68535087a175453145358a6a384a072c0e50416086445b84fd041608643b8843995521342072c0830702200c0ed864f06760ccc32386410c760b1c21c8393134220c4072894b01062ccc78a89b312ad268634b80749253191c30e84d08727003440187e90fae21c442d8823036e0e4a21cc8d906660c5c8f98439125125a605d823a88730cec199825b0c8e133c32282058932296421c8204929b193c418894b01ca02ec400492f873a40a2279c3350c76191c6ea864f1e7e20c41258241017626cc67184f31e4224ba081c10302812366073883091a7031405c8306903b215440e46638cc61992261c323098522c6336864f25ad22be1aa847d18cd22364468c7a9133099c2f185c2906b176441a488d98362fbc6398e5f18e921ee75d8fbd02963e3a21cc4390785215e6368c58909326d464e8b3515be47646514831808e1c8c022833a90033b1c14f47f3969e3e223e5c9a11596323c5908c868f87268c2d989b485830b0456d46cd831a442436647ad8a9a03b46a1847b09391d367b3894d1db91c4646d8b89173220c438c89688d53215c0a886a88b1721ec2c5926b149913be3e584e509de23ba2bdc92b068f260427287e881673f247b18ecc8107020c1a380b310020cea041c3470166020c09091c10e221c8a059c74d0166020c2bd83470c2a2ccc37b87ac8f6b049445847ad88c246b2331ce8d04b502ce3d6808301660d1c30a866300521ed22aec579032e15742ad8b508f5b020c45780830af6193c4128d1b0f5202cc1a38a1508f22a322bdc083115e1264059c74d0166020c2d887ad024a36e42bd84d28f5b020c2d880b30f520fac37b8974816702cc3a6c08309f61eb427e40b38166020c1a38ce10f521bdc8d6864f0c2a350c23c86130f860e9a059c083068e185467087a9016603d42d88a8c8d7f350c12d4603888a4a7c6b04083868e020a300cd9d1cfd15ee31f84af00aa37041f743cba48e0cfa1d0c57110910e6e2b0859d03f60b2c300432f8c8e12bc4fa8338810715ec0418a3105fe038c1d342118cc22e6a059c0b324a5020e2bd874d01060ccc19d8641062e049c8d688b704220f7430e8f370ba90846041821104ad0b066509189166108462bd8a2d01060ccc32384d10c8246b43a683170eda09f4327854b074e0e846a182c10e7225f45398603111a175438a807f08b22aaa041ca2d01060c0412c8899039a39641668984810715ec197805504221d342bd8a2d065e01541e5820b137a28ac45b809b0baa0ecc8d686bf007e020c804839b0dc50f2e26783350c8227bc5178c9f23590cbe2bd832f11a61342197c57b145a33643a6832f0a960e9c1d0823d21a2086c1e5851d0006363c35d91ad0baa11643f98ff8879728b41d380ed07420b0c2bd860311b226bc300848b0f7a0f2c38a8aab946a2aaa55bc8710b66218a555cd7f18a92aa61ee8498945b15ec51684fd16661bdc6e0889921822ba2516c57b09fa28b2108c21107c222da3a6c74d0af522de4f788b69003092c40083a6953b18e41e14a9b9fea053c7be4a8d90f61c52545c50b10612a0654085830b0a40f2540cff10b023fea53eca7d1d3e160475149af893a491c39a847d0b3915ee2bd8a81135e22641a391c106752a1e7e78edd02963e821f8c05307e12a062bd89af049a200471649af868e2a042bd8e59060226bc12c82cd033a03ac0ec848f0ae20e22540c8990af529fe015840694fb160c72647f39afe40ec626904a8e9730bc1e68bfa8af715ec1a387f309f61d2c8234a7b822229ea3a5c0f70e9529ee2638c2e8af715ec3d484fb01ee0d1c823412b8052007c0954a799a4a0cea53bc0bb018a07623dac7b5093129d63278315175d29ce33b8a718eae1752530c19b0bf641f252cc4790409071606a81c4949b162c9254a35916a315a518c0470e46049c19d4a2f899e22c61ee88b089d73104275884e945b1264515c8d309a2134c1ee811f0327064c55c4a2787c612624b6cbcd174d22de4fa83348fff46344d4457b8f522ea41a3857b18ae13ec4b688b70ffe22d62d98c488fff1ffc606457b868e15ea452d18324461a3a3ffd20b189115ee2bd88a509f622d410d8fad1a4a007c029804508161ffc818497b9612099c4bd457b868e289c2bd83a0944f1ad427b8a291f720e6c5134a29909e31040da88f8944f0e9c8608a14944b)))) (q (q (ReplayFast.packedGroup 6 0x16bc75f841b209916be21084131d81161e1e688b50b5e161a320cb7104ad16de0938b06848317ec40183810481169e09583f08a070fa44e444e39aa60cda223d2470265003628185b7001a138a1eacc8d1346421c5b342c79646099c4d142ad9a3a119a128c4ff0d6a416a120c92110c10036088800c81cb111c4258f9a80eb020c327807501ca247c2d383150eda0bbc05d820b10620942072c24100ea12440724103855a2c0a072c2c70436084c07281031bea020c1c0880312421d2c0928ce1066a0f5418487f3102621b48d987e88bcb179470742c781ca01d4041864f10060e0419986411a6a2d1431d892114663f7c32382c70e970fac38a84fb0f521d2a2b4c7cf100e21cc1b488228873411c7de814d1f1d01d603a8439062a1db46ea80e5224a020c0c0821b03fa43ac60f88030b4e02ec418800310f615a2394c9bf070e127221cc0750bf6020c40183810871179604e80b902e513ae12b866512d220c203ac0e5010613ac18a8c1f0eda37548758df30d2e060440185a701761ea427d8047018201d4431456f81921b74449456990e2218c421856f151513ae04180e510062484275833321d60cd40928df302060e0438a87a909f615a43dd876689d703942f280830f6213ac09c872889d7191c1aa8ec9059e01fc3e38d410a2613aa3d8c0e501060494394c7a909f60e0430890288ad30e04006819320b513ae18c817284830394120831521d603d21c3c0c918c1090607282410bc90ab65a38a9112e649cc5fd4241855a0904875830f126214fa120c08301ca0ab40128715070e200c490802b070209f42b483c507660ec412087fb09d60e748fb872889d7417c2d4872916550906014859d06aa0ccc27e824109d605043b387e310d915a6015827d0106200c1c08ce1123a1c5449087fb0d6a13d4827856920291ca64d58c951936476456a456987a225d21ceca45166d0ab601583870106039424c88d912c6230c15683c50f6a0e744bc87b112da15a42d985a9192626a45948ad323b232621cec72914ae25342d4839c8f6320d43e542ad870e1264072892f11b2020c1c088c30056258c15687cb106a40b2156cce10056258c1568083070225ec4b687b107a2414480985a90b661ffc649497b810625e61c0902c8ad325b43d886b50ad125d66178a25161d20d641a8b6513322b223d8c7b113ae27624b1c21312c5253652b91f50e5123661c384990a2e0394041880307021c54490894d11b20ec463c8ce10d6a13d442487fb0b66416a4a6c59d06aa0ccc11e84eb09fa407c82e905b0c12315a497c0830c21214e2af8a9d0b310e1e07285e501ca0e1c1d88ce107762364041838110062484497885291b30ee42f2438781060e0446c894d007e25d41c347fb9646324456687fb13450ed626391fb09810e1e0418381100601fc490838701ca25342f28029076a24bc0b9438781ca338427c8386929b039404188d90bca200c1d98ce1124225342e5838109fe1ad470a91ac929b03942f2843d005201fc0b9492f8a26122454b48e190062d5244bc55f112d236604184990702236401f864f0c2619da46cc0e50bca23641d98ce10906020c35a88e10936039c2c548e1870224ba46cc0e50bca0ecc67084f891a3196c34047b1986a1ec461848b58b5e16d460e48879866176c61b4861800632fa429c4f50d6a14b442b905889c7295c2db84e307a2131a1e6c801079a3082420d15d18a9138e49084e30b6d095e12d8e8d04ad2026401819b19362dbc9348ad48e97413c80a874b100225ec1e6c3cd07a22fd2400c3cf07a22f923fdd1d9191104363b3854b02191f3e438888710d11d9e40490288c4706d40d98b60870f1ad4814422d85ee173451e420590b606dc41140e591b203920c9c205156d03960c98dd50eda08644af81930eda082c18a90eb01060e1c0c98dd50eda082c18a80e504321dc426889f51c1643ac11683c50ecd08b60c9876d0432082c3b880e51baa27d47058083224a01d4580822c81cb13ec0c983150eda082c875808301ca0e1e2d382ef04a3096471a85e081cb09440c980e50a8a020c4df8dd5023e19c4327867703460e1c0b680c91eca384a170c50b16822a0c1b48bd884a3064c18a835f01ca15146ea811f0eda082c4fa831521d619c4041864f0cee09440b68e13087e11647b8849c84a303142d341938c460cd4128819301060e0417080b70f9d188e128819301060e043fd821b0c464a144be88030bf624840cd87a920b91fee0c9812b07e21c540c9812b04a21afa3f1d055202a16f482e47cf801a1ea481446bf928e162a331d04f1d86108482d4611900624822dbcaa3138a263a21cc921033640b2128c19309f508162db85b510c1064e041864f032643ac10991e10c8e190431d8317024e27d410284d11c16198c21c82511602267c6a288008873020c0c987cf040a4784875864709a21fec03a8929078a1c54401922e840b064c072854b04090ace29a88e4840b020c8f086970702200c490820483270acc6cb82b30106047c093843909a2064c30883ef0d7e0ecc4018381124224fc81346699006213a308c61d1be510e632388d083270f740c942b381060e0415983350632050440189210fe6213a159c0e50a96020c1c082b31006248421c86bd168910e604180e510060e0434b8921021a1f5c3f487150922) (ReplayFast.packedGroup 6 0xf848f9807f099a3e5c2ce80bd0e4607ea2b4c08311c1142e1098007062a020c42380bb05ce16fc14f818505c913be93288071b422502265cb750f56255a260cb3716fa39445714459800e08641058a64846b08d44234405900631221f8cb1b11e50e6e12787e087072b3464891eb16cd0dc64018b7514de255c8ec8af0868f37a4423432f90062cdc5be8ae317d64212183c6cf07210b064898a7b185d0a960d9888a84c704444c042518c46205c481401584aa2fdc00a835e80ff15bc03f8d410f8e384c0b642418f760952115c23903e2211a108c15d0195078e19184c083a30ed44314035986e23bc5508b4d0fb2210a00ac9bf1ad1003603a8083001a000c40185fb0482066c00a80071ed609342b482a51dc50056041800d00ea0054401819b0bf605d400182510a720cc40908181224a3f947e88fa3006a3b8c4a5824f0e463cbc81289bf04c62182049c6610de5005603a800d0006020c40185fb0482066c0498ee31296093c12682471e5e40940038fe5200e449402281e3002a3e8c391822b137e2182049c083001a200c277819b0bf6000c049906b03a2142c1088f6b0ad20a9689281471f45084626785a683a3106420490748127200c0cd85fb082a147483a4067a3860842006c25100ea00344a5824d048e019c3dd81890672074431d86450e46007c4f2406780ea0034126824700ce0ce4597807f1b05019e3dd800d80ea003415282c104260c1c00383390c761914498809300ce22ba049c01f01263b4c4f243078582084c152800d0c9e04941f883eb0056174c04b88a70ced0b0615280830c9e200c18382a50c9e19c4160430792420e0435e82c1872619da152c00d010622a415282130582001c1c0871510060c1a160c00d1152020c401832f001a01d41528803065a084c454864f0ce2058c224887716a213ec5d4858b08f243341de8c790b2e491c26542a5801a22a412880830c9e200c16082a507021c5449086bd080a0d1c1b88662854b020c40187a905490dc62a58677031211942ea42c1801a020c40188a905820cbe1c08715060f24843e742c1801a01d41968083100644940c082c1060e0dc454587a9065d0c1e0768d69252a0c1a1b8c803080a0d1c197c0c106e232345b382d913450b0640184db054b03044d185a31069003603a82c11d02116410982a5001a001c4988338801b01d41608e8108b20a94109832d001a33fc19742a584260a948f18461048603b417389ae865f2c6c12a839b052609fa006c00d05821334267812700ea0cb422c821323e6020c1c1864f0ce21e2c3a3865110ee0cbc923816d17e214543d844598582193c1c98fa90ced0e4e23085d48583020c03a838309de0944006839309a2135c2a2832d0582163c22c8381124216ba22cc11f024e13bc327879d08b21d1c3948b3f0b5e19443e587ff0b4749f45b34591882a3e722c7c11f0c9e1c34709845914a1132e17a825488b305b43ce9246872718e432184af128e20b423e8598858301d41c1800d010613bc3278331065a049c08f8393070224842d786bd0e8e251c38685a3196600ac2c8827d05810e4e006811f00ea0cb419882510106193c33883930cee132c2ea84590f6a05b403f88d304aa08dc2c7885313e90b0651a8c8105811aa69208b748d3f03241c3876283f70ec4041864f0ce213cc2c78747080e07ec13a89d504a913be5ea8b4117b22a0c94c8bd085c308dc12a42498d3e051c725400d8706020c12486a907d63a04230800d042613c413f400d85c21014270800d070213ec277905a8d53020c124838107061fcc1704347868e13946108c330f662d32277c7670f85138627784e5186e2d3458781b3188510160c986a884930e0c1288075010620c400382130432092411f840507d62db42458cc709c1101689282e1101613ec3d486bf0b1634e420285eb1c9d1d9e3b38835991a455c5b3483181060e0c170812b0b4e1afe27d86be901716dc43888230fd20b640c990228fff16cc5bc8adf06d2328a3b3c5b30ecd1fee485818b16cd1fce00687cf89f61ea433145a38b16134423c86390d2510ae3218639085611e42d147cb9006315c4018c590f6219f430547b58cee151422c85128f63315c62c867f0bb62dd491e8ada8def21b443885db10e50cbe1978e0b13e91aa64368863241216de43183d110850b8654582e111b6062c5a0425184a213f42db4205840a1f5a300c1b710b516de0018b330a17200c530425180ea094412682470f760ce44a28ec886a31eec003425184a2128c1a8445d8d521804733435189fa1264041845d070201d4128880312421af4735895d06a1117612884a309fa094422e849889e727d4723445d862a19c403a80831ad62574735800723e6049c3a38393099a0f7422e89f5046e07ec13a825511a60c1c0b6880b0a250e4e03a895d000e47cc32785b7046e0e4a128c0830c9e1ad427f84990dee13cc1c08715212a200c3fd8921109216cc12844f380ea1264041864f104a1ec419881fd03b613fc35a8803224a142c69c819309e6218a3d8c08309fe12643278825000e04ac2d386bf0a172a2c28588db16822f64541862323d50e4e33884d1217e18e40b680c700fe10aa1a8c38103b6200c1c9892112b60ce4599869706a11d9e48b818b16f116be2d789648e97086c79c8645066d011e24b80468b5f)) (q (ReplayFast.packedGroup 6 0x24c15d419780ce065a0f1c95711962d1c38c8b4c832f086c0cb83c51006003419c87f5181a1ea40f14067801a193c5f98383024e047c1988083001a12641e58067099e08ca215c7e910721f5c4c1885a8787242c3988b66876b0aec0d988f881cb42ac29180e4870700341c188b0873b001c0b4894281bf31242d28c50813f23d406f914d013e028412a80bb003a08ea1c1c21b032e140c71d42df8126150c0bc89028207040c16f90410aa632521b8cb7916ce132c5b740e581ca384a1a9d09722321a321a8c347068a213a115c82310b61f5c11590de869f31549048c9717f10d1e91290b311c50d160a0832f8d6a3812152c8130fd2201c411927310d909de27d877683bb0a944ab41d18d6a13e44278d390306077405d82771e2a07445aa41b9a2ae06e41c842c196ce2dbc5a38e5f16990aee1c8879f12920d8c4a042a591962d1c025921484fb255c3f48731111509ce0ed86b51c0a213a11ac16f034608be0d2868e8457204c1b1880683a32524592894083730a943f441af83461a420c5cb871e9103fe3798788814b162c01040158376005203cc4cf0a3a0f0a033c2970f0900d602785e4802b06cc440400d802a00d40068ed90a7d00560418015001a00d410d880312423ce4322854f0b92235c76c9285070209f403c8067092247a405280ff137224645f58c0101023c6a07fc0ff035e06e40c58913113224420dcc18b111506be52e839d24d103fe40987e9100e29a443640a59006255c5b78b7516fa2264578407984362322033c083001a00d42e488d7002a09f440189210702019c03c8391012706ec0d9890280f3076c4ab8b7515e2012c2d540679006204c439882300ce216a01ac083006a005430840358126020c00a8381001a00d42e681d0806b200c62c8015100615a401a8a5d12820d4c56d4035801a200c07f85690c0e08ac6248391035e06e4188865b071e1a0434182b108ea361c1a2834f00f2029401a9104845700540fdc8031629074632791ad0e6e1f7401f40ff9006005404189b281270054401800d0ad2024c07f825d061e2faa049c569010600544018921001a024c63b8b1d158629a44cd82130b9a3942049c569010600544018921001a024c0e8830f04ba4384842880683a315a40418015100624848708803012621b43f491d9100d024e2b48083002a200c490809281ff2cdc8428ae281274384409406790421f5a01ac5510cb61a046c38d3b0b0615aa00ac0150f5e003200ac315001a00d400a821b1201005601a8015062a19c43278067024a22a4049845880cf003401a864f0ce2020c00a8759100632246418acd19222d9c2f19268806b005418a800d00ea020c07f80350436172446b81fa806b01d400680ff002a020c18a86710c9e375c11581fd0662082c10c88f50a3a00d4033877e806b200c38883eb0b160f3426d8803006a07441da85a30ff508ae0068015062a19c404181fb08a208ac6b5861904a908ae380823483f7178434f812b197503fe126835081830fd46868e12815f04ac19f404b9046188c46540158ce200343278fdf001a193c9098613001a020c18a822b0b3a005407a80751db2200c02583310432116409c8c6b0f52062406081ad0705012e07a8315000e37dc0c084fb0a9a058c4ee4015801a0c54338864f002a02bc10982f70b9a0a9c003894b009609542c988150b1a203407f40af81060c54115800d002a17c442382790056436c6f489e50ca24a1c12e85d710063164202880325661aa43404015801a193c48f800d062a19c4041864f045616743de80af1bae00546b585c9085607ec11789390a8a384a117c0c714fe04aa0fdc4d10aaa32aa00ac083062a08ac2ce880300ea449400a84fb0f520cc412683470bd634e4427412b818a09e445040af81060c541158075015e13f44ae84fd0f7a00342ce80831006001c8f981270256384c85f81a5090a117c696412b89fa2ccc0ed912502da14b442b80b9200a41dc83d8fcd1fc63e7c39182bb00f611bc4ac8eda815f020c03a81db062a08ac2ce8803224a1ad427f8ba9002a07f4198824d1a72210c10d85b703a1005618a800708a204ac34f8406801b200c62b8083002a003410d80af03f6253c19741fb810600540fd880303362484878880883f700340418803002a2484043832f06e207ec8ab88d1128107ee2ed9157136102be0418803002a003410d80af03f617442608083002a200c49080af09dd088e2d6860a83f7200c49084ef065d02be00a800d0436020c28b855912fa021c437880312420cbc1b891e9078a2ff438880af22ae252472e8940815f0cbc40186f70bb61384160407f84ba389a00ac083001a086c00a807f0aba200c0cd85fb1012086c11780070236088c18a88030eba13c447b860b0bc2058c52983b10b5a02bc5e88b8908522eda03fc00d0436088c18a80830a2e25f4043926f01ea1a7c0b1815b09f614dc34c40158ad2200c00a8873123206cc650807f0336326c2ab879f13724a4428540158ad2003410d80070106200c03f819b002a014c4af83e123e613342798a3b0ca209cc40481fb0d0109ce139850a89df487c4044015801a254400a41fb86d213bc459401580fe0c54006821b08a21784006821b08a2001c18a8083214617444af8045002901fe006821b000e0c54041851712fa021c0298bfd0456) (q (ReplayFast.packedGroup 6 0x19c40180830436087c0c38b5504fa4a1408283c5098e210a081c09f008a049c34b808303b6019c401810302e2084c875831705fa213c62b8b5501be024c21c84db0a8631d464b8c7682e3042c5aa827d020a213a081c0831006042c03384fd1252213c8758b55020a09f204fc045013e200c35a884f11f23034191875a813f011403391e10106076c4018b55131a213c47c809317d2020404f88f51e19027e19b864718590116401809f00ce020c081810b0d12065c109804514f1040e0418803013e019c8f08e9102e1027e12b810b03de020c0108803109e0f0c15983cf013e07f40e3409f8106200c12b810b03de019c0818967109e09f45aa8aed04c21eec08582b307861a5c010809f0bd6238c2938b9084c3008431c87bb02160acc1e18697013e19042a584d084af095c10c820b03de040c3bf8067008e200c42791c302823cfc2a580b684af019c19b84e30c760c5c12b410380ce040c10990eb23c2049c0e8410383de200c04180210006040c1ea425786c6299a0f7c067043607bc12b874b17fa4a1212bc1ef00ce061c85041ef80ce07bc08f8127167a37cc323861d05f227ba0f7c21b00ce0cdc28184e283a30c5c2754045808a095a0bdc689015d03a64c08be5010223ba033c17b00ce03a40928331001a200c32781d1129e247c16f41d183a20034327806702f603a4092866d100607bc3ac8c4883df07bc0e8c17b00ce058c03380e902f604944cb81878216200c3d48c57098630546178be505ae30a20bdc06701d20494198800d1006020c0c3894f03a2259c0bd418780ce03a409283310216200c0e886b5030e08ae6248be9122a30320bdc6b5109e05ec70f888c830f1ad44018083001a157462f83c518ae0a942638187169a06ec60d41d180ce03a4092800d03a2060415c41d180ce03a4092810b10061ea42618c0c830f0aec5aa40e980ce0034401808301d2084c4a7800706720c640a0818709461ad427c822b109e315c0e880df02ba3e847b3874d118205147e7422b8b9a0c3c1038aea83a3200c0c3806701d2084c19c831909461ad40418007129e213c27c81410c76003462b80df1f423d9c0a283471f9d061e03380e904260ce418c83170c76001c00680830c9e430c12083630536383a074c067030e058c0338187010608ac40180e903fa086c1268c4902c205742518261068a20e4160884281d3019c0c38083045644944018339062e05742518e17109e13e435a8d3901d20742115c18700ce0034041822b000e090419c422b80ce061c006852302c2082c10d8219049a2eb42898b81215608aa120c1610c76239a0c3c1871006086c0fe800d189209044208801004109064018c4900ce22a41e281c78ada45742a88c94830f020c401800d00ce061c00383390c760c642518351068e2d4a0c3c00d030e001c10d824d038e08ae27d802107d614742c541ef916200320e3c067030e001c10d800d0c9e430c33688030baa2494624418780ce00340c3820b0436086412685e50052071c1f9822a830f003419c863b06323372033c0670ea612640c382e7065a019c3a98213001a07bc13b81670a46384c3dd8f9308ee00ac17a85e104a907be3a98446830f019c3a9849900ce1d4c006880303de0b7c00682e7065a019c109864f2186061c4e789cd0bc20a4c12041878106003403382130ea60b9c401810b030e07bc34b866d0c9e000c010835705660f0c19e83cf049e1eb426780b286af20e4434904110c50cf6033821305ce0d5c19e91e286af1c0412041878bd62c040c385ff1a56149c4b080cb053e038c8ad41ef801a019c173832d042619b432785d115b207bc851863700a6359216fc4fb05bd0b9e033875300ce084c003880306720c640a0864515b20c5c31d800d01060b9c0ed8c5701be0d5c22e884e86af0d5c1cd42e785920e6c1b1825505ce2ee41bf80c70a4e35721b1c23b0e7227da16fc00300420fac3d483cd20cd08ae35f8020835f10ac41141338a4604cc30981ae80cf019c08588030106065e3348b5504fa0acc47c81b32429041615988f90126485204fc3cf11f206cc0408f031c923c3c0a784cf1e25019e0cb80670106200c04f8007224a0934082822a858335dc436426389f60a5a115c84f04561ad427c8a3e845708ac27d87a91a7108ae2f58b01092e1d7a082c315000e082c0958219020a003485590af073a0ecc44284fc820b071c0b6409f9006027c041800d020a05c416086b509f2076c11581e383c62fa447c80931e263d14040826282e305c433442c1846a0ae627d8e28846b148c5808af70a26226c81c417182e208d4477417182e231545068c14846b23e40b8c111000209f40408534820b19a40cb810502e2020c0ed8235057242aa11ac00d0582135c31c82348583020c0ed82b989fa2ccc5798d38820b050408282b882e3065c00680e50582082c10c877f238605c2160cab30671065e0068c5f00cd05ee1608b7880cf019c0bd8803109e200c196810b01060d8c0cb86b505be07721b1c68916aa02bc1da8c56832f09dc006417b8106200c04f8067032e0d8c0f18c570c9e17541c181b30e6e05ea1c1c88b122624443d5890a86c721c441c88691086397c431417b8f3e25cc4d5888b1326268c4c08dcb02f61134585423386c625220cbc80300ce027c041821b000e0a940f1819718ae) (ReplayFast.packedGroup 6 0x9c00d8224853b3fc42388ff68537085414f42979a1a0fd420583bb0a250a4e2e488d707ce230c016427d8aae170a13bc7f7025a2f0202bc2252272015a030d20900c2170213ac2ad093109ce08e818884cf00045c382891e9d098e34d818884c3222c08787e884af04ec3df4241840233a211ac3d113f908ae0268b5684271c3467f846683d7237401641af80a20892022c00701ee01120c3d19d071101160d781eb0c9a0114417865282bf118423187490ced011632981eb0c9a06bc0938da906260114232822b1a12149c0af40458cd6061c022875118b907ae09381af0ca6084c2e9882f045a18cc0f5837502b61da45c189d30d1907ae2e9822d03d61d042e98097221e03ec11a42138aca084c335423b9112352a11ad12d025e007413f422d8c6a35ba115c1d30926141c24583a0835f194c335812709b613b40d7821985e6074c74991a71c5248dc62241af83a63a4c71485250a4e2f7c8d39237035e057a0b9c29d225905c60b88172824f03dc00382190456086411691cd024e2a52116d1cd11561f14273866a845719ac74c8a111855087e32684ad105227b210dc007143908664e18666842724ac6038b8b141504ce09983a28423125c24785710d2215241d141e38ac2078a105c4af1c1507e608e870683ef195c0fa41ef8c9a1f320f1c31b10ed07761c5885483a327ec7c941c7831203ec6bc41b98bfe1adc24184891c2106be85c801b1af1065e2908210830f23ac61f417b81ce2b020bccd8b0d1505c6604815f912205ca099c1cd178d04ae1798008824f045461541258a963ef2090d2850b924a1c5448301040e235c11d8d2c823f0694065411b98b22c540ac8ab0820b15140524045808a2632081c47d0ec903fe061843a81cb19b469a40df84ce027e0fc8b8f0b8501d633681f70591012e1bb8a54808b37ac4c3402f86f205aa006c0c5018e0de4680400780ea00bc0b1864f00ea19c4022800d0cbe0c54003802f0892192408d81251006020c07f84b7214a012c1098c79013e187c24c409f810e0a040ad81750cbe14e437682f50ed2032c0e580cd011a0a7c891868f0a8a1ea405086fc809701d407a864f00ea0c54022865f02b61c8486187690096086c538404b80ea0c54022865f0ed2193c861872102b625f4538402f8106200c0068007013e00bc08588f902f2012c3118600805f01140178074813f01d40038045001a23c419f4007808a003432f8075062a19c43278dd5000e082c11f80df013e057c4a18b9b077a429444b40df80ea001c10c820b008a29d42af839c813f020c03a8007100637541269125013e09cc04f8045001a1bb403a8dd5000e093410d80450cbe0c54338864f086e13ec34980a4813f193c03a8671008a003432f8315000e084c105812b211e19242a78803043608640fe877f078a15b46244035806a383a03cc4fb10cd01d6401808316aa2c545928ab0808b011404f864f11da027c02280750ba625da03ac09f00ea041440180450046312203ac0790c9e01d400640938ce21f2203cc0931006037c041810506e2027c27c86b5023e042c081807881bf00340498083013e0c5406f826302f5037e08280930106200c006809f000e07f406f8b6716de3ebc5bc40df800e315c06f8fa504ba37a416586910a2a148c07291631875040e1b081b9060d024e0418121100604140494079813e3e9412e80831006040c0bc807911150486006809f062a0114090820b024e27d4057843d1109049e08281210432082c00687710c9e430c1c984d68243193c006809f008a430c6848007001a011418a89cd015e09d4090837d0ead048619f80c7034a379208fc08303b6200c6ea8007049a449469c87e90fae208c438897110b50416022891b001903966148c2f0aae0392081c6cf10aa389c3e940e5985230cc6cd8c2e813f0034022864f105e200c02289f318ae027c4c640938006076c5148092813f314458a838518a9024e27e8b331f9d01d6417804480cf124427e404580ce01d4401806701260c54875876d0436011460f86710c9e430c62487590ba9024e0338075008a019c04991e1024243ac10981d08127027c10d81fd0126200c6248045100613f438f80a11081027e0228067067604840e883328127011403388030106024c10d80e5024a37d40fe83eb0f52028427d9019038e027a072c3350c760c641208cdc8127019c02283330c760cec090831706c6199203cc1790f3e245a022c06700ea01e40338923008901e603380451baa0c54875810b1006020c03c81af16aa024c0ed8b331b9d01e60338045062a43ac3b6821b1baa086410588b701ca2eb4041864f052e430c414852300f2059c2ea843f02060dec542410389d217d434840e5808a019c3b6820b062a43ac0578dd481bf0d840dc404580ce011403a40a1879a2a9a04fc2c71911011604f80671006020c05080450d6a13e406f80e5042608b206fc4f90d6a200c033808318ae039410f8c4901be0d3a072c1db02162bb40d781dd131a23e45f480931765011604f8045014212b4484802b023e049c3cb8a531219028604f80450c9e111c09990c2813f020c03391e1008a200c04f81db01ca1ad427c884f03c64534050801b0689039627e90ae813f019c02280830fea08d419b8e290436039427d4045808a027c081810b10061ad411586b50216))))) (q (q (q (ReplayFast.packedGroup 6 0x3d3409e83831fee0a740c88d7d0f360aa47be81a1173d01a67f88477070636b46d780691d363c7424e849b1fee065478c80431fbe0272034cff1007a3d3409e806901aa0f2c35086a722861b6c0c2817502ee3c642208e810a1e479c7fb80130769061623b813d07060f547f783df093e3fe440f8ffb0c2e0e041d58fe9173e0b5c0c243df827a14e42a281c103223fda1eac477027a0e0c1d9929309363fdc29c8ce4879700f45b48f4c877700f47a6844b08b60ec63d18f18875704f416282d11fd20b5c7f6438d8766012436142e58e1a3fc216bc0d9164d065623b853907060b5c7d3854b03321d7c15482e5032a0f2a172cff500ee11dc17280d31fd201cc46a8ffb1fda19f428f890f1fdd0b96238805f23324b448c985011eae14c47f742d780ee11c402f803d1e9a04f41c1819101a205dc66b81c105521b645cf8b7b03421e6c7be4299870611f4463415584163fd201ec03d1fde05547fa8319041710747fc41c5806e0ada0c2c1a31fd900f60aa8ff5007a04f467f8ff11d023c644878ff315e60f7c74d4155830a082c0aa8fef00a6133c1d88b6d11ee173c109415585320e0c0aa89b71d36082c78c8539027a152c2a28fa71fee064416b8ff308da0eb422683ab038a0e34172871c871b0e2c7f9803d1b5a36bc2188501067e068c7f6838d1fd2350c46943ab827a1b64172c7b91a910b5e386818485330e0c01e81851b5a11e405492130e1a251c07d83bb0dcd082e1c1803d1b5a36bc87e909505c906160c28fef007a133c029895e830b05542a58fa70a8a3fdc1c189b71d3603547f8813d082a00dc03686a10026082a01ec03d030a3c6207ccaf31d3500f60c08fa701f23a6c067803d1fde05540ba8539027a0e0c6d68daf05323fd426785450cee3fdc230819119fe0fac0e08ff10aca2d1436c849d1ff203dc395847d15020b5a14cc0cf02ea14e409e838319fe3fc420c8a4b0d461a9c8dc86db03821abc0c78ff71fda11ec463883b1fce23f47f440f9807a2bcc7f7403d807a033c0688e9b23823e9a01ec155007a3fd407c8f7d0f7605d429c813d1d36152c7d382990e0903e601e8ff502aa05d429c813d070603e48628ff7136e3a6c2a58fa70322070414cc2990db100f61da815509b6185401e817507aa1c4c35983ab010a3fc4225844d08fe3fca1eac17502aa14e409e86db0e0a06047d343ab8756104401e8539027a36b47ab83ff07f63c947fb857f016211cc7f985491ff63e9c3828d170dae0a048dc8005010a3fa422582850b723f9a191c48901950a663dc86c91ff1055614c81550d6a3fd214cc15509ed082e34b8f7c82ab05541c18cf7093611f47fc859d150203dc628415582aa082c7f88cff1b5a36bc26886390c8e3e52105c15504163fd414c83d51fdd0a6622b8ff307c60a647d381551fea112c25c81ad075e04f4010840f16c60c8c7fb429982aa36bc14c84611ad50f7e20c831d9d2e292a14cd0bf0639055622584b9027a36bc3dd84cf1d363fbc01b815507be3fc48f38dc90e161aac525806d1e32035c14c8fe887bf11e46e0922a82ab3fbc3dd8e9b02aa3e9a1eac9471fe2104418c41ad882e3fe20aac39301aa00dc09e806d0d461b7c6e483d71fe20ea44a3413d835a3e9c09e8e9b02aa06b47d383830a960f540ec8dad1b5e4af469a8e6287ab06b47d38181035a3e9c09e83d51d3504f60d68fa715e604f43dd81498a9630e427f413d9fea06b47d383830f761c8c7a6801b029204f21eacf4d028e0f2e0a18f7c82ab3fd454d81550d3a3d3209ec13d1ef906b60d68e9b07963df40a287bb1e990f2e0d68e9b070621740a043c3809219941258452835b01a40d681511e9a1a5c39f43bf82ee356c4d343bd831a0ed68928f7c873b3a6c7f8839b88363fe21c9c4211ff10e0e07380ed04b10e060c8818f1fee2b447f643719a7e34f433b40618aa60182183c25d12a90aee18387d483bb077440e42ad8f1a291a10bc6cd0dc5017602e910f01f6085c3ae405d812e174432582ad000e0aec014801f07be017463c86770a960efc33892291c1d0aee15680970ba2192c24586770d4a329a156c5b1055a0aea1b6c1b306af25bc0bf43518852277a1a7c391071e06b4169910f140233ca1a3c3610d1e1a3428a85d70a820e3430743459c7207f41c78d0305a609748cb406380c64ae4887433da13a19da19dc27105450ce63b0816c842b1e447208214866f200c3fb42d58cba1964571428b8a4618ac721868f03460b443ab425f8086331433b41ff8d6611b403d80d11846293c0df81ff04be0b541454335899e43a2133c80306650926124818b84ce062a199c007143d0cb61fb832d048a092c5408fdd1ff214cc825432d9d7a160475d43238a0214b218fd0cf234d0c664018ba88443196c1a0420f8442083c01643178e5a2502189c05f00f611ac8cc430f831203ec48241dd918a07740da8b5a860f0db40da89cb16bd00d685784d309b212c401a414f800e0d220a6c14d029e3a2a160c2c10826108474342fd8f320be631e8ad885bf080416f42e7870200fa16fc00713a101360268fb70e6d0b5e20d85ba85930d6418f42c7806636aa009d159228611c400986ee82a734e443f82c7135a054c73442c790fe233472b42c19f86106c742400b8b52002a15dd22524550ace47d8ba4855b0bcc10b8cf2854b) (ReplayFast.packedGroup 6 0x10cc3778e7d1fee3fb443591e5051e371c1ad868700e9005e7be8ff100b63fcc01e8f4d027a3a6c019839d00863c92009c03d1e9a3df4078805b1fe63fc423580111f4e04f41c18dad0896004c7f7844d1e32005c8f380a71fee11ec2a4887d093e42cc026885e80871c4c38b90bd0d56028c3cd40178022296c7d340139fe2004c00b8f188083152455a401780223e9c00b87031d35005e02d8ff3027a0e6c18e401380223e9c0c18e808023004c7f7805b1fe600f47a680111e3211343d186b123722dec02189a71fe23df423c81a11a3d004600980591fe200444a591e68023005c008819100b63fcc0208d59062501661c18dad1b5e251c00f84790cee119405490b88087005c02d8ff3002211b40c8807b00be35f4020c0d101aa3c644a58e9a80772a047fc401780263fbc00b8e9b07260c6200bc0171efa00ec7f482a900263fbc02d8ff3007a3d340208ffb057a3fb40d387351fe2252c78c844d1ff21e8c6d8881e80830684039403b87060abc1588fed0d723fea00bc0ad0552016c7f980131fde0eb401e8f4d008200440c8807b027a03c44d38cfb00763a6c00b8f1900b2010c7f4405983c2092c7e981e51fce0a4413c4043855e0aac1588fed1fce0a647fd403ba17a1a9c1e5401380262bcc74d81191ff1004e00981a101f2016c7f98011007a3d3409e838300b200cc06a806d0d42450c08482a9019611e47928ff08027004401e8f4d027a3df45798e9b0066035403686a10026045a008c05b1fe63fdc008846b1fe200ec6838fee80773fdc034805b1fe600442358ff108de3fec01d8ff5007a3d340218e9b00660adc35386db0d461b7c3508cef016211a41c184bf075a0f5c225844d084e3c640d28bb1019601cc7f383ab1fd205d4898927f1fa5010e7fb806900b63fcc008846b1fe2341c7f780430352251c014813e808700f47a68ff5097e016c7f9813d1efa03c44a5809d1e3100ee7fa8d0704163fba008c0691fea00447fb803b02023fba01dc0691fea082c008c0111ff601ac7f6818f00d23fd47fb805b1fe601ec01e8f4d070600ec74d803301aa030c067403b80223fec0358fed1fee0e0c02180990076030e15a81a5176102660348ff700be3fc47fa803d1e9a341c4a38fef09aa12fc3bd40439b5a36bc06880d91e32097c7f4403b9fee00447fd848900d63fb40c7805b1fe601ec1c18d7d0ede1cbc8dc86ff0daa030c78c8043007605d404c8281034a032c162842f1fd100ee0c7805b1fe601ec39786d5027a335c16b853900763fa2061c18f007a3d3409e817718460b5c0df82811fd20e2c002401180d63fb40c780691fea3fdc02d8ff300f600f47a6813d0bae0af40088fef01863c6401c80d102ee04e40678d071fe2017c1d78c031b7e0cb436a82d71fd1033e02c80ce827300447f780691fea3fdc080cd07035a3fc2067d103056d030e0088fef1fee0e0c6d68daf08f62b9c0548676802301a47fa803d1e9a0f1425f8011018613643bd40c380d2055204ec44d05b500460348ff50416016c7f9807b00d23fd40358fed031e0af404e8e9b007a3d3425f83c50022034406c8f191fd2010c6628ff904963f4c2be84d91621004602d8ff300f6063c15e809d1d360eb401e8f4d097e010409e91991afa36fc3638709235e1b541eb844b089a3c640218d4f01b605d414082d719a63fa4008918104da3f9a04ec059083e035488181c480d73fdc1c1806b10d63fea035c06b1fee06ac1c1847b11fe01a47f3805b1fe616f401e8f4d1fea3fbc25f8ff9083a13645ca406b9fee06ac1c1847b11fe3f9c0348ff500b63fcc6838ff1075e3fe420b886b10763fec8f28a6b15023fa489386090e4d01a60358ff700d23fc404e80c31fdd02767fb838300d601a47f883c307363a6a035cff7007a3d3409e838300d6027474d803301aa01b435191b908f6151424d844b08c60ec204ec383078601ae02d8ff300d23fc41d7846b1fde02741fe854500d6035406c8fe900760cb2035c47b00b63fcc0348ff108d60ebc7f7854500d6017c03d8383077a35f4154811e813b016c7f980691fe20ebc235870f0a8a01ae36f871b007a3d34020805b1fe60e0c23d849b089610c41ec85010aca00842964069807a12142a28407027213d202dc70d00b63e9c035809d00d1016e01e806b00b60522061c4131ff1029e37786d30e2e348202dc06b0e1a11dc02d406b80d63c641c1847708b6029c0ba80c2814f0e0c0358f1908b611dc05380c38136007c22140a780d63c640618ff708b611dc7fa81831f4e110c29d803d1e9a04f41d483b307723fbc7f884bf0822029a061c50f026901ae7fa803d1e9a01f401c806b1f4e03440bb80cf1fee143c2988fef097e04047be836b0a72030a080c189020101ae0c2806b1fee152406141859fea00f47a6813d071a3fbc7fc84bf09b203dc42140cf80d600f47a68ff5027a03440c881770a7607041c686d91fde464c7ab82e480d73a6c0678ff5007a3d3474d8033027a01ac350915906060ed208cc41b022f33fc7f8405b88ae01a43b58fa6802f063401e8f4d01e2016c0bb80d1007201ec09e8383134e0efc3658b7b217a14e48dc912b0db21e8c08c81170896113425c8fef00920fb455a83a91fee07fc00b409d88b60eec78c86b1237201dc0688b7b0e1a02740d2850f1c3502767f8805f007a)) (q (ReplayFast.packedGroup 6 0x197c0068e13007204b2018c007002227ac2fc85230802197c00681a307821d5c0b180308073058c4734037928224b44c08131111500664a0823312ad004600880191c52148c27d8e13121e42aa017c84522ae0ab200cc0111c5219bc00c8491091600bc31c862b0f6900be01c85ff1c85006600c80371c8611f401740378a4618e42898007006304ec7c9402f8a461a3c01c8e4303462a142ff4019802238a43dd800d0a4619bc00c86390c56058c289815d08ee1ed4116844300622e140178047093900c629186390a2611dc0ae868511062eec0dc402f800e00342918691170a0dfc16182cd0152007c12a402199b638bc20a8e248033148c347800d0346058c1e0401180220604008800701f6152c09440178fd224b408989808023003400888030a46001c6288017033a00bc72180210c72144c00c83f506fe0b341a49045002500be00b819d000e003400885f305a21df446a80e30e6500860ce8007001a200c291866f1c8618e431585130032448c8b2837f01920d2401b8fdf069a263200bc0070022148c34786910c7217cc2fa85130396006481c802918210046008800d0a46005c34786910c72175c2898425224a06640758065029e000c4018c511cb62ab48a985c0802f03ac0ce800d002e0b44017837e802f067401082cd1c8618e42918007001a144c1fa83490026200c00b8c508043148c006803101950046023800d0a46004428981990c720f0401c8e4302c6344a008c52300420034348880318a20fd400383490062010c071875f059a0042021c00d0a46008434880070692200c6289125008e19bc2a58afb016e0dec3cc87e9102621b41c28870806f060c467403181922c040b18d2a8043011c24185ff090602ec01c800d0c6e03142eb842512362c5c010802f82c6075a010c80318a2001c2bc81fd23de0252006c02f0a4600340e98bb5039a35cc3c0868f207200a4221862b0cde48fa006c02f0a462ed4010800d0d220de40188570801b00845da8523001a02e4018c49300d90036006802f0ae20e8a006c5230c2e03b40398507001900862918021234e1a3c34882c501da010a010c5c702ea38a401780210a462ed41c585390cde0de42b8837705e2033424980ed01ce0384414808320fe1d3c02680ad13d6390c15c82970c5612e4221827b14e600ac1d487390aca15e40fe8077016200dc018806f0d461b7c1ed906b20ca1b047fe40b181ee31440588e39148e29044fc40b195fe16b459a407780ee03dc53e8c5080ef3b8476a8eb11dc6394c7558ea1179211c403b8546806f00c401b85190f4e164405940379e963f2a018c031006e3caa056c04d005e15c4041849310522ed434282b901a62cfa026ce290a46384c27d402f8042148c5da80c9017a031c23b848b020611f40268d728043148c5da8021005e144c23b8021018602c2010c66f0f32148c5da838b0cf214e428081750432074c2e3815d015a0ddc3ab80830042033c17885710f764494066874f01a2197c27d80c1000625ac5e480d5038603c67e58fc9082a3a2a06ac6d503be146a068c52301a2144c0ae80ad06ee2ed406782f12432020c3ab882902c219bc3fe86750c9a0852069cecf08850346291815d015a0ddc5da80cf05e20ba490c80830b8e074c0b0866f0c6218e42568e6102e604bc0bc829f003a0fc2067c53d106d030e145882e8163148c5da802f0a26110c014816b207202e428383a0805f18e425a802f0d1d02b68d3810305d1029e4b78b0c80f701ec4a040a3a16a1fc204ed1a511bd00d626c8035107a03d204cc14323060e8a036c1d11ae5011e2e480470c961cda023c49100da24fc02385c909222a3c37887948113106c18c406d80da02242a684fb0b92011c07b86bb1ad502564018a1b1c722cc2023c04715e64a12048d1d311f1022662f81a51bb5021650d85e3149101b62e48491151e1724325867700da1cec33d861a80db192c2e487370922123c19e406b86e60e8a030c061092212340368a9680c301ac030866f0b9646b43f5801f00322f4c2e588950456119a035c06b05de0212035c0610b96058c035861b02ce12541678255229a34b4233408582ce125203dc2df159901ae2e5806a80db172c2958207092901a62e5806900d719bc28786770c9e0062034c5cb0cde19dc318851302ce18ac3198491092a1da46b640618b9619bc33b816700c201a417b86330b960a8c1af809110d6186a034c2710929018603081690a2618c42598069012a07aa034c1670b9619bc6a1833b09290186003801880bf176c030405b8fee228a02cc111021e2702026cc6302e2010e31c8196807b252c187403b860e399200fc02b003e089201cc5231c860b4434740338caa0b52008c011002f41144c840138632004c7f7801107263a6a009ccff002500460088fa7007a005c3818148802f004c67f803d1e9a3fd47f784bf1ff2107426c80f71731004e0088fa70286005c009803d1e9a3df4078805b1fe63fc41d7846b00be00447d3807b00661b2c38d91b914da10cc280803b02ea060c78c8039010a034c04486951fd20a040f0826517ee3f9a01dc0111f4e06640b6801b216100ce02d8ff31fe23df40098033075e11ac201803d1e9a03c409e83830dde39f47fb8fed10d600ea019c03d1e9a03c402d8ff3075e11ac09e83831b5a1c3c389871b217a) (q (ReplayFast.packedGroup 6 0x35c6fc8457035646c46ff407d803e0962014ccc3025e382200fc64d005206a418c80a100fa007c2438ceb03aa332a03ec07d0142007c325862f0c56167c30b800280fb00a403e40a1805206fa00fc029003e01f612282431985007e03e851d00fa007c18c864b0142000c6da82f718a216d44ce40a1835a028401480f719b5028603e802918a214740b9407d8c5e18ac2cd85c50cea00a4325864d048a08f466f8cdb196a03dc03e821307d60284665407d81ee00a43868cd10c9622ec90e8ccb197a159c2de8c888053068433a870d0382084c45d8947005218c403e8c7908f20bd4319829111421b9a03ec1a10cea0704109807d039d0706325864d07d607120d5cdf908c633f20d0c3190c9a068471784190381068632683190846106c27d8e2a803f0c64325862f0c56193432782810342007c1258895047a2794205802083430a040d081a9035633fc0e78ccb0632193466d81d5883a074627d8cd4839f06ac67f81c48393108c74441c5863219343d484fb038738842108e3c835706a418c81ab15ce008601081b98372177c66641b98826106c66541ab9a1e341420d8ca48353091412781a90c5618bc2cf864b037238220d4c0ed0ef106860d082810356071418c864b0c5e18ac32681c303523874210841d199a38ac12284f50b3e000c2488586838b06ac71781c3857e251c0158278838313ec71e41ab863206ac20d8415035238920d5c1ab037f336c0d6c24f1c1106ae18c841708260fdc03e864b0c5e18ac326864f01da06a46658d951c42091427a89b70a96167c6d98d2f031235d42c28177234106a615f864d09e209e20d0c07d0632192c317862b0c9a19d40d083eb042606a40d5841b035a09142cf81b9800603dc62886171b6906b665e82871969068603e83190cea06840d682130352104c0d541ad8c96193405080f70357368c1438dd8835336641438dd0834f200c05041a19b2a0a1c6e641458c96000a056c0ad08420512056c0ad199605446974173997233342c48cde828b32b46db8cb080ef0d9403b40f38cb215442d09269238e0da462583910ee603cc2f485e7028a05ca0cfc94b136e062201cd265007101fe04386e500fe31420cec55701bd065e0a7825a8273064417a409b9006001c50f88031562200c048800d124e197c04d8c5081cb200c606409181221ad46f140918122315432f8c510bb2088c18c4091812218ac09c80e5186504e61998139156102460488ab08233009c91b40c3804e305a048c3330616197c62886b50c6e30345f480c3078a0f4c6248091097a15e40fe8a0881874934427409b861602468ee8c54804f0dd408c800d03a607540138b830d1a1edc06140278232074c401800d06ea07540cc80070c7218ec5f0816d0036026c013805b0122040c19c409190060242013c00d02da009c19f8da909a60fe449c86910ba2436208cc19906ea046434888891c31046608c80f5107e12620cacc57131a4b2c62440138b12004a047c1cf011e46d20c8cbdd0d1d06365ef83a28087010c195418b8c362014346417990661dd435640d9a4d248f423a836906160e3c1c890b521aa03640c8817880c3200c6288ab10b9201840c583c50afa07f40038803216a287a030c181000e200c0238c050222284c4c08c2f169a3ce4185855723ba18dc06f8927161e03d403088ef01d237720c5c803008e099c0c68da511f203d44c6818b18a9063e4018a1e831b172431b92970aed062e2ab80df1629061656780cb0efa186c161868c82f717242bb8047049605ea0c1c37515f906062e48da8822307f400392c7142500e6088803882f3044492f417382221bd20b8c11105c505ae088910682c33cfc427415d9c722c4a0abc78f02ab011c27e414d89020f3c11a414984de484206fc30d01bd051e2fa82eb0c35050e05d80bd103504f6087884e8277200c61d4139a55e213a098c131050e0a246e241319b120a146c6412f88420c6208fc47b023d04a62d48318824f0284697411d812e1fe208cca7710f9014619880510f0d045e096864d0e79044640187a48213200c62841018ce20b9a07ed20d143103e64728b47036e2fba078c09704e903560a781db1f7a0344093875481a742b415340d184a2081205cca87029a02e2067c1c9074503366938d290ced0316130892c8187067c19140c192663162022c98d008a262205cce7f02ae3dd202cc7ed00b222ac089888e816f371c14f40b1853e2c6c12a40af804e047407e80ae802b00543e087df036e1f9200ac01512a621e2056cf6f1d0a051c7a040a99d5e15b204ac113231d01e61a3838e80ef0e3c71c82d303fa435c150403986d21dcc1c882dd007101ce16080f080df041c164404181d60102036c559153d019601388dc809b08240f1404385122c3201cc30b24d248f485a90d508ea064492f40378c964942018c3670812156c92a402f85f61412008cca306ca2de2006c66f0a4600c400680110c9a384c8b790aa802301e4008400d807200c40038523002210041b089eb0bf21bb432f9211001a19bc10f81a32246200c06583c101da05a402185130c6212cc070829b14e6087401b802f0315010e00885230802197c01c800d03460f04401866f043e20a43fa8031000e0f243fb8ccf1a4d00e6008803113d617e429184010dda068c17840318062148c07d80070022) (ReplayFast.packedGroup 6 0x66a077c80301dd0a5e4018844852b200c483429190061e82147c80318ad0a2e4018ab08513200c620428790062bc2142c80316c10a0e4018b7884ff200c5f2427b90062a4213ac80312e509be4018a0684db200c5f4426590062d1a12fc80317fd09564018bee84a7200c47242519006240a127c803122d0936401888a8497200c4f342479006276a122c80313a108f64018a128477200c537423590062a82119c803130108b640189b4844b200c4cd42239006255a10fc803137108664018c7a842f200c561421590063002109c803166d082e4018c588413200c5714205900630da0ffc803160507ce401894883d7200c59a41e3900629720f0c803161d077e4018a4883b7200c4a041d790062b7a0eac803119507464018918838f200c49641719006227a0b5c80311f1058e40188b28287200c4774135900630ca095c8030046269462440179006005a06cc80306164ac462440d39006315205dc4c7115a282205bc4ad027500960c08024813f003c43a40978a2604ea047c311013d003e007867305e60a845b58cf3011e094c33783991fb1023e17991010745003e047824b049a0e9c1cf8819025611f4007408f902219bc04b803f026a0bcc06783a3007e19bc33986710166034c1518a5f144603245c084450476023a04bc66f0ce20a041c58399038e0e5c11f9183042e023404b82950dd62aec8af91171a2221ac37c80b70c0e07b40b8846d0de102de55d866d07161b74234816a81670bf417991a703a6036418c8803189202cc006923706f20ddc5f4814301961bb48208c50816702cc17991a71406064c40180c106c2315c62a90c918b102ce4f481d310063124427831905e6469c8c1800701b2074487b8ad7011a43d40d580fb016e058c05d8c57049a0cd42d98a170165074617991a703a244040d541d181b212720e7c1b3021e0d5a0e4cd3b1c7107160b1813a80f30b6403c41c3a38e2aba09ec13d11bd00ee71c81fd00750276006813a8003000404e41c180023e520dfc0011cc1057e000815e80eb000403a41b9800221420d6c001098906ae0008fde8353000441741a1800234d20ccc0012349065600090948327000448f41738002484a0a5c00103e505160008d42827b00043794131800219da079c0010c91031642780f3018a043c78588b281e703cc195412f94920c3459b41278002430a08ec001104903460a780d103b63eea07bc195143d03ce8e3807a81e3287c08788f881c72ddc141899481b300040e985d3003e047484a80971832452c62d827e81af16b418c40cd86ca0d12047c0f1257a023a05fc201015102ee749815b1bb5028e1e7831881430f4418c402981e60362010c1b70a81007e000879c802f04f48e3400180020084325864d0052005c00f804916da171412388030142314200fc02900020084325862f0c56007c0518002803f00a40108319003e0004317862b1c4a1044717851d0147091c2cd40298632007c0148dfb082e3822014c319003e00a46fc841d1c11007e000801f0cea186c32684fb00020084325862f0c5638f4001859b048e380a00bc0bf0003005c40180cd0042007c326864f049a252c01e87f70176091c6968000802f200c0668021003e193433a864f01c609348e08723129601241538001002e028c16581991139000633a801f054e192c1b88d191a4634bc00085670512268a066c64d019a13e47398e02819b00840668af31bf10336066864b1c12000c01080e70632007c2098dfb0b2a114a066c64b0c9a124418c8e0907d637e407b83cc817f007c73c40218042192c32680bf06323b2c066917907d6124435a8e2b08362b72066cecb063202fc67f81c9038502fe32681d10c9a1ea2014c64d0c960fac33a802881771934327812c805322ec10940218052192c0018021003e095411b825b06323b2c326864f199e02ec24c83eb0b1611e424e80bf10060cdc09681268177008400f80290c960954001825b199e0c640c98ecb0c9a19d432780cd08fa16540dc86d108c602ec15387a901320cdc699883d24550336014864b00060c647658021003e18bc31586750b3203dc73680cd09ca0a9c66a88bb0385033618c8ecb0052008400f864b1cda1f0c2728d9f19aa37b414481c308c6342a05fc01f0c9619d407080bf063e028c07b87c2817734c420d8ca8815b200c4c640a3803e04c467c8ced050633d2014c0211d96336c6d18e3d0052028a055c5951e51028e18c801f0c96193433a841f083238746f383eb08c60a9c68282890af501f64438c2e805311e418c8ceb03910086010802900aa39bc03e8029004208fc315862f00aa39bc2cf880318a202842fd847d0bfe0b4434780bb1c5e336c18c84a10832151471e40a19b6a38ca03ec1450c5e18ac8f8402186320084014831900fa336c0e481c308f207f4317862b047e02842cd840c814336f400f8df10c9a193c4f18d6309fe152c6c0814b014602aa03ec0a100520c64210841d00fa33544f183190052192c326819309fe152c05680fb0869028601483190c9619346658e25039201f471089e31aaa064c27f814b0a9635d203ec64b0c5e18ac001823f0b3500a60148cc31bf2015403e8e091cde37ec050857f0b0245dc70640a19bf201547378dfb003e377c06b864b0c9a19d432780a11c0e0ecc6ff82c71c820332050c01f1bbe)))) (q (q (ReplayFast.packedGroup 6 0x19449d873b001e2b9c3a44067804a0fbc03389f0826f33fc001859d08fa17c43099175026104a606981038aa615b45078082815302a413781c7223a05c2044c1c704c206ba006c0df0111000e0068103144e000a006c007001a00040ef80f90b62049e0e880170411049600081d1078a0f8c17e8215223a087a006c103001a0a22009c93d00610036081800d01f20f8c51382fd01f2351c33c83c5024e004c0928222824f03e46a38265024b049c65740138b62042432c911d03aa32bc18085d700e645cc340400d800e0e2c08180f907c6289c2d882fd024a094c137827500260032092c0f90206289c2d882fd024a0f140b5911d126d049e23e8604824b4b143344107816e134a081c10901f2035c023828e81f30424094840481bf152c2678af30cd2449479f40d9808e0f8c407408995e603e406c8eb9011233fc81b40d995e603e406c80df19fe3ada07ccaf31d76040c82380f919fe40ea081caf31d760494267866902a23d62080c295041503fe05b809681f3106418c40df882e0c6206cc423063103562d98318816b140422240af8a0205ba055c1670275029e294813a812305a409d40798cde04ea039cd470ae901ae0b480ae80d3074c0af40658cda0402030c54b0565017e00080fe805700ac02f404193c20422015c3190fce16cc202402784a209344bf85d90212197c03c824c803b04245e58c96803303f41588a18802b144488a90c8801b09bc12a825304ca03e4053400b839e19a2000c019004e0054000800d0e0203d40328a2106c602d400e802b0082060c030800b06fa08ba005c00106c6062c30b8acf003a2d5c02085fd0e0200340c28495113a039c18c80ab16e2002c0394061801a03d4000866d0c2601ac345850d00c101960068027002a03d400087010c7602445f08181080a0004084800d063216a406a4027802a0004013863b00ca1782013c5cd028e0054000818b0c2e1c042fe82a0802b064c00a8007000204240698027063201a420285a9031e03263a880ac80d70df40d28e1880d305941494027802a00347314015801a005406485f506f61a4429780691a8d005624a802703260052013c375004e48dc08187ee80c305b4847810701b10056006806b0632000408480d300c203b406f81810d6a005206fc4050b5237f48e2406181a6125400680f500020424003877d01962e7c55a8cf7026e040c345836100c20242035c00d01ea1254000800701ce1df40658b9f156a33dc081868b0212034c1b08375012204dc030cbd3027610a4035401580020182005c75503ba002c00a40d98ac603ca05ac66d02960d8a00cc0d3000e063c09380ad0032060405a408f840200c60df83248033049c00c809b06a6023c01880b5880a3b7c0a440318b92026c5678207195e235c33483010002003400383190d6a13fc01880b51236126c731857501c2039c1318f150b160cbc8698934816b09dc1158e812509023e09380ac8033049c0bc808f080a037c18680192562076a00cc17901be001c047812700020424006860701b2006411182250cba0c340d78e391c62468c0de81bb03620d0c84280b5230a1bea06fc007024e012a047c179024e00040848557000e060404d80df048a071c155808e81bf060400081090aae001c18680df0cba06740f48060833b0004084809b0339037e04d80df03b507a611981af097618a20bcc127000e0004084824703c607cc1858179080a0604030928b03c1049e2e68126839b0f1448641bf861a0c2c0f141799e16078a0a4c0d903c502960f9830d03b600641a0404b848a091c0e392730495010600085c911ae1372000c1f5008207340a4804b06ea17b476881790cbe484400681f708f63ccc33480070cda06fc8bf84fd014a00040a940418bda073476887d1029e01020d7c1c7238e076a020c1cd02f207d4908800d000e01040f6825b04b20a940f481af218a05820f6cd471e650736908883b03e905e62e58a04813f18b4009c10f0cd10036006849104d90036006813b008e101400985d70992034a009c09f008e101418c80130cbe41040844013808e101418c83cf0d1a112c00686031c8a04ec0698429029e410c8178b7119d640d43a287390026042204fc09f1c8a1a342b883050421027e02383190cbe04248208404810709bc100827480d703e41c88264805f173401780b305f6352c2488c25091e125c16580cb039a01ac0bc402f8b9a0ae404180090d6a13fc2e68337025a34dc0984009813e0dbc04182fb0b9a00bc43a819303da43dc004849102f107b601f81ed08ee095c653402f805e097417e84051a96175c95980d2805f027c2e6802f1f521f2215cc00f02610a8e28a8bd305450ade15a82b717a614544708289004205aa15bc2a30416238491e828a856b0ad417e84050416063c014828a856b027c47041b7836e029a158c8031ced01f6401807c818b200c062412f900604ba068c80301a103de40180f68237200c08d40f1900603c2088c803022101fe401807e81d3200c074416190060582060c803018103e640180f881fb200c07e40119006004203dc80300f500664018018810b200c042405b9006016a157c803062d0ab640182ac8557200c52142a990062a62130c80304c109de4018276854f200c3c642a39006215a14ec80314510a6e4018c128533200c596419b9006) (q (ReplayFast.packedGroup 6 0xc24310830b002a0822026c25d0099019e06981c7048e021441540659dbe1012026c04d0211018e127801703ad0186031920e80b3058c10b805900aa2c3202bc0950cd10136069819b04f9003e1458405001e3c2c13340498402063a01ec00d0255003e056800d8ce20654024800109320124032800d0d0e0df41bd80570ce2149401e800f01962b5c1ac81b90d0e07047998104807b14940e5400f809201941ba805706f60df4006814f0a4a1a1c33880cb011a2b5c139812306b204f4034804d03dd003601e804900ae003c032837d06ea10148bf800d00ce152c0304069880a03e4034903280cf134431c8ba480c3053c334806101ce067a030c0691d6900f6024800f00ca0dd404d8061009201941ba814f0cd2001c02b81a707d600f48928eb4801f0124032837506c2015c20280d3000e063c00082810696071400788e1051e0a44145826d05120e3c16e90b508520e4488f81e5036217741354065803e01940698057038a101412e800f801e374a032c057080a034c2a9804906be071431d806523da1a342eb91bf04d901961af863b02b604e4024c0d3000e063c0248361038a19c403281ab0166082c470828f06a20d3c136404980ca02cc024867103560714033828f0416034c2ed8057080a238425484ab0c4e0a2c0a78369183e487c9598221031e079c10190b480cf015c202806706be0c2406080d30aa618a2033c1c50ce206ac02b840504ba034c2a9801f00cd0126035835f04ba09c402b84050ce201940d581c500e2034c0ad909325661d5c024407181a6129c10292c1026901ae0e28065016619c40d58315031e01ac2538205169204d401c823480d7015c18a818f06ba0c240e2840501a6154c192909303fa399410a8a9304f501a6051826c80cf170c8dd804880cb07140c9828f023a082c02b840501a6176c03284c904a901960698a3904d9018e24180b480af19c43cc40118cf207ac00880070506018c50e405583b6020413d403f800e00fc028c28b238e063a027c0a1080901160df8326807f00fc022804b800e0cda022c045007e13ec749404583a60694022847b0319011608581d3220219a489280b30ff2011406d854502a501160858cc1026100fe085803f008e00bc2028669006a1fe40e9804509b606b457384d70c7e45840a281a3019d00fe0258007007d012e085804b254645fc26b924700d200d2025c10b0cd2001c02580f109ae191c31c863f0382190c33487f9016635ac4a584651316038424e847d08ba16642bc80f88097042c3348af300061172024c25f0bb60852022c4d90a9a2bcc1e38152807f19a40e980f0806b001c016c0f10cd1006e2a9856d24120354154400f885209b2001c00f00060fa400d4003800e01141f1800f0006021c5738d5f248e15641f08035007e012407680eb01ce014c3b8802d0cd20144025889100aa197c452837500ea045c4f28161047e013a02ac8910cd20e240b9917f0ae609e4035804e809700d402880ed07c6003c6af804a80a708341704051806a00360a7800c809702f40994049801e01141f192470006021c57383e1006a01c424e86ed08f611e423e88270b3a0d5404b823703e200b406c866915e601241af804b112202ba025c6690c22053c0864049800611e423e859d03e20d5401a86ed15ce0e1c501817301f615cc26980df05da0924056403f8ce219b44878187007d011620280d5001e0a3a01ac00f144e006e20280d5051d003e0078035003601240298045017a031c247813f0cd213f40ec8152808b00d40248055001e3a04022819305ee02c2022c003006a33fc025804500a6012402a801b001e3a040a0805104860032028c669000e07c4027c2490111011601a83e9080a0f9400780011cc6126c6b6808b000e0f1409480b7012e1094054844f010500d601a800f000e000c1e28cff104e011424b8047080a470c5b88a5301a61b9c0c98103012e047c11c84de808b000c67f8827006a003c7318045245a00046a38e63071235b400780030ab24a1c45f8097009e398c657817b08fa01cc334815522fe0e940288152809f000406081250c220a543414045800200d47318d6d000633fc4138007008a10141f08559250e021c10e82a3009e0c04657817b00e601ac04c866902aa054a027c00f01a1011600383c50aca470c5b88a53012e034c081800100120ada01ac0070002000c1e283e308ae1234248840501a6154c67f80c1104e2a5c04b80350ada011404982a300f6082c6bd88e0808b046c1444035800633fc1f1840501a6154c23083dd078a00bc47490a9212e00d401687430c7635343c9403588c242a4474802f212e001c18083e30922003c74082a509fa2ccc78a8044801f003c118804f0246000c67f804b047200d407a80650311012e2ce861710c900d60078049000600d467f80010182034c1188055000e089c02586390c86166430b8196806b08c4027812307ca1fe427e8034801f00940038001000604dc1138239046e1dc400786350c7619442c9806707660f7406981ab15ce015c13c80a5060244943348af30276051c73184fd16660e246b387e3055e087a0a3d0ff234d04ee49e815b13090296000884700970094025840480cb123c0e5404b8aa6012c0df87250149003e0018137046e001c67f8067001e0edc2cc400f88fa184c4878c690332) (ReplayFast.packedGroup 6 0x2b2004c405238a034a001c03f0012000c144820b02b20a2a001c00303f5002600280b70006001c0c789c70089000e06980070012063c001828f0416001406085db00d219fc28a810101fe024400a842503fa447c194840502163dcc1074009800e002400e818f018a1012004c019000a278424c80038006006400288e90f0610140048007011e063a001c20b000a0024001800700260c04069801f054603042028027143209541288201010219fc0be828c804f1a0c1b08dc30745007e0698013000e000c202800904da063c100801f03c6314c0b1401f81a6002410591d903f5004e002800700061014004818f0402004a001c005003215647af817b195e17bc7318ae9000619a427e917f017100260028009015900660028019001202b4013801f00320c04000803f0b9232bc5628ac0804f001c01f80190002042410580d3080a001400080330bc619fc4dd82a303f5007e00c800502ae03e420288e90012000408480d30aae001c0648066803300fc0848007000a006400b81a909fa1e3c07b4019807e034c0848019000a040428a80ff084a28dc10540198416066c08480330cfd003600b820a800b099c00280e5006205ac08a8034800b007c013800d03f6009c01d8027006e05d40698405005e181c002838b0cd2216471c807d003209fa01bc005005e01fc0694027800a00fc01b80d3004e081411991d90469009e0138037803a07ea017c005051e00bc0188037003a012c021823303c238e40fe820102421012021c04b008e010a025c007048a00c401b801d000e091c002828f005e071c00081df23b2034a021c007051e00c40218a19047a19a48fc919b098e01e45a281a1029a1012021c031006e00740224037800e04b40038337006e0a3c01884f90d6a34dc0d04037806200dc02584f90d6a0a747a24037800a0a3c017842d000e063c0038005051e00bc018833700b61ad48a080e8806300fc002c031006e086c0218005006200dc153862d03d601b403140438062001401b824f043608b40058282806f001c0c7801f00850016018828f006e0d2c01e80050087099c021820900ea19a2021c0d311c24a6414540378086184401b8def04cd010e00f8266806f099c01881eb003e0a1c0f18039042500c6003818f006e00c40268e39061a000410580e3015900c6018804303f500c601880e524ae05aa026c03100ae00040388037009a0782023c1130cd100de003824b1692015c018c8e1078a001c01b80430062078411e804d008e08ca026c001019a0812023c1e100ca1724088857c8063099c0008037008600c42e6804d008e0f4c17e8404809b01740274047842a01dc0ff4031806e00c4021804d009e011c0ae404d878a07f49428405040202b2018c0ad0a7200741e2803103fa08049428404806f01340288055078a02b40038053031e00dc0b5405580a2011c0274053800e28641288225163e22e420281fd2509014602680070466050c005823c809b000403881fb000e063c3168001000e063c2e680770dc1010e3388b45001d00de08a81b6803f00dc01f8007009a0cdc33480170086007c0b588e106da02b2021c007009a0cdc33480430c5a0782026c66901ca005c33681950256010e42c81fa806f19a40728113006b1ad48a04019a566182c30782690ace2bbc22a4017802e14e40008498802f000414780170032034c1448037080a00d404e8429223e175c2ec81092502483a01ac265000a001c1378d7104f5009e42c86688033005c056801901a631f40024019800e092c002834b055642141224017807e0a22002c1fb002e030c00c8005013a07ec00b80c3000e00d400e800104ce009c116824f00aa0a0c14c8042804f034c0fd80170186009a00cc051000a0274003803503f600740008219044a03f400c8285009a1e7a013c035015a23840fd8005013a007401a8971004d0146002809d03f6007401a800104be09d412a805104a5005e0fd8005002e02dc04e814f02320bfc055805f0d8a029c04b40178136034c00281fb0002005c08c83751b260bfc0c880ab0bee27fa00bc007006a07ec002809d003a006400b80590475005e0fd8005013a00740038267006a00048e382ad0fb60a5c0358026800b001c0c7801702d6001428a80d304da10a4284400583f6034c01a801d02b6003c336806f0212197c376884d0802483c2ac806106f617dc5d281cb06b2039c07080050382136c0798053031212940fc810b212602ec13f406f81a601bc2ec8f3b04d901be000828e80ab000414182bb072901464b88264802f099c0288035002e076c005823a80a3001c01f866900a228648e5821680a319a401a8007031e06d408791c700aa05fa01ac1fb006a001c028406d8002070a026c10b016e041c26b84db078a11542278177084a09449468096806b003401a4019800e006200ec00d01e900560558071007e001c038801505e601c418d800d003a01bc0ec83a2803b01c4006835d053e037445e83a2802b001c00a8071005e0a3a00ac07b01a6007403684050aa6030400a401d81a601c40178109003a101406b85d101a6176c30682d3009a0a8203dc18f001a049a038c19300c7001c0c7800d00e2034c0318069239219a2038c071049d01d6957820480e70c8413d8083216901c60e8816300720752035c321238e25c414b40698c4a))) (q (ReplayFast.packedGroup 4 0x421c002800101ae0102007c00f0026087c0f981c70022005a009c00f03f6004c0ef81c90411004e00b826703f600461868001000a0c9c1148e38801f07ec1b28def031d00060088007031e10140098001000601c40078073014602fa009c001000601c400a8405043e00a40ed4011800e00440fd818f16320052008c0010415003e00188e1001e05ac00880010026040401082888027001c00180050002004c038818f016e101455280ac8027000410581fb0006004c1b288e08027000c007801111c205ac86f82888023099c00780110002000c038840500260052008c007002219a40c7800f049a472c0ed4011831e19a4007840504021244374832b01aa03ba007c2670032000c190800f000a000420280d300360ad401580108037101400781fb1dbe02b200cc00f064200042028213025e00ec958821e802b000c470401382d6027c109802903c5002633481b30f3e073c50e4001801200040038405000623840c781fb051e004c056824101a5004e0fd8007031e004c016862c8027005c003803b031d00263348007002e00f4145818f01e2471a001c005000e00640018001002e06a406989e1080a0024011803f109a006c6c281cc8013000c00080170352001c2028009053603540c78edf0459002620280070006005c0d480090092) (q (ReplayFast.packedGroup 1 0x4012800b02d50026004800f031d0026004800c801f0a3c01c828a8013003c01e801100120222008c00102ae0012004c00f002200f4004824e8023) (ReplayFast.packedGroup 0 0xa000400182f91aa1000e003800311c202b4004818f000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34972 : (runProg 6 (evenMask 217) (s34972,get4 s34972 0) p34972).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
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
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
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
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h64 h76 h77 h84 h91 h94 h100 h104 h107 h110 h116 h117 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u13 := (R u77 Z599 77)
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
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
  have u69 := (R u77 (R u71 (R u65 Z231 65) 71) 77)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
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
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s34972 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4803 u76 76) u91 91),(R Z7621 u116 116),(R u1 Z4 1)⟩,⟨Z882,Z5367,Z882,Z882⟩,⟨(R Z1790 u43 43),(R Z5752 u124 124),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2875 u117 117),(R Z6548 u28 28),(R Z2875 u117 117),(R Z2875 u117 117)⟩⟩,⟨⟨Z267,Z4930,Z267,Z267⟩,⟨Z1076,(R (R Z5451 u91 91) u100 100),Z1076,Z1076⟩,⟨(R u71 Z2018 71),Z5854,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),Z6763,(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z5039,(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R u84 Z1226 84),(R Z5531 u100 100),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2295,Z6066,Z2295,Z2295⟩,⟨Z3609,Z6900,Z3609,Z3609⟩⟩,⟨⟨(R u77 Z679 77),(R Z5275 u124 124),(R u77 Z679 77),(R u77 Z679 77)⟩,⟨(R Z1601 u91 91),(R (R (R Z5654 u43 43) u100 100) u107 107),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2619,(R Z6342 u116 116),Z2619,Z2619⟩,⟨(R Z4490 u100 100),Z7231,(R Z4490 u100 100),(R Z4490 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4835 u76 76),Z7708,(R u65 Z25 65)⟩,⟨Z909,Z5390,Z909,Z909⟩,⟨Z1834,(R Z5777 u124 124),Z1834,Z1834⟩,⟨(R u57 Z2941 57),Z6614,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z298 u69 69),Z4951,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1124 u94 94),(R (R Z5471 u91 91) u124 124),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R (R Z5871 u117 117) u124 124),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨Z3351,(R Z6816 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z483,Z5198,Z483,Z483⟩,⟨Z1288,Z5574,Z1288,Z1288⟩,⟨Z2429,Z6124,Z2429,Z2429⟩,⟨Z3727,Z6988,Z3727,Z3727⟩⟩,⟨⟨(R u77 (R u71 Z742 71) 77),Z5300,(R u77 (R u71 Z742 71) 77),(R u77 (R u71 Z742 71) 77)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R (R Z5674 u43 43) u100 100) u107 107),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R Z2664 u116 116),Z6392,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨(R (R (R Z4613 u43 43) u107 107) u124 124),(R Z7288 u116 116),(R (R (R Z4613 u43 43) u107 107) u124 124),(R (R (R Z4613 u43 43) u107 107) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4864 u76 76) u117 117),(R (R Z7757 u28 28) u116 116),(R u1 Z44 1)⟩,⟨(R u84 Z999 84),(R Z5410 u124 124),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1919 u69 69),(R (R (R Z5800 u43 43) u107 107) u124 124),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u121 Z2960 121),(R Z6704 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4982 u43 43) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1161 71),(R (R Z5490 u91 91) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z5988,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3390,Z6849,Z3390,Z3390⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R Z5220 u91 91) u124 124),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R (R Z1363 u28 28) u155 155),(R (R Z5596 u100 100) u124 124),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z6166,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,⟨(R (R Z4002 u76 76) u100 100),Z7074,(R (R Z4002 u76 76) u100 100),(R (R Z4002 u76 76) u100 100)⟩⟩,⟨⟨Z780,(R Z5317 u91 91),Z780,Z780⟩,⟨(R u65 Z1704 65),(R Z5695 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6446,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨(R Z4734 u76 76),Z7457,(R Z4734 u76 76),(R Z4734 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4891 u76 76),Z7799,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1025,(R (R Z5431 u91 91) u100 100),Z1025,Z1025⟩,⟨(R u104 Z1962 104),(R Z5824 u117 117),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u124 124),Z6741,(R (R (R Z3069 u91 91) u107 107) u124 124),(R (R (R Z3069 u91 91) u107 107) u124 124)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z5007,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1205 u20 20),(R Z5507 u91 91),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2255,Z6028,Z2255,Z2255⟩,⟨Z3491,(R Z6881 u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u77 Z632 77),(R Z5251 u100 100),(R u77 Z632 77),(R u77 Z632 77)⟩,⟨Z1553,(R Z5636 u124 124),Z1553,Z1553⟩,⟨(R u121 Z2548 121),Z6224,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z4290,Z7154,Z4290,Z4290⟩⟩,⟨⟨Z811,Z5345,Z811,Z811⟩,⟨Z1746,(R Z5713 u117 117),Z1746,Z1746⟩,⟨Z2830,(R Z6496 u28 28),Z2830,Z2830⟩,⟨(R Z4774 u76 76),(R Z7550 u116 116),(R Z4774 u76 76),(R Z4774 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4812 u76 76) u91 91),Z7639,(R u1 Z10 1)⟩,⟨(R u84 Z891 84),Z5372,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1814 u100 100),(R (R (R Z5757 u43 43) u107 107) u117 117),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2885,(R (R Z6562 u28 28) u116 116),Z2885,Z2885⟩⟩,⟨⟨Z272,Z4934,Z272,Z272⟩,⟨Z1088,(R (R (R Z5455 u43 43) u91 91) u107 107),Z1088,Z1088⟩,⟨(R u71 Z2023 71),(R (R Z5858 u117 117) u124 124),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3257,Z6789,Z3257,Z3257⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R Z5043 u117 117),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1235,Z5545,Z1235,Z1235⟩,⟨(R (R (R (R Z2319 u13 13) u46 46) u61 61) u173 173),Z6080,(R (R (R (R Z2319 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2319 u13 13) u46 46) u61 61) u173 173)⟩,⟨Z3635,Z6906,Z3635,Z3635⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5279 u43 43) u107 107),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1605 u91 91),(R (R Z5661 u100 100) u124 124),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2632,Z6354,Z2632,Z2632⟩,⟨(R (R Z4518 u43 43) u107 107),(R Z7248 u28 28),(R (R Z4518 u43 43) u107 107),(R (R Z4518 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z4840 u43 43) u76 76) u100 100) u107 107),(R Z7737 u28 28),(R u65 Z32 65)⟩,⟨Z932,Z5396,Z932,Z932⟩,⟨Z1879,(R Z5781 u124 124),Z1879,Z1879⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z6632,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4955 u91 91),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1129,(R (R (R Z5475 u43 43) u91 91) u107 107),Z1129,Z1129⟩,⟨(R u57 Z2100 57),Z5958,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3357,Z6825,Z3357,Z3357⟩⟩,⟨⟨(R Z487 u76 76),Z5203,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5578,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2441,(R Z6132 u28 28),Z2441,Z2441⟩,⟨Z3757,Z7009,Z3757,Z3757⟩⟩,⟨⟨(R u71 Z749 71),Z5304,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1659,(R (R (R (R Z5678 u43 43) u100 100) u107 107) u124 124),Z1659,Z1659⟩,⟨Z2669,Z6404,Z2669,Z2669⟩,⟨(R Z4658 u117 117),Z7416,(R Z4658 u117 117),(R Z4658 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4870 u43 43) u76 76) u107 107),(R Z7765 u28 28),(R u65 Z65 65)⟩,⟨(R u84 Z1007 84),(R Z5417 u124 124),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1923 u69 69) u117 117),(R (R (R Z5805 u43 43) u107 107) u124 124),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u121 Z2964 121),Z6716,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4988,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1169 71),(R (R Z5495 u91 91) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2164,Z5996,Z2164,Z2164⟩,⟨Z3422,Z6859,Z3422,Z3422⟩⟩,⟨⟨Z550,(R Z5233 u124 124),Z550,Z550⟩,⟨(R (R (R Z1443 u76 76) u91 91) u124 124),(R (R Z5608 u43 43) u107 107),(R (R (R Z1443 u76 76) u91 91) u124 124),(R (R (R Z1443 u76 76) u91 91) u124 124)⟩,⟨(R u104 Z2489 104),Z6184,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨(R Z4038 u76 76),Z7083,(R Z4038 u76 76),(R Z4038 u76 76)⟩⟩,⟨⟨Z787,(R Z5321 u91 91),Z787,Z787⟩,⟨Z1718,(R Z5699 u100 100),Z1718,Z1718⟩,⟨(R u126 Z2809 126),(R Z6456 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R Z4740 u76 76),(R Z7466 u116 116),(R Z4740 u76 76),(R Z4740 u76 76)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4896 u76 76) u124 124),(R Z7815 u116 116),Z141⟩,⟨Z1038,(R Z5437 u91 91),Z1038,Z1038⟩,⟨Z1977,(R Z5832 u117 117),Z1977,Z1977⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z6749,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z368 71),Z5015,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1210,Z5513,Z1210,Z1210⟩,⟨Z2259,Z6036,Z2259,Z2259⟩,⟨Z3503,Z6887,Z3503,Z3503⟩⟩,⟨⟨(R u77 Z644 77),(R (R Z5256 u100 100) u124 124),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨Z1560,Z5642,Z1560,Z1560⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6296,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨(R (R (R Z4334 u43 43) u91 91) u107 107),(R Z7170 u116 116),(R (R (R Z4334 u43 43) u91 91) u107 107),(R (R (R Z4334 u43 43) u91 91) u107 107)⟩⟩,⟨⟨(R u65 Z840 65),(R Z5352 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1758,(R (R (R Z5723 u43 43) u107 107) u124 124),Z1758,Z1758⟩,⟨Z2843,Z6508,Z2843,Z2843⟩,⟨(R (R Z4782 u76 76) u124 124),(R Z7578 u28 28),(R (R Z4782 u76 76) u124 124),(R (R Z4782 u76 76) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4822 u76 76) u117 117),(R Z7651 u28 28),(R u1 Z15 1)⟩,⟨Z899,(R Z5378 u117 117),Z899,Z899⟩,⟨Z1820,Z5762,Z1820,Z1820⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),Z6576,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z289,(R Z4940 u100 100),Z289,Z289⟩,⟨Z1105,(R (R Z5462 u91 91) u124 124),Z1105,Z1105⟩,⟨(R u104 Z2070 104),(R Z5862 u124 124),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R Z3261 u128 128),Z6799,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z453,(R Z5049 u124 124),Z453,Z453⟩,⟨(R u57 Z1248 57),Z5550,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u77 Z2339 77),(R Z6096 u116 116),(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3645,Z6939,Z3645,Z3645⟩⟩,⟨⟨(R u7 Z714 7),Z5285,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5666 u100 100),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2656,(R Z6364 u28 28),Z2656,Z2656⟩,⟨(R Z4574 u117 117),Z7261,(R Z4574 u117 117),(R Z4574 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4847 u76 76) u100 100) u124 124),(R Z7744 u28 28),(R u1 Z36 1)⟩,⟨(R Z942 u20 20),(R Z5401 u124 124),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1893,(R Z5785 u117 117),Z1893,Z1893⟩,⟨(R u121 Z2952 121),(R Z6648 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4962 u91 91) u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1139 7),(R (R (R (R Z5479 u43 43) u91 91) u107 107) u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2119 121),Z5970,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3375,(R Z6837 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z491,(R (R Z5210 u91 91) u100 100),Z491,Z491⟩,⟨Z1328,(R (R Z5582 u117 117) u124 124),Z1328,Z1328⟩,⟨(R Z2450 u107 107),Z6142,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3823,Z7038,Z3823,Z3823⟩⟩,⟨⟨Z768,(R (R Z5308 u117 117) u124 124),Z768,Z768⟩,⟨(R u65 Z1689 65),(R Z5682 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2677,Z6416,Z2677,Z2677⟩,⟨Z4682,Z7440,Z4682,Z4682⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4875 u43 43) u76 76) u107 107),(R Z7774 u116 116),(R u65 Z69 65)⟩,⟨(R u84 Z1017 84),(R Z5421 u91 91),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R Z5809 u43 43) u107 107) u124 124),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨Z3018,Z6724,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z336 7),(R Z4992 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1175 71),(R (R Z5499 u91 91) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2183 u110 110),Z6006,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3428,Z6865,Z3428,Z3428⟩⟩,⟨⟨Z557,Z5239,Z557,Z557⟩,⟨(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157),(R (R Z5617 u43 43) u107 107),(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2509 57),(R Z6196 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z4082,Z7114,Z4082,Z4082⟩⟩,⟨⟨Z799,(R (R Z5325 u91 91) u124 124),Z799,Z799⟩,⟨Z1726,(R (R (R Z5703 u100 100) u117 117) u124 124),Z1726,Z1726⟩,⟨(R u126 Z2816 126),Z6466,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4746 u76 76),(R Z7488 u116 116),(R Z4746 u76 76),(R Z4746 u76 76)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4901 u76 76) u124 124),(R Z7828 u116 116),(R Z165 u20 20)⟩,⟨Z1051,(R (R Z5443 u91 91) u100 100),Z1051,Z1051⟩,⟨(R u7 Z1995 7),Z5838,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6754 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),Z5020,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1217,(R Z5519 u124 124),Z1217,Z1217⟩,⟨(R Z2264 u43 43),Z6050,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3519,(R Z6891 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u77 (R Z650 u69 69) 77),(R Z5264 u117 117),(R u77 (R Z650 u69 69) 77),(R u77 (R Z650 u69 69) 77)⟩,⟨Z1581,Z5646,Z1581,Z1581⟩,⟨Z2596,(R Z6312 u28 28),Z2596,Z2596⟩,⟨(R Z4406 u117 117),Z7195,(R Z4406 u117 117),(R Z4406 u117 117)⟩⟩,⟨⟨(R u65 Z849 65),(R Z5356 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1762 u100 100),Z5738,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2858,(R Z6526 u116 116),Z2858,Z2858⟩,⟨(R (R (R Z4790 u43 43) u76 76) u107 107),(R Z7590 u28 28),(R (R (R Z4790 u43 43) u76 76) u107 107),(R (R (R Z4790 u43 43) u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4830 u76 76),Z7663,(R u65 Z19 65)⟩,⟨(R u84 Z904 84),(R (R Z5383 u43 43) u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1827,(R Z5770 u117 117),Z1827,Z1827⟩,⟨(R u104 Z2920 104),(R Z6596 u116 116),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R Z294 u69 69),Z4946,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1114,(R Z5466 u91 91),Z1114,Z1114⟩,⟨(R u104 (R Z2077 u100 100) 104),Z5867,(R u104 (R Z2077 u100 100) 104),(R u104 (R Z2077 u100 100) 104)⟩,⟨Z3323,Z6806,Z3323,Z3323⟩⟩,⟨⟨Z462,(R Z5056 u124 124),Z462,Z462⟩,⟨(R u121 Z1271 121),Z5565,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2423 u43 43),Z6114,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3661,(R Z6961 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u77 (R u71 Z733 71) 77),(R Z5294 u117 117),(R u77 (R u71 Z733 71) 77),(R u77 (R u71 Z733 71) 77)⟩,⟨Z1638,(R (R Z5670 u100 100) u124 124),Z1638,Z1638⟩,⟨(R Z2660 u116 116),Z6374,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨(R (R Z4598 u43 43) u107 107),Z7274,(R (R Z4598 u43 43) u107 107),(R (R Z4598 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4857 u76 76) u124 124),(R Z7751 u28 28),(R u1 Z40 1)⟩,⟨(R u84 Z950 84),(R Z5406 u124 124),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1898,(R (R Z5789 u43 43) u107 107),Z1898,Z1898⟩,⟨(R u121 Z2956 121),(R Z6668 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4973,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1146 7),(R (R Z5486 u91 91) u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2136,Z5978,Z2136,Z2136⟩,⟨Z3384,(R Z6844 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R Z518 u43 43),(R Z5214 u91 91),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1339 u94 94),(R Z5588 u100 100),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2454,Z6158,Z2454,Z2454⟩,⟨Z3866,Z7049,Z3866,Z3866⟩⟩,⟨⟨Z775,(R Z5312 u124 124),Z775,Z775⟩,⟨(R u65 Z1698 65),(R Z5687 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2689 u20 20),Z6428,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z4699,(R Z7449 u28 28),Z4699,Z4699⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4886 u76 76),Z7791,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5426 u91 91),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u104 Z1953 104),(R (R (R Z5816 u43 43) u107 107) u124 124),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u57 Z3029 57),Z6735,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4997 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1197,(R (R Z5503 u91 91) u117 117),Z1197,Z1197⟩,⟨(R Z2188 u110 110),Z6020,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3471,Z6870,Z3471,Z3471⟩⟩,⟨⟨(R u77 Z626 77),Z5246,(R u77 Z626 77),(R u77 Z626 77)⟩,⟨(R u77 Z1485 77),Z5632,(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R u121 Z2535 121),Z6206,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨(R Z4206 u100 100),(R (R Z7135 u28 28) u116 116),(R Z4206 u100 100),(R Z4206 u100 100)⟩⟩,⟨⟨(R Z806 u76 76),(R Z5336 u117 117),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1735,(R (R Z5707 u100 100) u124 124),Z1735,Z1735⟩,⟨Z2826,(R Z6486 u116 116),Z2826,Z2826⟩,⟨(R Z4750 u76 76),Z7518,(R Z4750 u76 76),(R Z4750 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4924,(R Z7842 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1072 u69 69) u117 117),(R (R Z5447 u91 91) u100 100),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5849 u117 117),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3211,Z6758,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5027 u43 43) u107 107) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1222,(R Z5525 u100 100),Z1222,Z1222⟩,⟨(R (R (R Z2291 u76 76) u107 107) u124 124),Z6058,(R (R (R Z2291 u76 76) u107 107) u124 124),(R (R (R Z2291 u76 76) u107 107) u124 124)⟩,⟨Z3546,Z6895,Z3546,Z3546⟩⟩,⟨⟨(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142),Z5270,(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142)⟩,⟨Z1589,(R Z5650 u124 124),Z1589,Z1589⟩,⟨(R Z2610 u116 116),Z6324,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z4467,Z7204,Z4467,Z4467⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5361 u100 100) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1771,(R Z5745 u124 124),Z1771,Z1771⟩,⟨Z2869,(R Z6538 u28 28),Z2869,Z2869⟩,⟨(R Z4798 u76 76),(R (R Z7595 u28 28) u116 116),(R Z4798 u76 76),(R Z4798 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z4804 u43 43) u76 76) u91 91) u107 107),Z7622,(R u1 Z5 1)⟩,⟨Z884,Z5368,Z884,Z884⟩,⟨(R Z1791 u43 43),(R (R Z5753 u43 43) u107 107),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2876,(R Z6554 u28 28),Z2876,Z2876⟩⟩,⟨⟨Z268,Z4931,Z268,Z268⟩,⟨Z1077,(R (R (R Z5452 u91 91) u100 100) u124 124),Z1077,Z1077⟩,⟨(R u71 Z2019 71),(R Z5855 u124 124),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z6783 u28 28),(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u65 Z427 65),(R Z5040 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1227 84),(R Z5540 u124 124),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2306,Z6068,Z2306,Z2306⟩,⟨Z3611,Z6902,Z3611,Z3611⟩⟩,⟨⟨(R u77 Z680 77),Z5276,(R u77 Z680 77),(R u77 Z680 77)⟩,⟨(R Z1602 u91 91),(R Z5657 u100 100),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2620,(R Z6344 u116 116),Z2620,Z2620⟩,⟨(R Z4494 u100 100),Z7234,(R Z4494 u100 100),(R Z4494 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4836 u76 76) u124 124),(R Z7710 u116 116),(R u65 Z26 65)⟩,⟨Z910,Z5391,Z910,Z910⟩,⟨Z1838,Z5778,Z1838,Z1838⟩,⟨(R u57 Z2945 57),Z6620,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4952 u91 91),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1126 u94 94),(R Z5472 u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u104 (R Z2082 u100 100) 104),(R Z5872 u124 124),(R u104 (R Z2082 u100 100) 104),(R u104 (R Z2082 u100 100) 104)⟩,⟨Z3352,Z6817,Z3352,Z3352⟩⟩,⟨⟨Z484,(R (R Z5199 u43 43) u107 107),Z484,Z484⟩,⟨Z1296,(R Z5575 u124 124),Z1296,Z1296⟩,⟨Z2430,Z6126,Z2430,Z2430⟩,⟨Z3750,(R Z6990 u116 116),Z3750,Z3750⟩⟩,⟨⟨(R u77 (R u71 Z745 71) 77),(R Z5301 u124 124),(R u77 (R u71 Z745 71) 77),(R u77 (R u71 Z745 71) 77)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R (R Z5675 u43 43) u100 100) u107 107),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2665,(R Z6394 u116 116),Z2665,Z2665⟩,⟨(R (R (R Z4614 u43 43) u107 107) u124 124),(R Z7292 u116 116),(R (R (R Z4614 u43 43) u107 107) u124 124),(R (R (R Z4614 u43 43) u107 107) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4866 u76 76) u124 124),(R Z7758 u28 28),(R u65 Z62 65)⟩,⟨(R u84 Z1001 84),(R (R Z5413 u117 117) u124 124),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1920 u69 69) u117 117),(R (R Z5801 u43 43) u107 107),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u121 Z2961 121),Z6708,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4985,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1163 71),(R (R Z5492 u91 91) u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z5990 u28 28),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3412,Z6852,Z3412,Z3412⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z5221 u91 91),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5597 u100 100),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z6168,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,⟨(R (R (R Z4014 u43 43) u76 76) u107 107),Z7075,(R (R (R Z4014 u43 43) u76 76) u107 107),(R (R (R Z4014 u43 43) u76 76) u107 107)⟩⟩,⟨⟨Z782,(R (R (R Z5318 u43 43) u91 91) u107 107),Z782,Z782⟩,⟨Z1706,(R (R Z5696 u100 100) u124 124),Z1706,Z1706⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6448,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨(R Z4735 u76 76),Z7461,(R Z4735 u76 76),(R Z4735 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4892 u76 76) u124 124),Z7800,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1027,(R Z5432 u91 91),Z1027,Z1027⟩,⟨(R u104 Z1963 104),Z5825,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z3079,Z6744,Z3079,Z3079⟩⟩,⟨⟨(R u71 Z365 71),(R Z5008 u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1206,(R (R Z5508 u91 91) u124 124),Z1206,Z1206⟩,⟨Z2256,Z6030,Z2256,Z2256⟩,⟨Z3498,(R Z6883 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u77 Z635 77),(R Z5252 u100 100),(R u77 Z635 77),(R u77 Z635 77)⟩,⟨Z1554,Z5637,Z1554,Z1554⟩,⟨(R Z2556 u117 117),(R Z6226 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨(R Z4306 u124 124),Z7155,(R Z4306 u124 124),(R Z4306 u124 124)⟩⟩,⟨⟨(R u1 Z814 1),Z5346,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1755,Z5714,Z1755,Z1755⟩,⟨Z2836,Z6500,Z2836,Z2836⟩,⟨(R (R (R Z4775 u43 43) u76 76) u107 107),Z7561,(R (R (R Z4775 u43 43) u76 76) u107 107),(R (R (R Z4775 u43 43) u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4813 u76 76),(R Z7641 u116 116),(R u1 Z12 1)⟩,⟨(R u84 Z892 84),(R (R Z5373 u43 43) u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5758 u43 43) u107 107),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R Z6564 u28 28) u116 116),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z285,(R Z4935 u124 124),Z285,Z285⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5456 u91 91),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z2058 104),(R Z5859 u117 117),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R Z3258 u128 128),(R Z6791 u116 116),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z440,(R Z5045 u124 124),Z440,Z440⟩,⟨(R u57 Z1239 57),(R Z5547 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173),Z6086,(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173)⟩,⟨Z3641,Z6910,Z3641,Z3641⟩⟩,⟨⟨Z705,(R (R (R Z5281 u43 43) u107 107) u117 117),Z705,Z705⟩,⟨Z1606,(R Z5662 u100 100),Z1606,Z1606⟩,⟨Z2633,Z6356,Z2633,Z2633⟩,⟨(R (R Z4554 u43 43) u107 107),(R Z7249 u28 28),(R (R Z4554 u43 43) u107 107),(R (R Z4554 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4843 u76 76) u100 100),(R (R Z7739 u28 28) u116 116),(R u65 Z33 65)⟩,⟨(R Z938 u20 20),Z5397,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1883,Z5782,Z1883,Z1883⟩,⟨(R u121 Z2949 121),Z6638,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4956 u91 91),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z5476 u43 43) u91 91) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2102 57),Z5960,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3359,(R Z6827 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R Z488 u76 76),(R Z5204 u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5579 u124 124),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2443,Z6134,Z2443,Z2443⟩,⟨Z3795,(R Z7014 u116 116),Z3795,Z3795⟩⟩,⟨⟨(R u71 Z751 71),(R Z5305 u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1663 1),(R (R (R Z5679 u43 43) u100 100) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2671,Z6408,Z2671,Z2671⟩,⟨Z4662,Z7425,Z4662,Z4662⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R (R Z4872 u43 43) u76 76) u107 107) u117 117),(R (R Z7768 u28 28) u116 116),(R u65 Z66 65)⟩,⟨(R u84 Z1008 84),(R Z5418 u91 91),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1924,(R (R Z5806 u43 43) u107 107),Z1924,Z1924⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6717,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4989 u124 124),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z1171 71),(R Z5496 u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2166,Z5998,Z2166,Z2166⟩,⟨Z3424,Z6860,Z3424,Z3424⟩⟩,⟨⟨Z551,(R Z5235 u100 100),Z551,Z551⟩,⟨Z1447,Z5610,Z1447,Z1447⟩,⟨(R u104 Z2498 104),Z6188,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R (R Z4042 u76 76) u124 124),Z7084,(R (R Z4042 u76 76) u124 124),(R (R Z4042 u76 76) u124 124)⟩⟩,⟨⟨Z788,(R Z5322 u91 91),Z788,Z788⟩,⟨Z1720,(R (R Z5700 u100 100) u124 124),Z1720,Z1720⟩,⟨(R u126 Z2812 126),Z6460,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R Z4741 u76 76),(R Z7472 u116 116),(R Z4741 u76 76),(R Z4741 u76 76)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4898 u76 76) u117 117),(R Z7817 u116 116),(R Z162 u20 20)⟩,⟨Z1044,(R Z5438 u91 91),Z1044,Z1044⟩,⟨(R u7 Z1990 7),(R (R Z5833 u117 117) u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z6750,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z5016,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1212,Z5515,Z1212,Z1212⟩,⟨Z2260,Z6044,Z2260,Z2260⟩,⟨Z3505,Z6888,Z3505,Z3505⟩⟩,⟨⟨(R u77 (R Z646 u69 69) 77),(R Z5257 u100 100),(R u77 (R Z646 u69 69) 77),(R u77 (R Z646 u69 69) 77)⟩,⟨Z1566,(R Z5643 u117 117),Z1566,Z1566⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6300,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨(R Z4367 u91 91),(R Z7172 u116 116),(R Z4367 u91 91),(R Z4367 u91 91)⟩⟩,⟨⟨(R u65 Z843 65),(R Z5353 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1759 u100 100),(R (R Z5724 u43 43) u107 107),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2848,Z6512,Z2848,Z2848⟩,⟨(R Z4783 u76 76),Z7587,(R Z4783 u76 76),(R Z4783 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4824 u76 76) u124 124),Z7652,(R u1 Z16 1)⟩,⟨(R u84 Z901 84),(R Z5380 u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1821,(R Z5764 u117 117),Z1821,Z1821⟩,⟨(R u104 Z2907 104),Z6580,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨Z290,Z4941,Z290,Z290⟩,⟨Z1106,(R Z5463 u91 91),Z1106,Z1106⟩,⟨(R u104 Z2071 104),(R Z5863 u117 117),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3318,Z6802,Z3318,Z3318⟩⟩,⟨⟨Z456,(R (R Z5052 u117 117) u124 124),Z456,Z456⟩,⟨(R u57 Z1254 57),(R (R Z5552 u43 43) u107 107),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2342 u110 110),Z6100,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3647,Z6942,Z3647,Z3647⟩⟩,⟨⟨(R u7 Z722 7),(R Z5290 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z5667 u100 100),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2657,Z6368,Z2657,Z2657⟩,⟨(R Z4582 u124 124),Z7265,(R Z4582 u124 124),(R Z4582 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4848 u76 76) u100 100),(R (R Z7746 u28 28) u116 116),(R u1 Z37 1)⟩,⟨Z943,Z5402,Z943,Z943⟩,⟨Z1894,(R Z5786 u124 124),Z1894,Z1894⟩,⟨(R u121 Z2953 121),Z6650,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4964 u91 91) u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5480 u43 43) u91 91) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2126 121),Z5972,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3376,(R Z6839 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R Z492 u76 76),(R Z5211 u91 91),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R Z1336 u94 94),(R Z5583 u117 117),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2451,Z6144,Z2451,Z2451⟩,⟨Z3824,Z7042,Z3824,Z3824⟩⟩,⟨⟨Z770,(R Z5309 u117 117),Z770,Z770⟩,⟨(R u65 Z1692 65),(R (R Z5683 u100 100) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2678,Z6418,Z2678,Z2678⟩,⟨(R Z4686 u124 124),(R Z7444 u28 28),(R Z4686 u124 124),(R Z4686 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4883 u76 76),(R Z7780 u116 116),(R u65 Z70 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5423 u91 91),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R Z5810 u43 43) u107 107),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z3019 57),(R Z6729 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4993 u43 43) u100 100) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1182,(R Z5500 u91 91),Z1182,Z1182⟩,⟨(R Z2185 u110 110),Z6008,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3430,Z6866,Z3430,Z3430⟩⟩,⟨⟨Z559,Z5240,Z559,Z559⟩,⟨(R (R (R (R Z1471 u13 13) u30 30) u61 61) u157 157),(R (R Z5622 u43 43) u107 107),(R (R (R (R Z1471 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1471 u13 13) u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2512 57),Z6200,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z4098,Z7124,Z4098,Z4098⟩⟩,⟨⟨Z800,(R Z5326 u91 91),Z800,Z800⟩,⟨Z1729,(R (R Z5704 u100 100) u117 117),Z1729,Z1729⟩,⟨(R u126 Z2818 126),Z6468,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R (R Z4747 u76 76) u117 117),(R Z7491 u28 28),(R (R Z4747 u76 76) u117 117),(R (R Z4747 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4903 u76 76) u124 124),(R Z7830 u116 116),(R Z166 u20 20)⟩,⟨Z1054,(R (R Z5444 u91 91) u100 100),Z1054,Z1054⟩,⟨(R u7 Z1996 7),(R Z5841 u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3197 126),Z6755,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z5022 u43 43) u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u84 Z1219 84),Z5520,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2265 u43 43),Z6052,(R Z2265 u43 43),(R Z2265 u43 43)⟩,⟨Z3521,Z6892,Z3521,Z3521⟩⟩,⟨⟨(R u77 (R Z651 u69 69) 77),(R Z5266 u124 124),(R u77 (R Z651 u69 69) 77),(R u77 (R Z651 u69 69) 77)⟩,⟨Z1582,(R Z5647 u117 117),Z1582,Z1582⟩,⟨Z2605,Z6316,Z2605,Z2605⟩,⟨(R Z4407 u117 117),Z7198,(R Z4407 u117 117),(R Z4407 u117 117)⟩⟩,⟨⟨(R u65 Z851 65),(R Z5357 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1763,(R Z5739 u117 117),Z1763,Z1763⟩,⟨Z2859,(R Z6528 u116 116),Z2859,Z2859⟩,⟨(R Z4792 u76 76),(R Z7591 u28 28),(R Z4792 u76 76),(R Z4792 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4832 u76 76),(R Z7693 u28 28),(R u65 Z21 65)⟩,⟨(R u84 Z905 84),(R (R (R Z5386 u43 43) u107 107) u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1828,(R Z5772 u124 124),Z1828,Z1828⟩,⟨(R (R Z2926 u116 116) u128 128),Z6600,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R Z295 u69 69),Z4947,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1118,(R Z5467 u91 91),Z1118,Z1118⟩,⟨(R u104 (R Z2078 u100 100) 104),(R Z5868 u124 124),(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,⟨Z3324,(R Z6808 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z472,(R Z5193 u91 91),Z472,Z472⟩,⟨(R u121 Z1279 121),(R Z5568 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2424 u43 43),Z6116,(R Z2424 u43 43),(R Z2424 u43 43)⟩,⟨Z3663,Z6973,Z3663,Z3663⟩⟩,⟨⟨(R u71 Z736 71),(R Z5296 u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1640,(R Z5671 u100 100),Z1640,Z1640⟩,⟨(R Z2661 u116 116),Z6376,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨(R (R Z4602 u43 43) u107 107),Z7275,(R (R Z4602 u43 43) u107 107),(R (R Z4602 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4859 u43 43) u76 76) u107 107),(R (R Z7752 u28 28) u116 116),(R u1 Z41 1)⟩,⟨(R Z969 u91 91),Z5407,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1899,(R (R (R Z5794 u43 43) u107 107) u124 124),Z1899,Z1899⟩,⟨(R u121 Z2957 121),Z6672,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4975 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),(R Z5487 u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2140,Z5980,Z2140,Z2140⟩,⟨Z3385,(R (R Z6846 u28 28) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R Z519 u43 43),(R Z5215 u91 91),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1340 u94 94),(R (R (R Z5589 u43 43) u100 100) u107 107),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2461,Z6160,Z2461,Z2461⟩,⟨Z3868,Z7050,Z3868,Z3868⟩⟩,⟨⟨Z777,(R Z5313 u91 91),Z777,Z777⟩,⟨(R u65 Z1700 65),(R (R Z5691 u100 100) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2690 u20 20),Z6440,(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨(R Z4702 u124 124),(R Z7450 u28 28),(R Z4702 u124 124),(R Z4702 u124 124)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4887 u76 76) u124 124),(R Z7792 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5427 u91 91) u117 117),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u104 Z1954 104),Z5817,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 Z3031 57),Z6736,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5000 u100 100) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1198,(R (R (R Z5504 u91 91) u117 117) u124 124),Z1198,Z1198⟩,⟨Z2242,(R Z6022 u116 116),Z2242,Z2242⟩,⟨Z3472,Z6878,Z3472,Z3472⟩⟩,⟨⟨(R u77 Z628 77),(R Z5248 u100 100),(R u77 Z628 77),(R u77 Z628 77)⟩,⟨(R u77 Z1487 77),Z5633,(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R u121 Z2541 121),Z6208,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨(R Z4266 u100 100),Z7145,(R Z4266 u100 100),(R Z4266 u100 100)⟩⟩,⟨⟨(R Z807 u76 76),(R Z5338 u124 124),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1736,(R (R Z5708 u43 43) u107 107),Z1736,Z1736⟩,⟨Z2827,(R Z6488 u116 116),Z2827,Z2827⟩,⟨(R Z4768 u76 76),(R Z7520 u116 116),(R Z4768 u76 76),(R Z4768 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4925 u100 100),Z7850,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1073 u69 69) u117 117),(R (R Z5448 u91 91) u100 100),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5850 u124 124),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3230,Z6760,Z3230,Z3230⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z5036,(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1223,(R Z5526 u100 100),Z1223,Z1223⟩,⟨(R (R (R (R Z2292 u76 76) u100 100) u107 107) u124 124),Z6060,(R (R (R (R Z2292 u76 76) u100 100) u107 107) u124 124),(R (R (R (R Z2292 u76 76) u100 100) u107 107) u124 124)⟩,⟨Z3547,Z6897,Z3547,Z3547⟩⟩,⟨⟨(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142),Z5271,(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142)⟩,⟨Z1594,Z5651,Z1594,Z1594⟩,⟨Z2611,Z6328,Z2611,Z2611⟩,⟨(R Z4473 u100 100),Z7211,(R Z4473 u100 100),(R Z4473 u100 100)⟩⟩,⟨⟨Z859,(R Z5362 u100 100),Z859,Z859⟩,⟨(R Z1787 u43 43),(R (R Z5748 u117 117) u124 124),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2872 u117 117),(R Z6542 u28 28),(R Z2872 u117 117),(R Z2872 u117 117)⟩,⟨(R (R Z4799 u76 76) u91 91),(R Z7596 u28 28),(R (R Z4799 u76 76) u91 91),(R (R Z4799 u76 76) u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4808 u76 76) u91 91),Z7627,(R u1 Z6 1)⟩,⟨(R Z885 u20 20),(R Z5369 u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1803,(R (R Z5754 u43 43) u107 107),Z1803,Z1803⟩,⟨(R Z2877 u117 117),(R Z6556 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨Z269,Z4932,Z269,Z269⟩,⟨Z1079,(R (R Z5453 u91 91) u100 100),Z1079,Z1079⟩,⟨(R u71 Z2021 71),Z5856,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3255,Z6785,Z3255,Z3255⟩⟩,⟨⟨(R u65 Z428 65),Z5041,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1228,(R (R Z5542 u43 43) u107 107),Z1228,Z1228⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6074,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3613,Z6903,Z3613,Z3613⟩⟩,⟨⟨(R u77 Z683 77),(R (R Z5277 u43 43) u107 107),(R u77 Z683 77),(R u77 Z683 77)⟩,⟨Z1603,(R Z5658 u100 100),Z1603,Z1603⟩,⟨Z2623,Z6348,Z2623,Z2623⟩,⟨(R (R Z4498 u100 100) u117 117),Z7241,(R (R Z4498 u100 100) u117 117),(R (R Z4498 u100 100) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4837 u76 76),(R Z7732 u116 116),(R u65 Z27 65)⟩,⟨Z915,(R Z5393 u117 117),Z915,Z915⟩,⟨Z1871,(R Z5779 u117 117),Z1871,Z1871⟩,⟨(R u57 Z2946 57),(R Z6622 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4953 u91 91),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1127 u94 94),(R (R (R Z5473 u43 43) u91 91) u107 107),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2083,Z5954,Z2083,Z2083⟩,⟨Z3353,Z6818,Z3353,Z3353⟩⟩,⟨⟨Z485,Z5200,Z485,Z485⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5576,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2435,Z6128,Z2435,Z2435⟩,⟨Z3754,(R Z6997 u28 28),Z3754,Z3754⟩⟩,⟨⟨(R u77 (R u71 Z746 71) 77),Z5302,(R u77 (R u71 Z746 71) 77),(R u77 (R u71 Z746 71) 77)⟩,⟨(R Z1657 u128 128),(R (R (R (R Z5676 u43 43) u100 100) u107 107) u117 117),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2667,(R Z6396 u116 116),Z2667,Z2667⟩,⟨(R (R (R Z4615 u43 43) u107 107) u124 124),Z7404,(R (R (R Z4615 u43 43) u107 107) u124 124),(R (R (R Z4615 u43 43) u107 107) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4867 u76 76),(R Z7763 u28 28),(R u65 Z63 65)⟩,⟨(R u84 Z1002 84),(R Z5414 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1921 u69 69) u117 117),(R (R (R Z5803 u43 43) u107 107) u117 117),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u121 Z2962 121),(R Z6710 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4986,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1165 71),(R Z5493 u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z5992 u28 28),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3413,(R Z6854 u116 116),Z3413,Z3413⟩⟩,⟨⟨Z547,Z5222,Z547,Z547⟩,⟨(R (R Z1365 u28 28) u155 155),Z5598,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R u104 Z2485 104),Z6176,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨(R Z4026 u76 76),Z7078,(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩,⟨⟨Z783,(R Z5319 u91 91),Z783,Z783⟩,⟨Z1712,(R Z5697 u100 100),Z1712,Z1712⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6450,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨(R (R Z4736 u76 76) u91 91),Z7464,(R (R Z4736 u76 76) u91 91),(R (R Z4736 u76 76) u91 91)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4893 u76 76),(R Z7801 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1030,(R Z5433 u91 91),Z1030,Z1030⟩,⟨(R u104 Z1966 104),(R Z5826 u124 124),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z6745,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z366 71),(R Z5010 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1207 u20 20),(R Z5509 u100 100),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2257,Z6032,Z2257,Z2257⟩,⟨Z3500,Z6884,Z3500,Z3500⟩⟩,⟨⟨(R u77 Z637 77),(R Z5253 u100 100),(R u77 Z637 77),(R u77 Z637 77)⟩,⟨Z1557,(R Z5639 u117 117),Z1557,Z1557⟩,⟨Z2560,(R Z6228 u116 116),Z2560,Z2560⟩,⟨(R Z4319 u91 91),(R Z7156 u116 116),(R Z4319 u91 91),(R Z4319 u91 91)⟩⟩,⟨⟨(R u1 Z817 1),Z5347,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1756,(R Z5715 u124 124),Z1756,Z1756⟩,⟨Z2839,Z6504,Z2839,Z2839⟩,⟨(R Z4777 u76 76),(R Z7566 u116 116),(R Z4777 u76 76),(R Z4777 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4814 u76 76) u100 100),(R Z7648 u28 28),(R u1 Z13 1)⟩,⟨(R u84 Z894 84),Z5375,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R (R Z5759 u43 43) u107 107) u124 124),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z6566 u28 28),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z287,Z4936,Z287,Z287⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5458 u91 91),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z2059 104),(R Z5860 u124 124),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R Z3259 u128 128),Z6794,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z446,Z5046,Z446,Z446⟩,⟨(R u57 Z1242 57),Z5548,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u77 Z2334 77),Z6092,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3642,(R Z6936 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5283 u43 43) u107 107) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1614,(R (R (R Z5663 u43 43) u100 100) u107 107),Z1614,Z1614⟩,⟨Z2652,Z6358,Z2652,Z2652⟩,⟨Z4566,(R Z7253 u28 28),Z4566,Z4566⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4844 u76 76) u100 100),(R Z7740 u28 28),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z940 u20 20),Z5398,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1885,(R Z5783 u117 117),Z1885,Z1885⟩,⟨(R u121 Z2950 121),Z6644,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4960 u91 91),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1135 7),(R (R (R (R Z5477 u43 43) u91 91) u107 107) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2115 121),Z5962,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3372,Z6832,Z3372,Z3372⟩⟩,⟨⟨(R Z489 u76 76),(R Z5206 u124 124),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1317,Z5580,Z1317,Z1317⟩,⟨(R Z2448 u107 107),Z6136,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3799,(R Z7020 u116 116),Z3799,Z3799⟩⟩,⟨⟨Z758,Z5306,Z758,Z758⟩,⟨(R u1 Z1666 1),(R Z5680 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2672,(R Z6410 u28 28),Z2672,Z2672⟩,⟨(R Z4666 u124 124),Z7427,(R Z4666 u124 124),(R Z4666 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4873 u43 43) u76 76) u107 107),Z7769,(R u65 Z67 65)⟩,⟨(R u84 Z1010 84),(R (R Z5419 u91 91) u100 100),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1931,(R (R (R Z5807 u43 43) u107 107) u117 117),Z1931,Z1931⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6719,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z334,Z4990,Z334,Z334⟩,⟨(R u71 Z1172 71),(R (R Z5497 u91 91) u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2171,Z6002,Z2171,Z2171⟩,⟨Z3425,(R Z6861 u116 116),Z3425,Z3425⟩⟩,⟨⟨Z553,Z5237,Z553,Z553⟩,⟨Z1458,(R Z5615 u124 124),Z1458,Z1458⟩,⟨(R (R Z2503 u110 110) u128 128),Z6192,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z4058,(R Z7097 u28 28),Z4058,Z4058⟩⟩,⟨⟨Z794,(R (R Z5323 u91 91) u117 117),Z794,Z794⟩,⟨Z1723,(R Z5701 u100 100),Z1723,Z1723⟩,⟨(R u126 Z2813 126),Z6462,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R (R (R Z4742 u43 43) u76 76) u107 107),Z7483,(R (R (R Z4742 u43 43) u76 76) u107 107),(R (R (R Z4742 u43 43) u76 76) u107 107)⟩⟩⟩,⟨⟨⟨Z163,(R (R (R Z4899 u76 76) u117 117) u124 124),(R Z7821 u116 116),Z163⟩,⟨Z1046,(R (R Z5439 u91 91) u117 117),Z1046,Z1046⟩,⟨(R u7 Z1992 7),(R Z5834 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6752,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z5017 u117 117),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u84 Z1213 84),Z5516,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2261,Z6046,Z2261,Z2261⟩,⟨Z3506,Z6889,Z3506,Z3506⟩⟩,⟨⟨(R u77 (R Z647 u69 69) 77),Z5258,(R u77 (R Z647 u69 69) 77),(R u77 (R Z647 u69 69) 77)⟩,⟨Z1574,Z5644,Z1574,Z1574⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6304,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z4371,(R Z7192 u28 28),Z4371,Z4371⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5354 u43 43) u100 100) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1760 u100 100),Z5733,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2856,Z6518,Z2856,Z2856⟩,⟨(R (R Z4784 u76 76) u91 91),(R Z7588 u28 28),(R (R Z4784 u76 76) u91 91),(R (R Z4784 u76 76) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4825 u76 76),Z7656,(R u1 Z17 1)⟩,⟨(R u84 Z902 84),Z5381,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1822,(R Z5766 u124 124),Z1822,Z1822⟩,⟨Z2908,Z6588,Z2908,Z2908⟩⟩,⟨⟨Z292,Z4942,Z292,Z292⟩,⟨Z1108,(R (R (R Z5464 u43 43) u91 91) u107 107),Z1108,Z1108⟩,⟨(R u104 Z2072 104),(R (R Z5864 u117 117) u124 124),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3319,(R Z6804 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z459,(R Z5053 u117 117),Z459,Z459⟩,⟨(R u121 Z1268 121),(R (R (R Z5557 u43 43) u107 107) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2401,Z6104,Z2401,Z2401⟩,⟨Z3649,Z6955,Z3649,Z3649⟩⟩,⟨⟨(R u7 Z723 7),Z5291,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z5668 u100 100) u117 117),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2658,Z6370,Z2658,Z2658⟩,⟨Z4586,Z7269,Z4586,Z4586⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4850 u43 43) u76 76) u107 107),(R Z7748 u28 28),(R u1 Z38 1)⟩,⟨(R u84 Z944 84),Z5403,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1895,Z5787,Z1895,Z1895⟩,⟨(R u121 Z2954 121),Z6652,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4965 u91 91),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1143 7),(R (R Z5484 u91 91) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2128 121),Z5974,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3378,(R Z6840 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z514,(R Z5212 u91 91),Z514,Z514⟩,⟨(R Z1337 u94 94),(R Z5584 u124 124),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2452 u107 107),Z6148,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3825,(R Z7043 u28 28),Z3825,Z3825⟩⟩,⟨⟨Z771,(R Z5310 u124 124),Z771,Z771⟩,⟨(R u65 Z1694 65),(R Z5684 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2680,Z6422,Z2680,Z2680⟩,⟨Z4690,(R Z7445 u28 28),Z4690,Z4690⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4884 u76 76),Z7783,(R u65 Z71 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5424 u91 91),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z5812 u43 43) u107 107) u117 117) u124 124),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u57 Z3020 57),Z6731,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4994 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1184,(R (R Z5501 u91 91) u124 124),Z1184,Z1184⟩,⟨Z2186,Z6014,Z2186,Z2186⟩,⟨Z3469,(R Z6867 u116 116),Z3469,Z3469⟩⟩,⟨⟨Z561,(R Z5243 u117 117),Z561,Z561⟩,⟨(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157),(R (R (R Z5623 u43 43) u107 107) u124 124),(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2515 57),Z6202,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨(R Z4106 u117 117),(R Z7128 u28 28),(R Z4106 u117 117),(R Z4106 u117 117)⟩⟩,⟨⟨Z804,(R (R Z5331 u43 43) u107 107),Z804,Z804⟩,⟨Z1732,(R (R Z5705 u100 100) u124 124),Z1732,Z1732⟩,⟨(R Z2821 u117 117),Z6472,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨(R Z4748 u76 76),Z7508,(R Z4748 u76 76),(R Z4748 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4921,(R Z7832 u116 116),(R (R Z189 u76 76) u100 100)⟩,⟨Z1060,(R (R (R (R Z5445 u43 43) u91 91) u100 100) u107 107),Z1060,Z1060⟩,⟨(R u7 Z1997 7),(R Z5845 u124 124),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3204 126),Z6756,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z5023 u43 43) u107 107),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u84 Z1220 84),(R Z5522 u100 100),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R (R Z2289 u100 100) u107 107) u124 124),Z6054,(R (R (R Z2289 u100 100) u107 107) u124 124),(R (R (R Z2289 u100 100) u107 107) u124 124)⟩,⟨Z3524,Z6893,Z3524,Z3524⟩⟩,⟨⟨Z652,Z5267,Z652,Z652⟩,⟨Z1583,(R (R Z5648 u117 117) u124 124),Z1583,Z1583⟩,⟨(R Z2607 u116 116),Z6318,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨(R Z4453 u117 117),(R Z7200 u116 116),(R Z4453 u117 117),(R Z4453 u117 117)⟩⟩,⟨⟨(R u65 Z853 65),(R Z5358 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1764 u100 100),(R Z5741 u124 124),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2860,Z6532,Z2860,Z2860⟩,⟨(R Z4793 u76 76),(R Z7593 u28 28),(R Z4793 u76 76),(R Z4793 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4833 u76 76),(R Z7696 u28 28),(R u65 Z22 65)⟩,⟨(R u84 Z906 84),(R (R Z5387 u43 43) u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1832,Z5774,Z1832,Z1832⟩,⟨(R u57 Z2939 57),Z6602,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z296 u69 69),(R Z4948 u117 117),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1121,(R Z5468 u91 91),Z1121,Z1121⟩,⟨(R u104 (R Z2079 u100 100) 104),(R (R Z5869 u117 117) u124 124),(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨Z3325,Z6810,Z3325,Z3325⟩⟩,⟨⟨Z473,(R Z5196 u100 100),Z473,Z473⟩,⟨(R u121 Z1280 121),(R Z5570 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2425,Z6118,Z2425,Z2425⟩,⟨Z3665,Z6978,Z3665,Z3665⟩⟩,⟨⟨(R u71 Z739 71),Z5298,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1649,(R (R (R Z5672 u43 43) u100 100) u107 107),Z1649,Z1649⟩,⟨(R Z2662 u116 116),Z6380,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨(R (R Z4603 u43 43) u107 107),(R Z7276 u116 116),(R (R Z4603 u43 43) u107 107),(R (R Z4603 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4862 u76 76),(R Z7753 u28 28),(R u1 Z42 1)⟩,⟨(R u84 Z997 84),(R Z5408 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1902,(R (R Z5796 u43 43) u107 107),Z1902,Z1902⟩,⟨(R u121 Z2958 121),(R Z6694 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4978,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),(R Z5488 u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2145,Z5982,Z2145,Z2145⟩,⟨Z3386,(R Z6847 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z5216 u91 91),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1355,(R Z5591 u100 100),Z1355,Z1355⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R Z6162 u116 116),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,⟨(R Z3974 u76 76),(R Z7051 u116 116),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩,⟨⟨Z778,(R (R Z5315 u91 91) u100 100),Z778,Z778⟩,⟨(R u65 Z1701 65),(R Z5693 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2735,(R Z6442 u116 116),Z2735,Z2735⟩,⟨(R Z4710 u117 117),(R (R Z7451 u28 28) u116 116),(R Z4710 u117 117),(R Z4710 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4888 u76 76),Z7793,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,(R (R Z5429 u91 91) u124 124),Z1023,Z1023⟩,⟨Z1956,(R Z5819 u117 117),Z1956,Z1956⟩,⟨(R u57 Z3033 57),Z6737,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z5001 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1202,(R (R Z5505 u91 91) u117 117),Z1202,Z1202⟩,⟨Z2253,(R Z6024 u116 116),Z2253,Z2253⟩,⟨Z3473,(R Z6879 u116 116),Z3473,Z3473⟩⟩,⟨⟨(R u77 Z629 77),(R (R (R Z5249 u43 43) u100 100) u107 107),(R u77 Z629 77),(R u77 Z629 77)⟩,⟨(R u77 Z1490 77),(R Z5634 u117 117),(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨(R u121 Z2542 121),Z6212,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z4274,Z7148,Z4274,Z4274⟩⟩,⟨⟨(R Z809 u76 76),Z5342,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1743,Z5711,Z1743,Z1743⟩,⟨Z2828,Z6492,Z2828,Z2828⟩,⟨(R (R Z4769 u76 76) u91 91),(R (R Z7529 u28 28) u116 116),(R (R Z4769 u76 76) u91 91),(R (R Z4769 u76 76) u91 91)⟩⟩⟩,⟨⟨⟨Z247,Z4926,(R Z7851 u116 116),Z247⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R Z5449 u91 91) u100 100),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5852 u124 124),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3231,Z6761,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z421 65),Z5037,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1224,(R Z5529 u100 100),Z1224,Z1224⟩,⟨(R (R (R (R Z2293 u76 76) u100 100) u107 107) u124 124),(R Z6062 u28 28),(R (R (R (R Z2293 u76 76) u100 100) u107 107) u124 124),(R (R (R (R Z2293 u76 76) u100 100) u107 107) u124 124)⟩,⟨Z3548,Z6898,Z3548,Z3548⟩⟩,⟨⟨(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142),Z5272,(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142)⟩,⟨Z1595,(R Z5652 u124 124),Z1595,Z1595⟩,⟨(R Z2612 u116 116),Z6336,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨(R Z4474 u100 100),(R Z7217 u28 28),(R Z4474 u100 100),(R Z4474 u100 100)⟩⟩,⟨⟨Z864,Z5363,Z864,Z864⟩,⟨Z1788,(R Z5749 u117 117),Z1788,Z1788⟩,⟨(R Z2873 u117 117),(R Z6544 u28 28),(R Z2873 u117 117),(R Z2873 u117 117)⟩,⟨(R (R Z4800 u76 76) u91 91),(R Z7610 u116 116),(R (R Z4800 u76 76) u91 91),(R (R Z4800 u76 76) u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4811 u76 76) u91 91) u124 124),(R Z7632 u116 116),(R u1 Z7 1)⟩,⟨(R Z887 u20 20),(R Z5371 u124 124),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5755 u43 43) u107 107),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2878,(R Z6560 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z270,(R Z4933 u117 117),Z270,Z270⟩,⟨Z1082,(R Z5454 u91 91),Z1082,Z1082⟩,⟨(R u71 Z2022 71),(R Z5857 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3256,Z6786,Z3256,Z3256⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),Z5042,(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1232,Z5544,Z1232,Z1232⟩,⟨(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173),Z6076,(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173)⟩,⟨Z3633,Z6905,Z3633,Z3633⟩⟩,⟨⟨Z689,(R (R Z5278 u43 43) u107 107),Z689,Z689⟩,⟨(R Z1604 u91 91),(R Z5660 u100 100),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2629,Z6352,Z2629,Z2629⟩,⟨(R (R Z4506 u100 100) u124 124),Z7244,(R (R Z4506 u100 100) u124 124),(R (R Z4506 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4839 u76 76) u100 100),(R Z7735 u28 28),(R u65 Z31 65)⟩,⟨Z917,(R Z5395 u124 124),Z917,Z917⟩,⟨Z1874,Z5780,Z1874,Z1874⟩,⟨(R u57 Z2947 57),Z6628,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4954 u91 91) u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1128 u94 94),(R (R (R Z5474 u43 43) u91 91) u107 107),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2089 57),Z5956,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3355,Z6822,Z3355,Z3355⟩⟩,⟨⟨Z486,Z5202,Z486,Z486⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5577 u117 117),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2437,(R Z6130 u28 28),Z2437,Z2437⟩,⟨Z3756,(R Z7000 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u71 Z748 71),(R Z5303 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R (R Z5677 u43 43) u100 100) u107 107),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2668,Z6400,Z2668,Z2668⟩,⟨Z4654,(R Z7413 u28 28),Z4654,Z4654⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4869 u43 43) u76 76) u107 107),(R (R Z7764 u28 28) u116 116),(R u65 Z64 65)⟩,⟨(R u84 Z1004 84),(R Z5415 u124 124),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1922 u69 69) u117 117),(R (R Z5804 u43 43) u107 107),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u121 Z2963 121),Z6713,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4987 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1167 71),(R Z5494 u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z5994,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3415,Z6856,Z3415,Z3415⟩⟩,⟨⟨Z548,(R Z5231 u117 117),Z548,Z548⟩,⟨(R u84 Z1431 84),(R Z5606 u124 124),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2487,Z6180,Z2487,Z2487⟩,⟨(R Z4030 u76 76),(R Z7080 u116 116),(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩,⟨⟨Z784,(R Z5320 u91 91),Z784,Z784⟩,⟨Z1713,(R (R Z5698 u100 100) u117 117),Z1713,Z1713⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6452,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨(R (R Z4739 u76 76) u100 100),Z7465,(R (R Z4739 u76 76) u100 100),(R (R Z4739 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4895 u76 76),(R Z7813 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1032,(R Z5435 u91 91),Z1032,Z1032⟩,⟨(R Z1975 u110 110),Z5827,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z6746 u116 116),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z5012 u43 43) u107 107),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u84 Z1209 84),Z5511,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2258,Z6034,Z2258,Z2258⟩,⟨Z3501,Z6886,Z3501,Z3501⟩⟩,⟨⟨(R u77 Z641 77),(R Z5255 u100 100),(R u77 Z641 77),(R u77 Z641 77)⟩,⟨Z1558,(R Z5641 u124 124),Z1558,Z1558⟩,⟨Z2576,Z6232,Z2576,Z2576⟩,⟨(R (R Z4322 u91 91) u100 100),(R Z7168 u116 116),(R (R Z4322 u91 91) u100 100),(R (R Z4322 u91 91) u100 100)⟩⟩,⟨⟨(R u1 Z823 1),(R Z5350 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1757,Z5716,Z1757,Z1757⟩,⟨Z2842,Z6506,Z2842,Z2842⟩,⟨(R Z4779 u76 76),(R Z7568 u28 28),(R Z4779 u76 76),(R Z4779 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4817 u43 43) u76 76) u107 107),(R (R Z7650 u28 28) u116 116),(R u1 Z14 1)⟩,⟨Z897,Z5376,Z897,Z897⟩,⟨(R Z1817 u107 107),(R (R Z5760 u43 43) u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R Z6568 u28 28),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z288,(R Z4937 u91 91),Z288,Z288⟩,⟨Z1103,(R (R Z5460 u91 91) u117 117),Z1103,Z1103⟩,⟨(R u104 Z2064 104),Z5861,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R Z3260 u128 128),Z6795,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z452,(R Z5047 u117 117),Z452,Z452⟩,⟨(R u57 Z1245 57),(R Z5549 u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u77 Z2336 77),(R Z6094 u116 116),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3644,Z6938,Z3644,Z3644⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5284 u43 43) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5665 u100 100),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2655,Z6360,Z2655,Z2655⟩,⟨Z4570,(R (R Z7255 u28 28) u116 116),Z4570,Z4570⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4846 u76 76) u100 100),(R Z7742 u28 28),Z35⟩,⟨(R Z941 u20 20),(R Z5399 u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1888,(R (R Z5784 u117 117) u124 124),Z1888,Z1888⟩,⟨(R u121 Z2951 121),(R Z6646 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4961 u91 91),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z5478 u43 43) u91 91) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2117 121),Z5964,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3373,Z6835,Z3373,Z3373⟩⟩,⟨⟨(R Z490 u76 76),(R Z5209 u91 91),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1322,(R Z5581 u117 117),Z1322,Z1322⟩,⟨(R Z2449 u107 107),Z6138,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3800,(R Z7036 u116 116),Z3800,Z3800⟩⟩,⟨⟨Z764,(R Z5307 u117 117),Z764,Z764⟩,⟨(R u1 Z1672 1),(R Z5681 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2674,(R Z6412 u28 28),Z2674,Z2674⟩,⟨Z4674,Z7437,Z4674,Z4674⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R (R Z4874 u43 43) u76 76) u107 107) u124 124),Z7772,(R u65 Z68 65)⟩,⟨(R u84 Z1013 84),(R Z5420 u91 91),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R Z5808 u43 43) u107 107),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6720,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4991 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1174 71),(R Z5498 u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2177,Z6004,Z2177,Z2177⟩,⟨Z3427,Z6863,Z3427,Z3427⟩⟩,⟨⟨Z555,(R (R Z5238 u43 43) u107 107),Z555,Z555⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5616,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2507,(R Z6194 u28 28),Z2507,Z2507⟩,⟨(R Z4062 u91 91),Z7107,(R Z4062 u91 91),(R Z4062 u91 91)⟩⟩,⟨⟨Z798,(R Z5324 u91 91),Z798,Z798⟩,⟨Z1724,(R (R Z5702 u100 100) u117 117),Z1724,Z1724⟩,⟨(R u126 Z2815 126),Z6464,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z4745 u76 76),(R Z7484 u116 116),(R Z4745 u76 76),(R Z4745 u76 76)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4900 u76 76) u117 117),Z7822,(R Z164 u20 20)⟩,⟨Z1049,(R (R Z5441 u91 91) u124 124),Z1049,Z1049⟩,⟨(R u7 Z1993 7),(R Z5837 u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6753,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z387,(R Z5019 u124 124),Z387,Z387⟩,⟨(R u84 Z1215 84),(R Z5517 u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2262,Z6048,Z2262,Z2262⟩,⟨Z3517,Z6890,Z3517,Z3517⟩⟩,⟨⟨(R u77 (R Z649 u69 69) 77),Z5262,(R u77 (R Z649 u69 69) 77),(R u77 (R Z649 u69 69) 77)⟩,⟨Z1579,(R Z5645 u124 124),Z1579,Z1579⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z6308,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨(R Z4405 u117 117),Z7194,(R Z4405 u117 117),(R Z4405 u117 117)⟩⟩,⟨⟨(R u65 Z847 65),(R Z5355 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1761 u100 100),(R Z5736 u124 124),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2857,Z6524,Z2857,Z2857⟩,⟨(R (R Z4787 u76 76) u100 100),(R Z7589 u28 28),(R (R Z4787 u76 76) u100 100),(R (R Z4787 u76 76) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4829 u43 43) u76 76) u107 107),(R Z7658 u116 116),(R u1 Z18 1)⟩,⟨(R u84 Z903 84),(R (R Z5382 u43 43) u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1826,Z5768,Z1826,Z1826⟩,⟨(R u104 Z2914 104),Z6592,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z293,Z4945,Z293,Z293⟩,⟨Z1109,(R Z5465 u91 91),Z1109,Z1109⟩,⟨(R u104 Z2076 104),(R Z5866 u124 124),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3322,Z6805,Z3322,Z3322⟩⟩,⟨⟨Z461,(R Z5054 u124 124),Z461,Z461⟩,⟨(R u121 Z1270 121),(R Z5562 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2404,Z6112,Z2404,Z2404⟩,⟨Z3651,(R Z6957 u116 116),Z3651,Z3651⟩⟩,⟨⟨(R u7 Z725 7),Z5293,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1637,(R Z5669 u100 100),Z1637,Z1637⟩,⟨Z2659,Z6372,Z2659,Z2659⟩,⟨(R (R Z4594 u43 43) u107 107),(R Z7270 u116 116),(R (R Z4594 u43 43) u107 107),(R (R Z4594 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4854 u76 76),(R Z7750 u28 28),(R u1 Z39 1)⟩,⟨(R u84 Z947 84),(R Z5404 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1897,(R Z5788 u124 124),Z1897,Z1897⟩,⟨(R u121 Z2955 121),Z6664,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4966,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1145 7),(R Z5485 u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2131 u107 107),Z5976,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3382,(R Z6841 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R Z515 u43 43),(R (R (R Z5213 u43 43) u91 91) u107 107),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1338,(R Z5586 u124 124),Z1338,Z1338⟩,⟨(R Z2453 u107 107),Z6156,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3854,Z7046,Z3854,Z3854⟩⟩,⟨⟨Z774,Z5311,Z774,Z774⟩,⟨(R u65 Z1695 65),(R (R Z5685 u100 100) u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2683,Z6424,Z2683,Z2683⟩,⟨(R Z4694 u117 117),(R Z7446 u28 28),(R Z4694 u117 117),(R Z4694 u117 117)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4885 u76 76) u117 117),(R Z7785 u116 116),Z88⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5425 u91 91),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u104 Z1951 104),(R (R (R Z5814 u43 43) u107 107) u124 124),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z3022 57),Z6733,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4995 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1196,(R Z5502 u91 91),Z1196,Z1196⟩,⟨(R Z2187 u110 110),Z6016,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3470,Z6868,Z3470,Z3470⟩⟩,⟨⟨Z564,(R Z5245 u124 124),Z564,Z564⟩,⟨Z1484,Z5631,Z1484,Z1484⟩,⟨(R u57 Z2518 57),Z6204,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨(R Z4114 u124 124),(R Z7133 u28 28),(R Z4114 u124 124),(R Z4114 u124 124)⟩⟩,⟨⟨(R Z805 u76 76),Z5334,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1734,(R Z5706 u100 100),Z1734,Z1734⟩,⟨Z2825,Z6484,Z2825,Z2825⟩,⟨(R (R Z4749 u76 76) u124 124),(R Z7510 u116 116),(R (R Z4749 u76 76) u124 124),(R (R Z4749 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4922 u91 91),Z7837,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1070 u69 69),(R (R Z5446 u91 91) u100 100),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R Z5848 u117 117) u124 124),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6757,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z5025 u43 43) u107 107) u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1221 84),(R (R (R Z5523 u43 43) u100 100) u107 107),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z6056,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3545,Z6894,Z3545,Z3545⟩⟩,⟨⟨Z663,(R (R Z5268 u43 43) u107 107),Z663,Z663⟩,⟨Z1588,(R Z5649 u117 117),Z1588,Z1588⟩,⟨(R Z2608 u116 116),Z6322,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨(R Z4462 u124 124),Z7203,(R Z4462 u124 124),(R Z4462 u124 124)⟩⟩,⟨⟨(R u65 Z854 65),(R Z5360 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1765,Z5742,Z1765,Z1765⟩,⟨Z2868,(R Z6536 u28 28),Z2868,Z2868⟩,⟨(R (R Z4797 u76 76) u124 124),(R Z7594 u28 28),(R (R Z4797 u76 76) u124 124),(R (R Z4797 u76 76) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4834 u76 76) u117 117),Z7701,(R u65 Z23 65)⟩,⟨Z908,(R (R (R Z5388 u43 43) u107 107) u124 124),Z908,Z908⟩,⟨Z1833,(R Z5775 u117 117),Z1833,Z1833⟩,⟨(R u57 Z2940 57),Z6604,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z297 u69 69),(R Z4950 u124 124),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1123 u94 94),(R (R Z5469 u91 91) u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u104 Z2080 104),(R Z5870 u117 117),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z3326,Z6811,Z3326,Z3326⟩⟩,⟨⟨Z476,Z5197,Z476,Z476⟩,⟨(R Z1282 u91 91),(R Z5573 u117 117),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2426 u43 43),Z6120,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3725,(R Z6980 u116 116),Z3725,Z3725⟩⟩,⟨⟨(R u71 Z740 71),(R Z5299 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R (R Z5673 u43 43) u100 100) u107 107),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2663 u116 116),Z6386,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨(R (R Z4610 u43 43) u107 107),Z7287,(R (R Z4610 u43 43) u107 107),(R (R Z4610 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4863 u76 76),(R Z7755 u28 28),(R u1 Z43 1)⟩,⟨(R u84 Z998 84),Z5409,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1908,(R (R (R Z5798 u43 43) u107 107) u117 117),Z1908,Z1908⟩,⟨(R u121 Z2959 121),Z6700,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4981,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1158 71),(R Z5489 u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2151,Z5984,Z2151,Z2151⟩,⟨Z3388,Z6848,Z3388,Z3388⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5218 u91 91) u117 117),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1358,(R Z5595 u100 100),Z1358,Z1358⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z6164 u116 116),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨(R (R Z4001 u76 76) u100 100),(R Z7072 u28 28),(R (R Z4001 u76 76) u100 100),(R (R Z4001 u76 76) u100 100)⟩⟩,⟨⟨Z779,(R Z5316 u91 91),Z779,Z779⟩,⟨(R u65 Z1703 65),(R (R Z5694 u100 100) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2738,(R Z6444 u116 116),Z2738,Z2738⟩,⟨(R Z4718 u117 117),Z7454,(R Z4718 u117 117),(R Z4718 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4890 u76 76) u117 117),(R Z7796 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1024,(R Z5430 u91 91),Z1024,Z1024⟩,⟨Z1957,Z5822,Z1957,Z1957⟩,⟨(R u121 Z3055 121),(R Z6738 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z363 71),Z5006,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1203 u20 20),(R (R Z5506 u91 91) u124 124),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2254,Z6026,Z2254,Z2254⟩,⟨Z3489,Z6880,Z3489,Z3489⟩⟩,⟨⟨(R u77 Z631 77),(R Z5250 u100 100),(R u77 Z631 77),(R u77 Z631 77)⟩,⟨(R Z1495 u94 94),Z5635,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u121 Z2547 121),Z6220,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨(R (R Z4278 u43 43) u107 107),(R Z7150 u116 116),(R (R Z4278 u43 43) u107 107),(R (R Z4278 u43 43) u107 107)⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z5343 u43 43) u107 107),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1744,Z5712,Z1744,Z1744⟩,⟨Z2829,(R Z6494 u28 28),Z2829,Z2829⟩,⟨(R Z4771 u76 76),Z7549,(R Z4771 u76 76),(R Z4771 u76 76)⟩⟩⟩,⟨⟨⟨Z265,Z4927,(R Z7852 u116 116),Z265⟩,⟨(R (R Z1075 u69 69) u117 117),(R (R (R Z5450 u91 91) u100 100) u117 117),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u71 Z2016 71),(R Z5853 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z6762 u116 116),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u65 Z422 65),(R Z5038 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1225 84),(R (R Z5530 u100 100) u124 124),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R Z6064 u28 28),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨Z3550,(R Z6899 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5273 u117 117),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R Z1600 u91 91),(R Z5653 u100 100),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2613,Z6340,Z2613,Z2613⟩,⟨(R (R (R Z4478 u43 43) u100 100) u107 107),Z7227,(R (R (R Z4478 u43 43) u100 100) u107 107),(R (R (R Z4478 u43 43) u100 100) u107 107)⟩⟩,⟨⟨Z869,(R (R Z5364 u43 43) u107 107),Z869,Z869⟩,⟨(R Z1789 u43 43),(R Z5750 u124 124),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2874 u117 117),(R Z6546 u28 28),(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨(R (R (R Z4801 u76 76) u91 91) u100 100),Z7612,(R (R (R Z4801 u76 76) u91 91) u100 100),(R (R (R Z4801 u76 76) u91 91) u100 100)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34972 ok34972)
