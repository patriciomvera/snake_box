import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s30440 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 864776897476165660) (lf 90117) (lf 90117)) (node (lf 10847144912193109417990) (lf 1116994970223198266) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5167939596) (lf 1130511269750145062) (lf 5167939596) (lf 5167939596)) (lf 2056379)) (node (node (lf 81000834017446539126980612) (lf 1008900880974020652) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449468971) (lf 1035953265466703944) (lf 7449468971) (lf 7449468971)) (node (lf 1777753) (lf 6493884492663606050824) (lf 1777753) (lf 1777753)) (lf 3244331)) (node (node (lf 14295474309) (lf 1035926877187407924) (lf 14295474309) (lf 14295474309)) (node (lf 34638307581975) (lf 126458467762266) (lf 34638307581975) (lf 34638307581975)) (node (lf 15504007363) (lf 972852293282758664) (lf 15504007363) (lf 15504007363)) (lf 9060565064)) (node (node (lf 2214846491) (lf 1026932871938015286) (lf 2214846491) (lf 2214846491)) (node (lf 5033746499) (lf 138001058463756) (lf 5033746499) (lf 5033746499)) (node (lf 132507192058031) (lf 1071947978162110502) (lf 132507192058031) (lf 132507192058031)) (lf 9150503878454858579992))) (node (node (node (lf 1335431) (lf 116558702215196) (lf 1335431) (lf 1335431)) (node (lf 96768164659336) (lf 9150503900445091135552) (lf 96768164659336) (lf 96768164659336)) (node (lf 7449731143) (lf 1130534359763107882) (lf 7449731143) (lf 7449731143)) (lf 3219847)) (node (node (lf 647199) (lf 116559775957036) (lf 647199) (lf 647199)) (node (lf 35737416605713) (lf 8486457149184428113996) (lf 35737416605713) (lf 35737416605713)) (node (lf 16711950553) (lf 693629114103578632) (lf 16711950553) (lf 16711950553)) (lf 3195211)) (node (node (lf 10671546515) (lf 8855392017465150701620) (lf 10671546515) (lf 10671546515)) (node (lf 34638576115755) (lf 131956428636256) (lf 34638576115755) (lf 34638576115755)) (node (lf 1892455) (lf 101165136347158) (lf 1892455) (lf 1892455)) (lf 1117019160485757030)) (node (node (lf 999903581552459926) (lf 123152416636982) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 125908377182403) (lf 1130511268676403222) (lf 125908377182403) (lf 125908377182403)) (node (lf 17248952497) (lf 122058139484230) (lf 17248952497) (lf 17248952497)) (lf 8486529178191163850776))) (node (node (node (lf 13221568645) (lf 1116978477548781596) (lf 13221568645) (lf 13221568645)) (node (lf 95669055742114) (lf 1035933474525855808) (lf 95669055742114) (lf 95669055742114)) (node (lf 123159128408208) (lf 138004682702958) (lf 123159128408208) (lf 123159128408208)) (lf 3260685)) (node (node (lf 3288473613) (lf 126455380754476) (lf 3288473613) (lf 3288473613)) (node (lf 106114751766673) (lf 8855473095452583051340) (lf 106114751766673) (lf 106114751766673)) (node (lf 1126021967331868874) (lf 6272640657369000624136) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 702645113813434392)) (node (node (lf 1269787) (lf 9150611980239078457396) (lf 1269787) (lf 1269787)) (node (lf 35738356244527) (lf 131956831289446) (lf 35738356244527) (lf 35738356244527)) (node (lf 62129454243941) (lf 82470351978518) (lf 62129454243941) (lf 62129454243941)) (lf 9150359763266782461976)) (node (node (lf 2886000675) (lf 8043645209526441345082) (lf 2886000675) (lf 2886000675)) (node (lf 57729259987013) (lf 1130514567479771162) (lf 57729259987013) (lf 57729259987013)) (node (lf 2023635) (lf 972885278631592004) (lf 2023635) (lf 2023635)) (lf 7822194192156302082076))) (node (node (node (lf 9739988966106397196292) (lf 954857684640120876) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 130303739125925) (lf 1035944469373550664) (lf 130303739125925) (lf 130303739125925)) (node (lf 48384216547396) (lf 134704670638150) (lf 48384216547396) (lf 48384216547396)) (lf 3178785)) (node (node (lf 10403111059) (lf 837768491569725492) (lf 10403111059) (lf 10403111059)) (node (lf 12148170899) (lf 9150611997831264501844) (lf 12148170899) (lf 12148170899)) (node (lf 6510329944) (lf 999900281473581064) (lf 6510329944) (lf 6510329944)) (lf 12080701492)) (node (node (lf 120409073901723) (lf 12482723894) (lf 120409073901723) (lf 120409073901723)) (node (lf 4362584112) (lf 1130511267736879112) (lf 4362584112) (lf 4362584112)) (node (lf 58830449360938) (lf 999906875724562464) (lf 58830449360938) (lf 58830449360938)) (lf 864774698452910104)) (node (node (lf 15369281699) (lf 8265096210403906191418) (lf 15369281699) (lf 15369281699)) (node (lf 99739700883462732043010058) (lf 16845176864) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7986798647) (lf 837755296490635292)))) (node (node (node (node (lf 548871) (lf 1035913683047874588) (lf 548871) (lf 548871)) (node (lf 11879637157) (lf 136351925076026) (lf 11879637157) (lf 11879637157)) (node (lf 130305886871749) (lf 1130525563401519142) (lf 130305886871749) (lf 130305886871749)) (lf 2105581)) (node (node (lf 95118293049477) (lf 1116987273641525292) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702699) (lf 15301640264) (lf 11879702699) (lf 11879702699)) (node (lf 66526426865737) (lf 5682272789415183171592) (lf 66526426865737) (lf 66526426865737)) (lf 3211569)) (node (node (lf 954848893111255172) (lf 12080185396) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 531458844581576726) (lf 9150666044325327929434) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 57731139018789) (lf 972854491231813644) (lf 57731139018789) (lf 57731139018789)) (lf 1026932874287022156)) (node (node (lf 2080595991) (lf 13690830902) (lf 2080595991) (lf 2080595991)) (node (lf 15235326147) (lf 1130514566540247052) (lf 15235326147) (lf 15235326147)) (node (lf 1080995317645164718) (lf 101166479114282) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 8486457120597125791768))) (node (node (node (lf 1597603) (lf 8486511165991677591580) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 8486457142587358347328) (lf 1400875) (lf 1400875)) (node (lf 1958095) (lf 138000521019440) (lf 1958095) (lf 1958095)) (lf 3285391)) (node (node (lf 1433745) (lf 9150566939844758159404) (lf 1433745) (lf 1433745)) (node (lf 11216124826914795126800) (lf 116561923440716) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 123709622493337) (lf 8781343808202534502408) (lf 123709622493337) (lf 123709622493337)) (lf 3277145)) (node (node (lf 48930482233367) (lf 8412697181293080428596) (lf 48930482233367) (lf 48930482233367)) (node (lf 34088820293658) (lf 9150621013826612281444) (lf 34088820293658) (lf 34088820293658)) (node (lf 57731273252903) (lf 7969759134248457289750) (lf 57731273252903) (lf 57731273252903)) (lf 16644104312)) (node (node (lf 53330676293661) (lf 125351439925302) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377182341) (lf 1130525562327777302) (lf 125908377182341) (lf 125908377182341)) (node (lf 974899) (lf 118759604682840) (lf 974899) (lf 974899)) (lf 125354526933016))) (node (node (node (lf 1351813) (lf 7084360466799689891884) (lf 1351813) (lf 1351813)) (node (lf 1417261) (lf 12885770304) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 1130522266477199422) (lf 1728595) (lf 1728595)) (lf 3244303)) (node (node (lf 9731940489) (lf 9150666019036560490540) (lf 9731940489) (lf 9731940489)) (node (lf 16174817457) (lf 131955086458956) (lf 16174817457) (lf 16174817457)) (node (lf 1826911) (lf 747672311913824264) (lf 1826911) (lf 1826911)) (lf 1035911486239457304)) (node (node (lf 50031738724379) (lf 126455917625396) (lf 50031738724379) (lf 50031738724379)) (node (lf 11732417495893667069982) (lf 16643981418) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 62129454243913) (lf 972862187813519386) (lf 62129454243913) (lf 62129454243913)) (lf 98966247473176)) (node (node (lf 12013838499) (lf 954865381221662778) (lf 12013838499) (lf 12013838499)) (node (lf 57729259986953) (lf 1130534358689366042) (lf 57729259986953) (lf 57729259986953)) (node (lf 2056371) (lf 118754235842630) (lf 2056371) (lf 2056371)) (lf 8855211860285916020764))) (node (node (node (lf 10268844169) (lf 1080958476085542956) (lf 10268844169) (lf 10268844169)) (node (lf 792728653582860428) (lf 14227767368) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14564368595) (lf 16845176902) (lf 14564368595) (lf 14564368595)) (lf 3293473)) (node (node (lf 10537345171) (lf 837768493851426868) (lf 10537345171) (lf 10537345171)) (node (lf 1482805) (lf 126458065109076) (lf 1482805) (lf 1482805)) (node (lf 15101321433) (lf 855758702970912776) (lf 15101321433) (lf 15101321433)) (lf 123154362794038)) (node (node (lf 981886983952629915) (lf 112155286896694) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 106115691389105) (lf 1103500665089097736) (lf 106115691389105) (lf 106115691389105)) (node (lf 15906676941) (lf 7969759141945038684196) (lf 15906676941) (lf 15906676941)) (lf 954846689523990552)) (node (node (lf 11611185285) (lf 116560715481146) (lf 11611185285) (lf 11611185285)) (node (lf 113813212455107) (lf 1130500274499485732) (lf 113813212455107) (lf 113813212455107)) (lf 2039929) (lf 1035913683047727132)))) (node (node (node (node (lf 548883) (lf 10469572636) (lf 548883) (lf 548883)) (node (lf 11879637129) (lf 105560230395968) (lf 11879637129) (lf 11879637129)) (node (lf 13758931085) (lf 138001058709546) (lf 13758931085) (lf 13758931085)) (lf 17249018049)) (node (node (lf 774704907479523460) (lf 9150503889449974857772) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11745452199) (lf 15435874376) (lf 11745452199) (lf 11745452199)) (node (lf 53332287234073) (lf 828744803935240200) (lf 53332287234073) (lf 53332287234073)) (lf 3244351)) (node (node (lf 954862087519273092) (lf 8486421107193269551156) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 12416622745) (lf 1026943867457142880) (lf 12416622745) (lf 12416622745)) (node (lf 57181383196708) (lf 972878683977744396) (lf 57181383196708) (lf 57181383196708)) (lf 14630838362)) (node (node (lf 6375596055) (lf 116555346772022) (lf 6375596055) (lf 6375596055)) (node (lf 1613893) (lf 1130488178931875862) (lf 1613893) (lf 1613893)) (node (lf 62129789796400) (lf 882802290967740464) (lf 62129789796400) (lf 62129789796400)) (lf 116558433779736))) (node (node (node (lf 2483101701) (lf 8486529180390187106332) (lf 2483101701) (lf 2483101701)) (node (lf 90067113590792198824411146) (lf 981890278997311552) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15101190349) (lf 138000521297968) (lf 15101190349) (lf 15101190349)) (lf 3178761)) (node (node (lf 1695879) (lf 1008900881645305900) (lf 1695879) (lf 1695879)) (node (lf 11879702701) (lf 1008918473831350348) (lf 11879702701) (lf 11879702701)) (node (lf 52232909905947) (lf 74773770272776) (lf 52232909905947) (lf 52232909905947)) (lf 3309935)) (node (node (lf 12416393367) (lf 8412724202890844700724) (lf 12416393367) (lf 12416393367)) (node (lf 102816351084699) (lf 15301689444) (lf 102816351084699) (lf 102816351084699)) (node (lf 131407143526567) (lf 882806692101259286) (lf 131407143526567) (lf 131407143526567)) (lf 8412417942723020161048)) (node (node (lf 87045020344130017658339344) (lf 15435874358) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1026937276495052932) (lf 1130493676758532122) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 64877763379250) (lf 7969876249829001691198) (lf 64877763379250) (lf 64877763379250)) (lf 1116976278525526040))) (node (node (node (lf 73735) (lf 8043591158634331406380) (lf 73735) (lf 73735)) (node (lf 26941055082509) (lf 1008918473160097864) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916739) (lf 134703328313412) (lf 14295916739) (lf 14295916739)) (lf 3162391)) (node (node (lf 1187977) (lf 918833285130797108) (lf 1187977) (lf 1187977)) (node (lf 1466419) (lf 8412724220483030745172) (lf 1466419) (lf 1466419)) (node (lf 123710025195679) (lf 7231916385199915925512) (lf 123710025195679) (lf 123710025195679)) (lf 85770967253020)) (node (node (lf 85232590831888008332066826) (lf 131953475846196) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105565935583406) (lf 1130488177992351752) (lf 105565935583406) (lf 105565935583406)) (node (lf 66527500738633) (lf 855777391849848864) (lf 66527500738633) (lf 66527500738633)) (lf 1035911484024471576)) (node (node (lf 15235113123) (lf 1035930175722291258) (lf 15235113123) (lf 15235113123)) (node (lf 57730333745161) (lf 138000520839200) (lf 57730333745161) (lf 57730333745161)) (node (lf 9224480056518695862450) (lf 1071975465952804952) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 7527082315773431414812))) (node (node (node (lf 352267) (lf 8043618180232095678508) (lf 352267) (lf 352267)) (node (lf 1062946280693858444) (lf 1117012562409111624) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16577716441) (lf 138002266128458) (lf 16577716441) (lf 16577716441)) (lf 3162407)) (node (node (lf 14295474323) (lf 864790091615698996) (lf 14295474323) (lf 14295474323)) (node (lf 434212) (lf 131955623329876) (lf 434212) (lf 434212)) (node (lf 1859683) (lf 882780300735184904) (lf 1859683) (lf 1859683)) (lf 105562176831552)) (node (node (lf 18143888236557) (lf 125351037042742) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115624272048) (lf 1130534357481406472) (lf 106115624272048) (lf 106115624272048)) (node (lf 1957999) (lf 999889283538534436) (lf 1957999) (lf 1957999)) (lf 83569997840408)) (node (node (lf 15369281669) (lf 1008908578226700346) (lf 15369281669) (lf 15369281669)) (node (lf 113263389532354) (lf 1130514568150859812) (lf 113263389532354) (lf 113263389532354)) (lf 8121024600) (lf 837755297430192156)))) (node (node (node (node (lf 1204357) (lf 8412670146501176623132) (lf 1204357) (lf 1204357)) (node (lf 12416491657) (lf 8043699256020504772672) (lf 12416491657) (lf 12416491657)) (node (lf 5302214727) (lf 1130514568553513002) (lf 5302214727) (lf 5302214727)) (lf 1157561459784024256)) (node (node (lf 139275) (lf 8486457131592242069548) (lf 139275) (lf 139275)) (node (lf 16040452263) (lf 1117024657037197384) (lf 16040452263) (lf 16040452263)) (node (lf 12691900407449987481624) (lf 7969669054559328321544) (lf 12691900407449987481624) (lf 12691900407449987481624)) (lf 3227975)) (node (node (lf 10256632915856673923078) (lf 8265096207105371308084) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 136902151184537) (lf 126458870415456) (lf 136902151184537) (lf 136902151184537)) (node (lf 1099008066820260004) (lf 1071933684510949388) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 15033491552)) (node (node (lf 14966579355) (lf 1035947767908483126) (lf 14966579355) (lf 14966579355)) (node (lf 55531042054213) (lf 1130496975025029142) (lf 55531042054213) (lf 55531042054213)) (node (lf 17248952559) (lf 1071961177267748926) (lf 17248952559) (lf 17248952559)) (lf 1008889886529028120))) (node (node (node (lf 4630814725) (lf 1035913683316555804) (lf 4630814725) (lf 4630814725)) (node (lf 102816082665643) (lf 123158187999296) (lf 102816082665643) (lf 102816082665643)) (node (lf 15101173905) (lf 138002266783818) (lf 15101173905) (lf 15101173905)) (lf 3293449)) (node (node (lf 927837191354318982) (lf 1026915280154820652) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 132504104607919) (lf 1026932872340865100) (lf 132504104607919) (lf 132504104607919)) (node (lf 51683154083866) (lf 7453223270889304653832) (lf 51683154083866) (lf 51683154083866)) (lf 3219847)) (node (node (lf 12416393353) (lf 9150593965840568942644) (lf 12416393353) (lf 12416393353)) (node (lf 1126002723126591642) (lf 1080990361923174502) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 130857387704486) (lf 882787995034877974) (lf 130857387704486) (lf 130857387704486)) (lf 85772107743256)) (node (node (lf 87046201075363972785569808) (lf 16107044918) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 98531217785703672605851654) (lf 138001058578458) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2007251) (lf 1071961172301643838) (lf 2007251) (lf 2007251)) (lf 6641602571436743295004))) (node (node (node (lf 1122439) (lf 810742498040643628) (lf 1122439) (lf 1122439)) (node (lf 26391299260428) (lf 13690830920) (lf 26391299260428) (lf 26391299260428)) (node (lf 1728659) (lf 1130525565414785092) (lf 1728659) (lf 1728659)) (lf 3162395)) (node (node (lf 1237139) (lf 98963160481844) (lf 1237139) (lf 1237139)) (node (lf 3959873587) (lf 9150593983432754987092) (lf 3959873587) (lf 3959873587)) (node (lf 14967070879) (lf 855785093397463048) (lf 14967070879) (lf 14967070879)) (lf 1116987274648551468)) (node (node (lf 120407194837147) (lf 954865381221548086) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015844126878) (lf 1130496974085505032) (lf 105015844126878) (lf 105015844126878)) (node (lf 61030076604459) (lf 118759604551712) (lf 61030076604459) (lf 61030076604459)) (lf 9150422813661565763608)) (node (node (lf 10773132750418740527108) (lf 12482838586) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 50032947060803) (lf 16844898336) (lf 50032947060803) (lf 50032947060803)) (lf 2007221) (lf 8486313007608072929308))) (node (node (node (lf 42333143932933) (lf 864785693569187884) (lf 42333143932933) (lf 42333143932933)) (node (lf 4228259887) (lf 123152416637000) (lf 4228259887) (lf 4228259887)) (node (lf 1108007568621060246) (lf 138003608305758) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3309863)) (node (node (lf 12147957893) (lf 918833285130944564) (lf 12147957893) (lf 12147957893)) (node (lf 1098979476296319140) (lf 1026940568922259546) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 7181492323) (lf 999873890375745544) (lf 7181492323) (lf 7181492323)) (lf 116557292929096)) (node (node (lf 2147721228) (lf 136347495497782) (lf 2147721228) (lf 2147721228)) (node (lf 140750441873584) (lf 1130493675819008012) (lf 140750441873584) (lf 140750441873584)) (node (lf 62129856897103) (lf 972878685722574886) (lf 62129856897103) (lf 62129856897103)) (lf 7822338305145354944536)) (node (node (lf 8412526040113556504708) (lf 125356808634426) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1679437) (lf 1130496976098770982) (lf 1679437) (lf 1679437)) (lf 9445854497302812229816) (lf 102265050841116))))) (node (node (node (node (node (lf 155653) (lf 9150449837458353291292) (lf 155653) (lf 155653)) (node (lf 15503515811) (lf 12483117114) (lf 15503515811) (lf 15503515811)) (node (lf 13758980293) (lf 137999849930790) (lf 13758980293) (lf 13758980293)) (lf 2105595)) (node (node (lf 95118293082253) (lf 1035922479140896812) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228243495) (lf 125351439925320) (lf 4228243495) (lf 4228243495)) (node (lf 53332287332425) (lf 630578719320277000) (lf 53332287332425) (lf 53332287332425)) (lf 3260715)) (node (node (lf 14295670941) (lf 98963160629300) (lf 14295670941) (lf 14295670941)) (node (lf 65425170161703) (lf 1080983764853407834) (lf 65425170161703) (lf 65425170161703)) (node (lf 15504007331) (lf 999873891047030792) (lf 15504007331) (lf 15504007331)) (lf 136348502523976)) (node (node (lf 2214846487) (lf 1035940071326974006) (lf 2214846487) (lf 2214846487)) (node (lf 5570617411) (lf 1130507969470382092) (lf 5570617411) (lf 5570617411)) (node (lf 131957436235982) (lf 7969786166841337839658) (lf 131957436235982) (lf 131957436235982)) (lf 112160387203096))) (node (node (node (lf 1597575) (lf 8486484144393913319452) (lf 1597575) (lf 1597575)) (node (lf 101166211170440) (lf 112163071557696) (lf 101166211170440) (lf 101166211170440)) (node (lf 7449862223) (lf 138001058758704) (lf 7449862223) (lf 7449862223)) (lf 3227907)) (node (node (lf 81605370723245044590002182) (lf 8265123224305089069100) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62126769446957) (lf 954875278302806092) (lf 62126769446957) (lf 62126769446957)) (node (lf 15101272217) (lf 7453178234893030866952) (lf 15101272217) (lf 15101272217)) (lf 3260747)) (node (node (lf 711652314142883974) (lf 9150539922645040398388) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 34638576115739) (lf 136354475212896) (lf 34638576115739) (lf 34638576115739)) (node (lf 61029942616163) (lf 738672806958759958) (lf 61029942616163) (lf 61029942616163)) (lf 15436144742)) (node (node (lf 35736342732825) (lf 1117015860944044086) (lf 35736342732825) (lf 35736342732825)) (node (lf 125908377247941) (lf 137998776188950) (lf 125908377247941) (lf 125908377247941)) (node (lf 1153054011731837104) (lf 12348883014) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 1026904285038542872))) (node (node (node (lf 1155205) (lf 10469851164) (lf 1155205) (lf 1155205)) (node (lf 102266259734699) (lf 126456722931776) (lf 102266259734699) (lf 102266259734699)) (node (lf 131955221430416) (lf 1130511271360757822) (lf 131955221430416) (lf 131955221430416)) (lf 3293453)) (node (node (lf 2214731785) (lf 1080958476085968940) (lf 2214731785) (lf 2214731785)) (node (lf 132504104607917) (lf 126457528238156) (lf 132504104607917) (lf 132504104607917)) (node (lf 1126021967331868826) (lf 6494001586253917896712) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 864774700399067160)) (node (node (lf 50029859676187) (lf 125356405981236) (lf 50029859676187) (lf 50029859676187)) (node (lf 34638576148527) (lf 136354877866086) (lf 34638576148527) (lf 34638576148527)) (node (lf 66527500755045) (lf 1071939182069088278) (lf 66527500755045) (lf 66527500755045)) (lf 94568200896536)) (node (node (lf 6644097059) (lf 8412580091001303466042) (lf 6644097059) (lf 6644097059)) (node (lf 40136939708425) (lf 1130522264061280282) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023603) (lf 999906876395864132) (lf 2023603) (lf 2023603)) (lf 8412490002516081475612))) (node (node (node (lf 79791760533807327459983364) (lf 981879282806997036) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318390243469) (lf 116555346772040) (lf 97318390243469) (lf 97318390243469)) (node (lf 5906276434) (lf 138003205521478) (lf 5906276434) (lf 5906276434)) (lf 3211553)) (node (node (lf 12013723795) (lf 7822257255745224917044) (lf 12013723795) (lf 12013723795)) (node (lf 12550824099) (lf 125358553464916) (lf 12550824099) (lf 12550824099)) (node (lf 53332622901280) (lf 101164197412872) (lf 53332622901280) (lf 53332622901280)) (lf 102258474139655)) (node (node (lf 120409073868947) (lf 105557948629046) (lf 120409073868947) (lf 120409073868947)) (node (lf 4362584096) (lf 134699301781512) (lf 4362584096) (lf 4362584096)) (node (lf 16175177957) (lf 107759119400992) (lf 16175177957) (lf 16175177957)) (lf 8855301930079440338968)) (node (node (lf 125905692565667) (lf 8486457139288823463994) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291179273090748661770) (lf 138004682096672) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16712130791) (lf 85766739247132)))) (node (node (node (node (lf 286731) (lf 85769021095964) (lf 286731) (lf 286731)) (node (lf 12416508069) (lf 954868679756546112) (lf 12416508069) (lf 12416508069)) (node (lf 112713566560397) (lf 137999850209318) (lf 112713566560397) (lf 112713566560397)) (lf 140754267570412)) (node (node (lf 112710479093893) (lf 11543314476) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702695) (lf 126450951569480) (lf 11879702695) (lf 11879702695)) (node (lf 48933972287513) (lf 6051207670890045292552) (lf 48933972287513) (lf 48933972287513)) (lf 3244337)) (node (node (lf 954862087519273106) (lf 7822338320538517733428) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 12953526453) (lf 131956025983066) (lf 12953526453) (lf 12953526453)) (node (lf 57181383442500) (lf 7969732107153134878732) (lf 57181383442500) (lf 57181383442500)) (lf 13691314252)) (node (node (lf 4228112411) (lf 981901273039798326) (lf 4228112411) (lf 4228112411)) (node (lf 14161633475) (lf 1130525561656688652) (lf 14161633475) (lf 14161633475)) (node (lf 131407076245678) (lf 7231979454286396899370) (lf 131407076245678) (lf 131407076245678)) (lf 954846691000483864))) (node (node (node (lf 873787397950718084) (lf 1008892085552283676) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 32438747504683) (lf 954868681233039424) (lf 32438747504683) (lf 32438747504683)) (node (lf 14966972619) (lf 1130514568956166192) (lf 14966972619) (lf 14966972619)) (lf 3293443)) (node (node (lf 1695889) (lf 119858310889516) (lf 1695889) (lf 1695889)) (node (lf 91882494649641645491191824) (lf 9150566957436944203852) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 136903762026649) (lf 101164196823048) (lf 136903762026649) (lf 136903762026649)) (lf 3277151)) (node (node (lf 48929945346057) (lf 981883681927544884) (lf 48929945346057) (lf 48929945346057)) (node (lf 34088820228122) (lf 126459138850916) (lf 34088820228122) (lf 34088820228122)) (node (lf 61029808365607) (lf 792716002487304214) (lf 61029808365607) (lf 61029808365607)) (lf 6641530511643681980440)) (node (node (lf 35736342700049) (lf 1117018059967332406) (lf 35736342700049) (lf 35736342700049)) (node (lf 1026937276964839618) (lf 137998776467478) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 811091) (lf 1071975470918910040) (lf 811091) (lf 811091)) (lf 1035911484293300248))) (node (node (node (lf 1613957) (lf 810742495758942252) (lf 1613957) (lf 1613957)) (node (lf 26941055131685) (lf 9150666030031676768320) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107603027) (lf 1130525565012131902) (lf 6107603027) (lf 6107603027)) (lf 3260687)) (node (node (lf 11879456909) (lf 131952938975276) (lf 11879456909) (lf 11879456909)) (node (lf 16174686353) (lf 136353133035596) (lf 16174686353) (lf 16174686353)) (node (lf 1576312102422429726) (lf 6494019600652427411464) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 1080947482513244184)) (node (node (lf 50031738740763) (lf 1080962874132480052) (lf 50031738740763) (lf 50031738740763)) (node (lf 11732412989545260630046) (lf 136355548954736) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 66527500755017) (lf 84669375234074) (lf 66527500755017) (lf 66527500755017)) (lf 83567715991576)) (node (node (lf 15235063971) (lf 981886979388538938) (lf 15235063971) (lf 15235063971)) (node (lf 57730333745221) (lf 137999715434528) (lf 57730333745221) (lf 57730333745221)) (node (lf 1859795) (lf 122052770775110) (lf 1859795) (lf 1859795)) (lf 9150359765465805717532))) (node (node (node (lf 684626317392527492) (lf 11543167020) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1062946280693907620) (lf 1008926169741606984) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14295916741) (lf 138004682096710) (lf 14295916741) (lf 14295916741)) (lf 3178789)) (node (node (lf 12147957907) (lf 102266661453876) (lf 12147957907) (lf 12147957907)) (node (lf 3557179428) (lf 1117009263874359380) (lf 3557179428) (lf 3557179428)) (node (lf 17248821471) (lf 882780298453483528) (lf 17248821471) (lf 17248821471)) (lf 864793387331960839)) (node (node (lf 981886983818403986) (lf 116553870278710) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 141300197744825) (lf 1130522262853320712) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906676909) (lf 7969786163542802956324) (lf 15906676909) (lf 15906676909)) (lf 1008889885857742872)) (node (node (lf 15369347237) (lf 981886980462428218) (lf 15369347237) (lf 15369347237)) (node (lf 120410416455883) (lf 138001058660388) (lf 120410416455883) (lf 120410416455883)) (lf 66528373178456) (lf 85769020948508)))) (node (node (node (node (lf 548899) (lf 918820093004709916) (lf 548899) (lf 548899)) (node (lf 12416508041) (lf 1080969471201968192) (lf 12416508041) (lf 12416508041)) (node (lf 15906480269) (lf 1130507971483648042) (lf 15906480269) (lf 15906480269)) (lf 17248952545)) (node (node (lf 918820095555379332) (lf 112161729380396) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12819226795) (lf 131948912394312) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769369) (lf 7010438362724686807048) (lf 66526963769369) (lf 66526963769369)) (lf 3277119)) (node (node (lf 1237015) (lf 918833287144243252) (lf 1237015) (lf 1237015)) (node (lf 16711622837) (lf 9150612004428334268512) (lf 16711622837) (lf 16711622837)) (node (lf 125909316706469) (lf 7231979437793722482700) (lf 125909316706469) (lf 125909316706469)) (lf 1026943869403299936)) (node (node (lf 6375858207) (lf 1080980466318344246) (lf 6375858207) (lf 6375858207)) (node (lf 55530505150531) (lf 137998775877654) (lf 55530505150531) (lf 55530505150531)) (node (lf 7584202800) (lf 1071953475720249392) (lf 7584202800) (lf 7584202800)) (lf 8412697165899917639704))) (node (node (node (lf 4630585349) (lf 1026906484061798428) (lf 4630585349) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 119859653066816) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16174932173) (lf 1130534360165761072) (lf 16174932173) (lf 16174932173)) (lf 3211529)) (node (node (lf 1433759) (lf 9150593961442522431532) (lf 1433759) (lf 1433759)) (node (lf 132503030849709) (lf 9150593979034708475980) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232909840411) (lf 6125057697579801018376) (lf 52232909840411) (lf 52232909840411)) (lf 3342703)) (node (node (lf 14563877015) (lf 8486511179185817124916) (lf 14563877015) (lf 14563877015)) (node (lf 1126004372998078634) (lf 9150666049822886068324) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 135805726941351) (lf 972878684648833046) (lf 135805726941351) (lf 135805726941351)) (lf 8486204919017992585240)) (node (node (lf 87046200935750735069642768) (lf 131948912394294) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1026937276964839556) (lf 1130494776270176282) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 2023669) (lf 882809987549134910) (lf 2023669) (lf 2023669)) (lf 9150666008041444212760))) (node (node (node (lf 188423) (lf 8264952087519248678956) (lf 188423) (lf 188423)) (node (lf 26391299309604) (lf 1035940071326974024) (lf 26391299309604) (lf 26391299309604)) (node (lf 14295916691) (lf 138001863196740) (lf 14295916691) (lf 14295916691)) (lf 3227927)) (node (node (lf 1450129) (lf 954862082686631988) (lf 1450129) (lf 1450129)) (node (lf 3691421747) (lf 8486511196778003169364) (lf 3691421747) (lf 3691421747)) (node (lf 15101321423) (lf 792708305905909768) (lf 15101321423) (lf 15101321423)) (lf 1026906486007955484)) (node (node (lf 85232590957989897477251082) (lf 136351522422836) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105565935583390) (lf 137997836353544) (lf 105565935583390) (lf 105565935583390)) (node (lf 66528037642313) (lf 972874282441244704) (lf 66528037642313) (lf 66528037642313)) (lf 1116976278525100056)) (node (node (lf 8338730055520019054755) (lf 102261695512634) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 16845832224) (lf 1663051) (lf 1663051)) (lf 2040053) (lf 7822230220953321111580))) (node (node (node (lf 614411) (lf 837764095804915756) (lf 614411) (lf 614411)) (node (lf 1433647) (lf 14630469704) (lf 1433647) (lf 1433647)) (node (lf 14967054487) (lf 1130534361910591562) (lf 14967054487) (lf 14967054487)) (lf 3211559)) (node (node (lf 14295670931) (lf 8855301945472603127860) (lf 14295670931) (lf 14295670931)) (node (lf 12416622771) (lf 136353669906516) (lf 12416622771) (lf 12416622771)) (node (lf 6913040483) (lf 8781532959386884407304) (lf 6913040483) (lf 6913040483)) (lf 1116998269764829248)) (node (node (lf 2147721242) (lf 126450682888246) (lf 2147721242) (lf 2147721242)) (node (lf 1153027620231119024) (lf 1130485979237498892) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 62129856929895) (lf 90166933372964) (lf 62129856929895) (lf 62129856929895)) (lf 1080947480969412632)) (node (node (lf 125906229502117) (lf 123157785346106) (lf 125906229502117) (lf 125906229502117)) (node (lf 119860593524939) (lf 1130525563267301412) (lf 119860593524939) (lf 119860593524939)) (lf 141303956054201) (lf 8043618171436002656284)))) (node (node (node (node (lf 1335429) (lf 8486457122796149047324) (lf 1335429) (lf 1335429)) (node (lf 12416589961) (lf 8412634137495366893632) (lf 12416589961) (lf 12416589961)) (node (lf 6375989323) (lf 1130522265135022122) (lf 6375989323) (lf 6375989323)) (lf 3162371)) (node (node (lf 253969) (lf 954857686116761644) (lf 253969) (lf 253969)) (node (lf 16040583343) (lf 16107044936) (lf 16040583343) (lf 16040583343)) (node (lf 15101272277) (lf 675614717875765256) (lf 15101272277) (lf 15101272277)) (lf 3260743)) (node (node (lf 10256632915856606773254) (lf 8412670159695316156468) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16711622809) (lf 1080987063388291168) (lf 16711622809) (lf 16711622809)) (node (lf 1099004218327990436) (lf 828747003898052630) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 1035953267681312868)) (node (node (lf 12819095703) (lf 14630469686) (lf 12819095703) (lf 12819095703)) (node (lf 55531042086981) (lf 1130500273559961622) (lf 55531042086981) (lf 55531042086981)) (node (lf 141303419363505) (lf 107764488126532) (lf 141303419363505) (lf 141303419363505)) (lf 8855446045267516456984))) (node (node (node (lf 9463472261) (lf 8855473069064303984668) (lf 9463472261) (lf 9463472261)) (node (lf 102815948431523) (lf 1026926275271098432) (lf 102815948431523) (lf 102815948431523)) (node (lf 16174915729) (lf 138003206307928) (lf 16174915729) (lf 16174915729)) (lf 3178765)) (node (node (lf 1187857) (lf 9150611975841031946284) (lf 1187857) (lf 1187857)) (node (lf 12953460909) (lf 9150611993433217990732) (lf 12953460909) (lf 12953460909)) (node (lf 50033282596890) (lf 7969732104954111623176) (lf 50033282596890) (lf 50033282596890)) (lf 83571943604235)) (node (node (lf 14563877001) (lf 123157382692916) (lf 14563877001) (lf 14563877001)) (node (lf 9224227823600260169882) (lf 1117019159479009382) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 135255434215590) (lf 8191237156723686408214) (lf 135255434215590) (lf 135255434215590)) (lf 8264916047727113371672)) (node (node (lf 1335331) (lf 16643981366) (lf 1335331) (lf 1335331)) (node (lf 12027736546106405347334) (lf 1130507970409906202) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 2007219) (lf 972885277557702724) (lf 2007219) (lf 2007219)) (lf 6862963500321660567580))) (node (node (node (lf 1237127) (lf 9150395803058917769260) (lf 1237127) (lf 1237127)) (node (lf 97318390292645) (lf 981901273039798344) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569923) (lf 138001863475268) (lf 14698569923) (lf 14698569923)) (lf 3195163)) (node (node (lf 1269907) (lf 1080962874132054068) (lf 1269907) (lf 1269907)) (node (lf 3959840787) (lf 123159530176596) (lf 3959840787) (lf 3959840787)) (node (lf 1008928926708908190) (lf 882806691161735176) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 98965106786356)) (node (node (lf 102814874558611) (lf 981886979388424246) (lf 102814874558611) (lf 102814874558611)) (node (lf 1581121) (lf 1130500272620437512) (lf 1581121) (lf 1581121)) (node (lf 60480320979018) (lf 122058139484192) (lf 60480320979018) (lf 60480320979018)) (lf 102264782405656)) (node (node (lf 10773348923200854310916) (lf 8043699252721969889338) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 58829979623499) (lf 138002265882656) (lf 58829979623499) (lf 58829979623499)) (lf 2023543) (lf 810733701947621404))) (node (node (node (lf 42334217805837) (lf 9150449846254446313516) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449485359) (lf 1080987063388209224) (lf 7449485359) (lf 7449485359)) (node (lf 135254427451542) (lf 1130534363252768862) (lf 135254427451542) (lf 135254427451542)) (lf 3326247)) (node (node (lf 14295441541) (lf 954862082686779444) (lf 14295441541) (lf 14295441541)) (node (lf 34638307680295) (lf 125358956118106) (lf 34638307680295) (lf 34638307680295)) (node (lf 15504023779) (lf 74773770584072) (lf 15504023779) (lf 15504023779)) (lf 119855827861576)) (node (node (lf 10537361549) (lf 589878) (lf 10537361549) (lf 10537361549)) (node (lf 1597507) (lf 1130494775330652172) (lf 1597507) (lf 1597507)) (node (lf 110620845065368920025317422) (lf 7231979452087373643814) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 8265060162915189489688)) (node (node (lf 10846928735012479320070) (lf 1035930175990972474) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5167988804) (lf 1130500274633703462) (lf 5167988804) (lf 5167988804)) (lf 1121531563521802424) (lf 864776895194464284))))) (node (node (node (node (node (lf 286725) (lf 105563585773596) (lf 286725) (lf 286725)) (node (lf 15503581351) (lf 9150666026733141884986) (lf 15503581351) (lf 15503581351)) (node (lf 15906480331) (lf 1130514568285077542) (lf 15906480331) (lf 15906480331)) (lf 2056429)) (node (node (lf 112710479126669) (lf 94565114118188) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449468967) (lf 1080989262411497544) (lf 7449468967) (lf 7449468967)) (node (lf 66526963769429) (lf 7969624018563054534664) (lf 66526963769429) (lf 66526963769429)) (lf 3309867)) (node (node (lf 14295670917) (lf 1080962874132201524) (lf 14295670917) (lf 14295670917)) (node (lf 65425170161687) (lf 1117012562409242714) (lf 65425170161687) (lf 65425170161687)) (node (lf 1035953273856082082) (lf 1071931485487693832) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 1105992)) (node (node (lf 4228128799) (lf 112157300195382) (lf 4228128799) (lf 4228128799)) (node (lf 13624713411) (lf 1130511268005314572) (lf 13624713411) (lf 13624713411)) (node (lf 131957436235950) (lf 855785095679164458) (lf 131957436235950) (lf 131957436235950)) (lf 8265096191712208519192))) (node (node (node (lf 1335443) (lf 119857237147676) (lf 1335443) (lf 1335443)) (node (lf 101166882275464) (lf 8043735284817523802176) (lf 101166882275464) (lf 101166882275464)) (node (lf 1695947) (lf 1130507971886301232) (lf 1695947) (lf 1695947)) (lf 3252619)) (node (node (lf 1187975) (lf 8412697176895033917484) (lf 1187975) (lf 1187975)) (node (lf 62125695672337) (lf 8855392030659290234956) (lf 62125695672337) (lf 62125695672337)) (node (lf 16711884953) (lf 7969687068957837836296) (lf 16711884953) (lf 16711884953)) (lf 3293515)) (node (node (lf 1253401) (lf 116560312827956) (lf 1253401) (lf 1253401)) (node (lf 34638576050203) (lf 1035953265735155812) (lf 34638576050203) (lf 34638576050203)) (node (lf 61029942616135) (lf 7969732112650693017622) (lf 61029942616135) (lf 61029942616135)) (lf 15435874315)) (node (node (lf 53328528777241) (lf 15033172022) (lf 53328528777241) (lf 53328528777241)) (node (lf 117111747289221) (lf 1130514567211335702) (lf 117111747289221) (lf 117111747289221)) (node (lf 974947) (lf 972888582535184458) (lf 974947) (lf 974947)) (lf 8855464059666025971736))) (node (node (node (lf 11074117765) (lf 9150666010240467468316) (lf 11074117765) (lf 11074117765)) (node (lf 102266125508770) (lf 1080969471202246720) (lf 102266125508770) (lf 102266125508770)) (node (lf 131956429406352) (lf 138001460543550) (lf 131956429406352) (lf 131956429406352)) (lf 3162383)) (node (node (lf 3288473609) (lf 1116987273641803820) (lf 3288473609) (lf 3288473609)) (node (lf 132503030833297) (lf 1117004865827848268) (lf 132503030833297) (lf 132503030833297)) (node (lf 1126021967331803290) (lf 7231871349203642138632) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 1008889888475185176)) (node (node (lf 32437539397651) (lf 1035926877456089140) (lf 32437539397651) (lf 32437539397651)) (node (lf 96111964126363120197550110) (lf 1117024657037197418) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 57731273498697) (lf 972878684917268506) (lf 57731273498697) (lf 57731273498697)) (lf 810731500642664472)) (node (node (lf 11208532131) (lf 864793390150582330) (lf 11208532131) (lf 11208532131)) (node (lf 57730333745223) (lf 1130525562596212762) (lf 57730333745223) (lf 57730333745223)) (node (lf 2056419) (lf 1071964470836527172) (lf 2056419) (lf 2056419)) (lf 8486276978811053899804))) (node (node (node (lf 9740205138888510980100) (lf 1026915279751790636) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130304007577741) (lf 1080980466318344264) (lf 130304007577741) (lf 130304007577741)) (node (lf 5704925252) (lf 138003608223814) (lf 5704925252) (lf 5704925252)) (lf 3244321)) (node (node (lf 12013756563) (lf 8264979113515059462196) (lf 12013756563) (lf 12013756563)) (node (lf 12550824083) (lf 1035944469642133588) (lf 12550824083) (lf 12550824083)) (node (lf 6510329888) (lf 7231979435594699227144) (lf 6510329888) (lf 6510329888)) (lf 9060286518)) (node (node (lf 837756402579759250) (lf 1116998268757737526) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35738289045536) (lf 137997836664840) (lf 35738289045536) (lf 35738289045536)) (node (lf 16175177933) (lf 6979895328) (lf 16175177933) (lf 16175177933)) (lf 9150449835259330035736)) (node (node (lf 125906229436579) (lf 954865382698156090) (lf 125906229436579) (lf 125906229436579)) (node (lf 99740291233317385855918090) (lf 1130494776941264932) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 2040055) (lf 954848888547098652)))) (node (node (node (node (lf 548875) (lf 1080949679992668188) (lf 548875) (lf 548875)) (node (lf 11208532105) (lf 1008911876090298432) (lf 11208532105) (lf 11208532105)) (node (lf 130305886871693) (lf 1130534359494672422) (lf 130305886871693) (lf 130305886871693)) (lf 17249018097)) (node (node (lf 112711552835717) (lf 8265060173910305767468) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819243183) (lf 1080990361923141704) (lf 12819243183) (lf 12819243183)) (node (lf 66526426865689) (lf 6272568599774962565128) (lf 66526426865689) (lf 66526426865689)) (lf 3260721)) (node (node (lf 954862087250788484) (lf 8265060178308352278580) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 106115288703129) (lf 136354072559706) (lf 106115288703129) (lf 106115288703129)) (node (lf 57181383442468) (lf 7969759128750899150860) (lf 57181383442468) (lf 57181383442468)) (lf 1026937272333533268)) (node (node (lf 6375596059) (lf 1008922871206674486) (lf 6375596059) (lf 6375596059)) (node (lf 15235375299) (lf 137998105378828) (lf 15235375299) (lf 15235375299)) (node (lf 1974385) (lf 8781505956480817807402) (lf 1974385) (lf 1974385)) (lf 8855392002071987912728))) (node (node (node (lf 1089541) (lf 9150593952646429409308) (lf 1089541) (lf 1089541)) (node (lf 58827026571307) (lf 9150539929242110165056) (lf 58827026571307) (lf 58827026571307)) (node (lf 16040714443) (lf 1130522265537675312) (lf 16040714443) (lf 16040714443)) (lf 3318163)) (node (node (lf 1302663) (lf 8412724198492798189612) (lf 1302663) (lf 1302663)) (node (lf 11216124835161333678096) (lf 8412724216084984234060) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 136904298930329) (lf 882780298318970888) (lf 136904298930329) (lf 136904298930329)) (lf 3318163)) (node (node (lf 48930482233353) (lf 9150566944242804670516) (lf 48930482233353) (lf 48930482233353)) (node (lf 32438948806682) (lf 1080989262411546724) (lf 32438948806682) (lf 32438948806682)) (node (lf 65428391780391) (lf 7969786155846221561878) (lf 65428391780391) (lf 65428391780391)) (lf 6862891440528599253016)) (node (node (lf 53328528744465) (lf 15301640246) (lf 53328528744465) (lf 53328528744465)) (node (lf 954875284410613892) (lf 1130534358420930582) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 811059) (lf 130854232637544) (lf 811059) (lf 811059)) (lf 8855473066865280729112))) (node (node (node (lf 13221798021) (lf 7527082324569524437036) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131661) (lf 131954281152576) (lf 26941055131661) (lf 26941055131661)) (node (lf 1745107) (lf 138001460822078) (lf 1745107) (lf 1745107)) (lf 3293455)) (node (node (lf 1187981) (lf 136350985551916) (lf 1187981) (lf 1187981)) (node (lf 132504104607889) (lf 9150566961834990714964) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101321435) (lf 765686708141637640) (lf 15101321435) (lf 15101321435)) (lf 1116976279532273688)) (node (node (lf 50031738707987) (lf 1116991671688314932) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115691405487) (lf 1130480481410842632) (lf 106115691405487) (lf 106115691405487)) (node (lf 66528037642341) (lf 8781559990880253329434) (lf 66528037642341) (lf 66528037642341)) (lf 954846689523843096)) (node (node (lf 11476983971) (lf 1008908577555415098) (lf 11476983971) (lf 11476983971)) (node (lf 48933166948361) (lf 137999849668640) (lf 48933166948361) (lf 48933166948361)) (node (lf 1859763) (lf 130849266532422) (lf 1859763) (lf 1859763)) (lf 94568469331996))) (node (node (node (lf 106507) (lf 7084387488397454164012) (lf 106507) (lf 106507)) (node (lf 1062946280693907596) (lf 1035947767908483144) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14564368581) (lf 1130522267282505802) (lf 14564368581) (lf 14564368581)) (lf 3195173)) (node (node (lf 14295441555) (lf 864790089333997620) (lf 14295441555) (lf 14295441555)) (node (lf 434226) (lf 14227947604) (lf 434226) (lf 434226)) (node (lf 17248821465) (lf 7969876220142187741192) (lf 17248821465) (lf 17248821465)) (lf 1026926277217255488)) (node (node (lf 981886983952621714) (lf 119852807815222) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 141300197744817) (lf 1130525561388253192) (lf 141300197744817) (lf 141300197744817)) (node (lf 15906480301) (lf 972878685588357156) (lf 15906480301) (lf 15906480301)) (lf 1026904284635660312)) (node (node (lf 12148056197) (lf 119859250413626) (lf 12148056197) (lf 12148056197)) (node (lf 120410282221763) (lf 1130507971080994852) (lf 120410282221763) (lf 120410282221763)) (lf 8121139304) (lf 1116978477548355612)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150503880653881835548) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416589989) (lf 1116998268757803072) (lf 12416589989) (lf 12416589989)) (node (lf 1062962225558880396) (lf 1130511270018580522) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 17248952513)) (node (node (lf 918828891648401540) (lf 8265096202707324796972) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16040452267) (lf 136347495776328) (lf 16040452267) (lf 16040452267)) (node (lf 66526426767385) (lf 7231799291609604079624) (lf 66526426767385) (lf 66526426767385)) (lf 3350935)) (node (node (lf 84022336846697872777953286) (lf 9150503893848021368884) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953526425) (lf 125359358771296) (lf 12953526425) (lf 12953526425)) (node (lf 130307497435301) (lf 882782499758440460) (lf 130307497435301) (lf 130307497435301)) (lf 1035951068658057312)) (node (node (lf 10671579287) (lf 1117009263874179126) (lf 10671579287) (lf 10671579287)) (node (lf 46734412161093) (lf 1130493676490096662) (lf 46734412161093) (lf 46734412161093)) (node (lf 7584153648) (lf 882809992917844030) (lf 7584153648) (lf 7584153648)) (lf 119856968712216))) (node (node (node (lf 2483134469) (lf 9150611967044938924060) (lf 2483134469) (lf 2483134469)) (node (lf 90068884532267569981440010) (lf 8412724209487914467392) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16175079631) (lf 138001461477438) (lf 16175079631) (lf 16175079631)) (lf 3227913)) (node (node (lf 1695903) (lf 123156845821996) (lf 1695903) (lf 1695903)) (node (lf 12953460911) (lf 123158993305676) (lf 12953460911) (lf 12953460911)) (node (lf 50033349713947) (lf 6272631650169745866760) (lf 50033349713947) (lf 50033349713947)) (lf 3252619)) (node (node (lf 101715094462601) (lf 1008905279691817012) (lf 101715094462601) (lf 101715094462601)) (node (lf 1126004372998078618) (lf 131956697071716) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 135255904018658) (lf 101165136936982) (lf 135255904018658) (lf 135255904018658)) (lf 8855139800492854706200)) (node (node (lf 87046201075363972919820304) (lf 136347495776310) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 56630151028807) (lf 1130496975293464602) (lf 56630151028807) (lf 56630151028807)) (node (lf 2056437) (lf 104460584534078) (lf 2056437) (lf 2056437)) (lf 131951596797976))) (node (node (node (lf 319495) (lf 8412526040109193527340) (lf 319495) (lf 319495)) (node (lf 26391299309580) (lf 1080976068271767624) (lf 26391299309580) (lf 26391299309580)) (node (lf 1794259) (lf 1103500669115629636) (lf 1794259) (lf 1794259)) (lf 3277079)) (node (node (lf 1204243) (lf 981883680853508148) (lf 1204243) (lf 1204243)) (node (lf 3959857203) (lf 1008922871877861460) (lf 3959857203) (lf 3959857203)) (node (lf 15101321375) (lf 7453277314084833198088) (lf 15101321375) (lf 15101321375)) (lf 85770967531548)) (node (node (lf 85232590957989897410068490) (lf 864793387331960886) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 864796144299262110) (lf 1130493675550572552) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 61030076801099) (lf 104465953177632) (lf 61030076801099) (lf 61030076801099)) (lf 10200989720)) (node (node (lf 1351717) (lf 1080966172667084858) (lf 1351717) (lf 1351717)) (node (lf 50033081294923) (lf 138001460477984) (lf 50033081294923) (lf 50033081294923)) (lf 2007269) (lf 8264952078723155656732))) (node (node (node (lf 1155085) (lf 102266124582956) (lf 1155085) (lf 1155085)) (node (lf 3288719403) (lf 1026943867054456904) (lf 3288719403) (lf 3288719403)) (node (lf 135254830153938) (lf 138003205652568) (lf 135254830153938) (lf 135254830153938)) (lf 3227943)) (node (node (lf 12147990681) (lf 9150449850652492824628) (lf 12147990681) (lf 12147990681)) (node (lf 12148170917) (lf 123159932829786) (lf 12148170917) (lf 12148170917)) (node (lf 7181475939) (lf 909801896486158344) (lf 7181475939) (lf 7181475939)) (lf 12885426187)) (node (node (lf 17594132414476) (lf 7114129462) (lf 17594132414476) (lf 17594132414476)) (node (lf 140750441922744) (lf 1130488178260787212) (lf 140750441922744) (lf 140750441922744)) (node (lf 62129856929871) (lf 972867686445547556) (lf 62129856929871) (lf 62129856929871)) (lf 1116976278525247512)) (node (node (lf 125905692565637) (lf 1026922976736215098) (lf 125905692565637) (lf 125905692565637)) (node (lf 119860459299010) (lf 137999715991588) (lf 119860459299010) (lf 119860459299010)) (lf 1153058410315284696) (lf 8412553052910864777244)))) (node (node (node (node (lf 1597573) (lf 954848890023739420) (lf 1597573) (lf 1597573)) (node (lf 828759099600830600) (lf 918839884214009920) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 7449731147) (lf 1130525563669954602) (lf 7449731147) (lf 7449731147)) (lf 3187075)) (node (node (lf 385041) (lf 8855392013067104190508) (lf 385041) (lf 385041)) (node (lf 8781505959783715651750) (lf 16643981384) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16711885013) (lf 8781325793804024987656) (lf 16711885013) (lf 16711885013)) (lf 3293511)) (node (node (lf 10268893331) (lf 8486457135990288580660) (lf 10268893331) (lf 10268893331)) (node (lf 1116998273120764056) (lf 1117015860944126048) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 9003074083391570215076) (lf 7969687076654419230742) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 1117018060974129252)) (node (node (lf 14966579351) (lf 1026943867054456886) (lf 14966579351) (lf 14966579351)) (node (lf 117111747289283) (lf 138001058545686) (lf 117111747289283) (lf 117111747289283)) (node (lf 16175194289) (lf 107764488405060) (lf 16175194289) (lf 16175194289)) (lf 9150593950447406153752))) (node (node (node (lf 1122437) (lf 126454307012636) (lf 1122437) (lf 1122437)) (node (lf 102816082649251) (lf 9150611986836148224064) (lf 102816082649251) (lf 102816082649251)) (node (lf 16175079569) (lf 138003608961118) (lf 16175079569) (lf 16175079569)) (lf 3195149)) (node (node (lf 1140957193) (lf 125355869110316) (lf 1140957193) (lf 1140957193)) (node (lf 11879686289) (lf 125358016593996) (lf 11879686289) (lf 11879686289)) (node (lf 122610245001371) (lf 738665112659066888) (lf 122610245001371) (lf 122610245001371)) (lf 126452897726475)) (node (node (lf 14564139161) (lf 8486529193584326639668) (lf 14564139161) (lf 14564139161)) (node (lf 1564735) (lf 15435907174) (lf 1564735) (lf 1564735)) (node (lf 135255904018598) (lf 882787997316579350) (lf 135255904018598) (lf 135255904018598)) (lf 8486276976612030644248)) (node (node (lf 2617548835) (lf 864793387868880954) (lf 2617548835) (lf 2617548835)) (node (lf 12027736546106338197510) (lf 1130511268944838682) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2056439) (lf 999906875724578884) (lf 2056439) (lf 2056439)) (lf 774704902646890524))) (node (node (node (lf 1368199) (lf 94562832269356) (lf 1368199) (lf 1368199)) (node (lf 97318390292621) (lf 1008922871206674504) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569875) (lf 1130534361507938372) (lf 14698569875) (lf 14698569875)) (lf 3244315)) (node (node (lf 1466515) (lf 12080037940) (lf 1466515) (lf 1466515)) (node (lf 12550840499) (lf 8486529211176512684116) (lf 12550840499) (lf 12550840499)) (node (lf 1843297) (lf 101164197134344) (lf 1843297) (lf 1843297)) (lf 1008905281637974068)) (node (node (lf 120407060603027) (lf 1035930175722176566) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356162593) (lf 138001058430984) (lf 35738356162593) (lf 35738356162593)) (node (lf 60480320978986) (lf 12348882976) (lf 60480320978986) (lf 60480320978986)) (lf 864774696171208728)) (node (node (lf 11611185315) (lf 918836585679126586) (lf 11611185315) (lf 11611185315)) (node (lf 58829979639883) (lf 138003205521440) (lf 58829979639883) (lf 58829979639883)) (lf 8121147495) (lf 9150395794262824747036))) (node (node (node (lf 80999653353768227677749252) (lf 105564659515436) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3154468903) (lf 1117015860944044104) (lf 3154468903) (lf 3154468903)) (node (lf 135254830153878) (lf 138004682096744) (lf 135254830153878) (lf 135254830153878)) (lf 3162411)) (node (node (lf 14295670937) (lf 981883680853655604) (lf 14295670937) (lf 14295670937)) (node (lf 34638307680279) (lf 1035947768177016922) (lf 34638307680279) (lf 34638307680279)) (node (lf 15369789635) (lf 1071931485487415304) (lf 15369789635) (lf 15369789635)) (lf 123154362794056)) (node (node (lf 10537353356) (lf 954875276826345526) (lf 10537353356) (lf 10537353356)) (node (lf 4765294659) (lf 1130496974353940492) (lf 4765294659) (lf 4765294659)) (node (lf 13503521126143398363182) (lf 882796793409601574) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 8486421091800106762264)) (node (node (lf 10847144907794593103878) (lf 8855473085556978401338) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5167988748) (lf 138001058676774) (lf 5167988748) (lf 5167988748)) (lf 1153058410180837560) (lf 8043645193033766928412))))) (node (node (node (node (node (lf 548869) (lf 981870486714122268) (lf 548869) (lf 548869)) (node (lf 1035923583015338118) (lf 131953878499386) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758980237) (lf 1130522264866586662) (lf 13758980237) (lf 13758980237)) (lf 2105589)) (node (node (lf 112711552868493) (lf 1080958476085690412) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449600047) (lf 1117018059967332424) (lf 7449600047) (lf 7449600047)) (node (lf 53332287332377) (lf 630578721601978376) (lf 53332287332377) (lf 53332287332377)) (lf 3178801)) (node (node (lf 810733705035399300) (lf 1116991671688036404) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 531458844581576742) (lf 14630600794) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 1876069) (lf 7969669056758351577100) (lf 1876069) (lf 1876069)) (lf 954875280248963148)) (node (node (lf 6375612447) (lf 1117004865827602486) (lf 6375612447) (lf 6375612447)) (node (lf 14161584323) (lf 137998105100300) (lf 14161584323) (lf 14161584323)) (node (lf 131957436039342) (lf 972878685991010346) (lf 131957436039342) (lf 131957436039342)) (lf 8412670144302153367576))) (node (node (node (lf 1597587) (lf 8412724189696705167388) (lf 1597587) (lf 1597587)) (node (lf 101166882259080) (lf 8265096213702441074752) (lf 101166882259080) (lf 101166882259080)) (node (lf 1827023) (lf 1130511270421233712) (lf 1827023) (lf 1827023)) (lf 3260675)) (node (node (lf 1302673) (lf 981879283881033772) (lf 1302673) (lf 1302673)) (node (lf 11215908654132681342992) (lf 9150539935839179931724) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 136904298930389) (lf 693629116385280008) (lf 136904298930389) (lf 136904298930389)) (lf 3227993)) (node (node (lf 18143619768329) (lf 8265123228703135580212) (lf 18143619768329) (lf 18143619768329)) (node (lf 34088820293674) (lf 8855473108646722584676) (lf 34088820293674) (lf 34088820293674)) (node (lf 61029942616103) (lf 765694404723032086) (lf 61029942616103) (lf 61029942616103)) (lf 1106026)) (node (node (lf 35736342732817) (lf 1035953265466703926) (lf 35736342732817) (lf 35736342732817)) (node (lf 125907840311429) (lf 1130522263792844822) (lf 125907840311429) (lf 125907840311429)) (node (lf 974931) (lf 111063023288394) (lf 974931) (lf 974931)) (lf 9150611964845915668504))) (node (node (node (lf 13221601413) (lf 136349911810076) (lf 13221601413) (lf 13221601413)) (node (lf 102266259726498) (lf 1116998268758081600) (lf 102266259726498) (lf 102266259726498)) (node (lf 131956429389968) (lf 1130514569895690302) (lf 131956429389968) (lf 131956429389968)) (lf 3211535)) (node (node (lf 3288604689) (lf 11543593004) (lf 3288604689) (lf 3288604689)) (node (lf 12953460881) (lf 13691076684) (lf 12953460881) (lf 12953460881)) (node (lf 1126020317460381850) (lf 747672309632122888) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 1026904286984699928)) (node (node (lf 50029725442067) (lf 8855473082258443518004) (lf 50029725442067) (lf 50029725442067)) (node (lf 11732417495893935505438) (lf 16107044970) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 66528037642343) (lf 882790196339834906) (lf 66528037642343) (lf 66528037642343)) (lf 810731502924365848)) (node (node (lf 11476967587) (lf 105565599039546) (lf 11476967587) (lf 11476967587)) (node (lf 48933166964745) (lf 137999044902938) (lf 48933166964745) (lf 48933166964745)) (node (lf 2056403) (lf 999917870841004102) (lf 2056403) (lf 2056403)) (lf 774704904928591900))) (node (node (node (lf 9740205143287027277830) (lf 94565113970732) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 130303739076749) (lf 1117009263874179144) (lf 130303739076749) (lf 130303739076749)) (node (lf 5906276420) (lf 16442523718) (lf 5906276420) (lf 5906276420)) (lf 3277089)) (node (node (lf 14161240211) (lf 8412553066105004310580) (lf 14161240211) (lf 14161240211)) (node (lf 837768498751226002) (lf 8855473099850629562452) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 6510280736) (lf 855758700689211400) (lf 6510280736) (lf 6510280736)) (lf 119855827861558)) (node (node (lf 981871590655615122) (lf 12885426230) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4362469408) (lf 1130514566271811592) (lf 4362469408) (lf 4362469408)) (node (lf 16175177901) (lf 130849266532384) (lf 16175177901) (lf 16175177901)) (lf 105563317338136)) (node (node (lf 12148121765) (lf 9150539925943575281722) (lf 12148121765) (lf 12148121765)) (node (lf 99740291233317385788735498) (lf 1130496975964553252) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2023655) (lf 1026906483658768412)))) (node (node (node (node (lf 286739) (lf 1116978477548503068) (lf 286739) (lf 286739)) (node (lf 12416589991) (lf 1035933474257174592) (lf 12416589991) (lf 12416589991)) (node (lf 15906480325) (lf 1130500274902138922) (lf 15906480325) (lf 15906480325)) (lf 17249018081)) (node (node (lf 112711552966797) (lf 918828889097732140) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040468655) (lf 1117019159478976584) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769417) (lf 6493929528659879837704) (lf 66526963769417) (lf 66526963769417)) (lf 3309873)) (node (node (lf 954862087519223940) (lf 8412634130898297126964) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 136902151184565) (lf 8486529217773582450784) (lf 136902151184565) (lf 136902151184565)) (node (lf 55531914428452) (lf 7969786150348663422988) (lf 55531914428452) (lf 55531914428452)) (lf 1117009264881107028)) (node (node (lf 4228112407) (lf 1035944469373550646) (lf 4228112407) (lf 4228112407)) (node (lf 1017928978064244931) (lf 1130534357749841932) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 62129856913457) (lf 972878686393663536) (lf 62129856913457) (lf 62129856913457)) (lf 9150539907251877609496))) (node (node (node (lf 872488965) (lf 123155772080156) (lf 872488965) (lf 872488965)) (node (lf 58827831877675) (lf 116561118134336) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040845519) (lf 1130525564072607792) (lf 16040845519) (lf 16040845519)) (lf 3350935)) (node (node (lf 1433735) (lf 8486511174787770613804) (lf 1433735) (lf 1433735)) (node (lf 11216124835161333661712) (lf 8486511192379956658252) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1117015867454554264) (lf 74771488571400) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3285391)) (node (node (lf 10268893321) (lf 119858847760436) (lf 10268893321) (lf 10268893321)) (node (lf 105015911211163) (lf 1117018059967381604) (lf 105015911211163) (lf 105015911211163)) (node (lf 61029808136231) (lf 855785094336987158) (lf 61029808136231) (lf 61029808136231)) (lf 7822122132363240767512)) (node (node (lf 53330676293657) (lf 1080990361923141686) (lf 53330676293657) (lf 53330676293657)) (node (lf 1026932878448541828) (lf 137999044313114) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 679987) (lf 882809985267433534) (lf 679987) (lf 679987)) (lf 1080947480969691160))) (node (node (node (lf 1105927) (lf 7822230229749414133804) (lf 1105927) (lf 1105927)) (node (lf 24741897609229) (lf 136352327729216) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698586323) (lf 1130534361105285182) (lf 14698586323) (lf 14698586323)) (lf 3326223)) (node (node (lf 11879456905) (lf 98960878780468) (lf 11879456905) (lf 11879456905)) (node (lf 8855301943827497320592) (lf 119860995244116) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 123710025195727) (lf 7969759126551875895304) (lf 123710025195727) (lf 123710025195727)) (lf 864776894657298439)) (node (node (lf 85231410240267290920763402) (lf 12080463924) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691405471) (lf 1130485978969063432) (lf 106115691405471) (lf 106115691405471)) (node (lf 62129454227529) (lf 972867685371379744) (lf 62129454227529) (lf 62129454227529)) (lf 1008889885857595416)) (node (node (lf 12013887651) (lf 1026922976333332538) (lf 12013887651) (lf 12013887651)) (node (lf 57729259970569) (lf 138000118136864) (lf 57729259970569) (lf 57729259970569)) (node (lf 1728691) (lf 999917871512141912) (lf 1728691) (lf 1728691)) (lf 810733699665920028))) (node (node (node (lf 221195) (lf 837764093523214380) (lf 221195) (lf 221195)) (node (lf 1062944631225090188) (lf 1080983764853276744) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1098997070630109380) (lf 1130525565817438282) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3227941)) (node (node (lf 12147990675) (lf 7527136372163099492404) (lf 12147990675) (lf 12147990675)) (node (lf 3557179428) (lf 9150666041026793046100) (lf 3557179428) (lf 3557179428)) (node (lf 140752589668568) (lf 8191237149027105013768) (lf 140752589668568) (lf 140752589668568)) (lf 1035933476472012864)) (node (node (lf 1286173) (lf 123151745351734) (lf 1286173) (lf 1286173)) (node (lf 141300197695665) (lf 137997836943368) (lf 141300197695665) (lf 141300197695665)) (node (lf 1080994217999302828) (lf 7231979450987862016036) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 1035911484024619032)) (node (node (lf 15369412773) (lf 8412724206189379584058) (lf 15369412773) (lf 15369412773)) (node (lf 981897982156300482) (lf 137999715713060) (lf 981897982156300482) (lf 981897982156300482)) (lf 8121139288) (lf 10469425180)))) (node (node (node (node (lf 1106053) (lf 112160655638556) (lf 1106053) (lf 1106053)) (node (lf 11879620745) (lf 12885491776) (lf 11879620745) (lf 11879620745)) (node (lf 1695823) (lf 138000118366250) (lf 1695823) (lf 1695823)) (lf 17248821441)) (node (node (lf 918828892453707908) (lf 8412670155297269645356) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12819226791) (lf 868424) (lf 12819226791) (lf 12819226791)) (node (lf 12691792317210304249880) (lf 7453160220494521352200) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3162439)) (node (node (lf 10256524826167014998022) (lf 112162266251316) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16711688377) (lf 1035951066711900256) (lf 16711688377) (lf 16711688377)) (node (lf 1099008066820260036) (lf 76972793839628) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 123154362876000)) (node (node (lf 12819095707) (lf 14227767350) (lf 12819095707) (lf 12819095707)) (node (lf 55530505183301) (lf 1130494776001740822) (lf 55530505183301) (lf 55530505183301)) (node (lf 16175194349) (lf 972881985465417790) (lf 16175194349) (lf 16175194349)) (lf 8412724187497681911832))) (node (node (node (lf 4630618117) (lf 125354795368476) (lf 4630618117) (lf 4630618117)) (node (lf 96218878664867) (lf 9150593972437638709312) (lf 96218878664867) (lf 96218878664867)) (node (lf 16175079629) (lf 16845832262) (lf 16175079629) (lf 16175079629)) (lf 3260681)) (node (node (lf 1695919) (lf 8486529189186280128556) (lf 1695919) (lf 1695919)) (node (lf 16174686383) (lf 8486529206778466173004) (lf 16174686383) (lf 16174686383)) (node (lf 51683154083914) (lf 738665110377365512) (lf 51683154083914) (lf 51683154083914)) (lf 3187075)) (node (node (lf 119307280507017) (lf 8855446060660679245876) (lf 119307280507017) (lf 119307280507017)) (node (lf 1126004372998013082) (lf 136354743648356) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1108016365720846502) (lf 7969849206241004863510) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 9150287705672744402968)) (node (node (lf 87046201075363972919787536) (lf 868406) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12027628456416746422278) (lf 1130500273828397082) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 2007267) (lf 972881980096708670) (lf 2007267) (lf 2007267)) (lf 136349643374616))) (node (node (node (lf 581639) (lf 8486313016404165951532) (lf 581639) (lf 581639)) (node (lf 24741830492172) (lf 1117004865827602504) (lf 24741830492172) (lf 24741830492172)) (node (lf 1728707) (lf 1130522266879852612) (lf 1728707) (lf 1728707)) (lf 3293463)) (node (node (lf 1812127763) (lf 1035926877187260468) (lf 1812127763) (lf 1812127763)) (node (lf 3557187603) (lf 8855446078252865290324) (lf 3557187603) (lf 3557187603)) (node (lf 14967070927) (lf 7969786148149640167432) (lf 14967070927) (lf 14967070927)) (lf 1116978478555529244)) (node (node (lf 102815008792731) (lf 102259413696566) (lf 102815008792731) (lf 102815008792731)) (node (lf 105565935485086) (lf 1130494775062216712) (lf 105565935485086) (lf 105565935485086)) (node (lf 61030076801067) (lf 107764488110112) (lf 61030076801067) (lf 61030076801067)) (lf 837753098406936600)) (node (node (lf 55528894341157) (lf 1116994970222919738) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829174317131) (lf 138001863180320) (lf 58829174317131) (lf 58829174317131)) (lf 2007253) (lf 8412526031313100505116))) (node (node (node (lf 24740152582149) (lf 8412580083304722071596) (lf 24740152582149) (lf 24740152582149)) (node (lf 3288719399) (lf 1035951066443415624) (lf 3288719399) (lf 3288719399)) (node (lf 122060287918230) (lf 1130534362850115672) (lf 122060287918230) (lf 122060287918230)) (lf 3260711)) (node (node (lf 14295474329) (lf 105565196386356) (lf 14295474329) (lf 14295474329)) (node (lf 12416622757) (lf 8486529214475047567450) (lf 12416622757) (lf 12416622757)) (node (lf 6778806339) (lf 972852292208869384) (lf 6778806339) (lf 6778806339)) (lf 112159246352456)) (node (node (lf 1946370060) (lf 131948912115766) (lf 1946370060) (lf 1946370060)) (node (lf 140750441922736) (lf 137998104789004) (lf 140750441922736) (lf 140750441922736)) (node (lf 62129856929839) (lf 1071946878650482724) (lf 62129856929839) (lf 62129856929839)) (lf 10201137176)) (node (node (lf 125906229436549) (lf 9150611983537613340730) (lf 125906229436549) (lf 125906229436549)) (node (lf 119860593516738) (lf 1130534359360454692) (lf 119860593516738) (lf 119860593516738)) (lf 1153058410315284664) (lf 837755299711893532)))) (node (node (node (node (lf 1204359) (lf 8855392004271011168284) (lf 1204359) (lf 1204359)) (node (lf 101166882275492) (lf 8855355995265201438784) (lf 101166882275492) (lf 101166882275492)) (node (lf 6375989319) (lf 138000118644778) (lf 6375989319) (lf 6375989319)) (lf 3195139)) (node (node (lf 385055) (lf 9150539918246993887276) (lf 385055) (lf 385055)) (node (lf 1450033) (lf 8412670172889455689804) (lf 1450033) (lf 1450033)) (node (lf 14564368537) (lf 6493947543058389352456) (lf 14564368537) (lf 14564368537)) (lf 3342663)) (node (node (lf 10671562903) (lf 954862084163272756) (lf 10671562903) (lf 10671562903)) (node (lf 1531963) (lf 15033253984) (lf 1531963) (lf 1531963)) (node (lf 1099008066820014244) (lf 693636812966674454) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 15301927012)) (node (node (lf 14966841503) (lf 1035951066443415606) (lf 14966841503) (lf 14966841503)) (node (lf 125907840311491) (lf 1130507970141470742) (lf 125907840311491) (lf 125907840311491)) (node (lf 16175177905) (lf 118759604551750) (lf 16175177905) (lf 16175177905)) (lf 123155503644696))) (node (node (node (lf 11074084997) (lf 1080949679992946716) (lf 11074084997) (lf 11074084997)) (node (lf 837765199746654370) (lf 125357211287616) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 131956429406412) (lf 16845832296) (lf 131956429406412) (lf 131956429406412)) (lf 3244301)) (node (node (lf 2214731789) (lf 8855473077860397006892) (lf 2214731789) (lf 2214731789)) (node (lf 16174686381) (lf 1035940071595622476) (lf 16174686381) (lf 16174686381)) (node (lf 120410684874907) (lf 8781388844198808289288) (lf 120410684874907) (lf 120410684874907)) (lf 136348502523915)) (node (node (lf 972878684850667656) (lf 1026919678201331764) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 35738356244535) (lf 9150666050922397696102) (lf 35738356244535) (lf 35738356244535)) (node (lf 1108016365720846502) (lf 999881586957139990) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 774702705905336344)) (node (node (lf 2885984291) (lf 7527136375461634375738) (lf 2885984291) (lf 2885984291)) (node (lf 48933166964805) (lf 137999044624410) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023651) (lf 107759119417412) (lf 2023651) (lf 2023651)) (lf 7527046286976412385308))) (node (node (node (lf 1122313) (lf 918828887084285996) (lf 1122313) (lf 1122313)) (node (lf 95119232770189) (lf 1026937269984591944) (lf 95119232770189) (lf 95119232770189)) (node (lf 1744981) (lf 138002265882694) (lf 1744981) (lf 1744981)) (lf 3277083)) (node (node (lf 1728659) (lf 7084387492795500675124) (lf 1728659) (lf 1728659)) (node (lf 12148170915) (lf 1026937270387376212) (lf 12148170915) (lf 12148170915)) (node (lf 53332690018337) (lf 972878683709308936) (lf 53332690018337) (lf 53332690018337)) (lf 1116991672695062580)) (node (node (lf 120409073885339) (lf 102261695397942) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738289045536) (lf 1130507969201946632) (lf 35738289045536) (lf 35738289045536)) (node (lf 60480320782378) (lf 107756837699616) (lf 60480320782378) (lf 60480320782378)) (lf 8412580072309605793816)) (node (node (lf 12148056227) (lf 112162668904506) (lf 12148056227) (lf 12148056227)) (node (lf 58829979607107) (lf 138003608223776) (lf 58829979607107) (lf 58829979607107)) (lf 8121147447) (lf 98966515908636))) (node (node (node (lf 81000833945388945089052676) (lf 954857684640268332) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228243499) (lf 15033172040) (lf 4228243499) (lf 4228243499)) (node (lf 135254830104726) (lf 630578716770140168) (lf 135254830104726) (lf 135254830104726)) (lf 3195179)) (node (node (lf 12147990661) (lf 1008905279020531764) (lf 12147990661) (lf 12147990661)) (node (lf 30239992635415) (lf 8855473103149164445786) (lf 30239992635415) (lf 30239992635415)) (node (lf 15369789603) (lf 7969903241739952013320) (lf 15369789603) (lf 15369789603)) (lf 125353386082376)) (node (node (lf 1302559) (lf 1008918473160097846) (lf 1302559) (lf 1302559)) (node (lf 5033730115) (lf 1130500272888872972) (lf 5033730115) (lf 5033730115)) (node (lf 132507192058063) (lf 972868785957175334) (lf 132507192058063) (lf 132507192058063)) (lf 918817893981454360)) (node (node (lf 10847144912192639614982) (lf 126456320278586) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 42336164282380) (lf 1130507971215212582) (lf 42336164282380) (lf 42336164282380)) (lf 2056411) (lf 8412580074508629049372))))))
set_option maxRecDepth 524288 in
private def p30440 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xed430088a706b13aae06a80d71cf62ed2754c0610006045274bce9701453a9e03e82a71d4b18f4751c6b90d113a8621280b8801300241058e9f8c06180474ec37906a13a6e35a86529d33181430185a29d2f19341558e958c5a1a3a749c00707713a4613d8e5900a6015c5d14e6b80de01c45da4e6182de3932729c0530062030c09380610146394c3184009852e002402e8b038b8a16f429a8206914f065c0cd819f02fe303c5da8b99183a2f3c13d806f00a6108c06380a30c8a1874343827b0c020d441ad82ad045b163c60f4009804a39ec014801b0c0a0a5c728826b076a180c30085ff06a2391c1ac835b012a024405a817f033e066c1fc816f07ee0de410985a3001208b45cd8b9517222e945d4824b0ab212cc453422d80a639842ac88c70ab210742ff822d04962ec45f98bf50966163c581422d97a22edc5ad8127018608b2004c00917313986140807118562fc45ed8c6f0496031c2118e5880132f3c6078bb5183a3064063827b00de035c21184b3001139463008e90876b18143008e51076a398414b8e6b04d63a460e682469d1b14841de4e798c0239e2730ce611d193a3e14983589d1b3a346198e6b8c0239ac1a84e8d876a303472882490c0a180414f826b0526091c0128e7b179201bc7468659018e2f8a746c6010526091c0108e47082e392c05c819f18f5196613b80550c023a2472c43b5876a05fc32c8e5104be30840388263186609d40cf8c7b1c96066c5d6805317c6031c05186450c3a1a1c12482a71d171804744c35b06a10ed630083b518830a5c1ac43b58cb239441318c3318822dc4062825f184230340e08055076a05bc7418bc9008a391c049827500e20924300835106b60a9c343861d0822101c30d867d18ba31cc118803306fe051400a43b597c60ed46208b70876b1964728825f184239c414b8c0d038202bc1318c3304ea01c4300835106b60ed2620c2191881397635b86708cb32e3c7288e8517c602fc03686050cb230841378e89033e066c0cb8c7b175a2f2472e81271d1539760298e4b1cba39fc051827d04123032744ce511d0a0a343008e889d17085c5b84e899cd60d52743c6b90cb519665c78e511d0a2f8c05f8e5d051a01b412486010bfe096c1238bf7004a00a401a8e7b179205c403e863b0c3a19647438355016a067c0cd83f718f62eb463980d709660542743ce511cd63a16302860104da09c4149865e8d4709c432fc1c7048d18a635b869687c31ae4323400982a2196c32f86210c52191c35180a300120f82728ce51188108b602980710c0239fc051822b045a280a73fc0d700a639fa741c6010bfe05a2728ce63184218047288059015a02bc5b8835506d22f8c7418c329ca318047288c331cf30da41a84e519cc63084728824b17ee39e45f1821916e23a0e02880c71cba09d40388e71033e066c0cb8c7b175a2f24725812701ae3a060518e7f8c9239f63128653022d39ee0cb8e3e9cf339447318c2100e2180405480b304e60a5c1468c0d18660704125824d17ee2e3c022809102de0d441ad8be3076a08645b843b5876a04940938bad01b2048a1dac0c71cba01540d886610cca187431286450ce218d405181fd00ce0ed46354e778caa1abc33b4e75822a018432886b70c6139467318e51184139ae1b48c409ca339941ad8e6b1cc201c473880a9016e09cc14b828d181a30cc02a8e509ce7101c1f94e718c020d62728ce5117c539be31686789cdb13d42ad4e6b8b8e16f40cf819b08fd39a633c8e67814618b43264e658c020d4272dc6010bfe396a731c6010526090a730cbe31cbb05fc30085ff0302060c72e4e5f838207ea72ecbad1792396e070816c9cb30a9c72bc0a31cab1a1c729c6b70c89394630085ff018e0a9c343868d0c3a18a432286670146392c63d84db09ba06d40b78e4f02d22f22727c16f02e22e3c726c0430121392e20f8c6a9c93180405680af06b1391e30080a71c8b02a41ac4e4388da0432720c1ef1c3d38fe30085ff02d938f62e385bd08f50d4e2e285bd0a6d0d461a980b306a138ee2a985ea9c73175c24e85f89c6f0b1c1bc4e358bba152c2f54e338ba618342fb45f58ba618342fa4e31839600aa25cc44b097138be0d483629c5b174c2fa42cd8c020cd419b82e304810ae616682b90171141601280270a0938ae0e8829504810216042817c9c5317142db860a888f0a44120443f887e02ac2234e278baa11ba712c019004e0eb20e4c1c9038e0ce2711c3350672071c710c2930481387e2ec830b05f117f630785fc9c3b0aa470dc6711c331adc34343398c020ce270bc0a70156136a70ac69b0d5e1952709c2dd05f13846058802a839707240e585d09c1f17942fa4e0d885e02e2705c6110bf938262f185fa9c0f03640844e058ba617f2701c427088938063008a0288fb11f42e084769bff13ac3054dfd884e111405384da9bf72d9c2598b6c9bf317640f7851e9bef185c3054df1870a37c26fac42709b537ce02c80d100d537c6201842507dd37be22b84590b9e16e417c81f783ee07940154ded8bbe124c2f74deb87b612da6f4c2950485379e0e6823e9bcb171c2dc8de38ada182a6f0c3db0975377e07381669bbb177c2f74ddb88a2114c0154dd98bde16a417545778aea15dc0514dd7854616526eac2d9067e0c9a6e9c1cd0522081a129c2a304a5) (q (ReplayFast.packedGroup 6 0x14bc06381831cf60ef434c8e6b1d9d196630085c70b7a0d640cf847e8c4b180460c8c050526090c1238249004a2f6c73d80c703062f041ac806f033e19642118c6e85ff3a7c0388621013200241da86050c0617142de85a30a6e3be45d58ef70c4a060c06382ff084231a277fc5ff07e6101c5c34ef99816163c601852516713b9e06380c516a520ee04c8009076a3b9c41d85591df2031c3124ef9876a20ec2ac8ef91d3e3b9c20e80730132002417f81830c493bf6300831506a1189630286030b8a16f42d185371dee2f8217fc05504f6180432c80a30496192431286751cbe0bfc1a88aff86160bac4a7483b9df23a7c7738055076a1074039809904f620ec7318aff179e060c05186490c4a19d477e8b590432307c5f38527037a07f277ec0550306028c32486250cea191430e8631024e01840028c1f0a4e07f2765c0a30c921894329811a95ff398c765483b9df23a7c7738055076a1074039809904f61814124883b04d6086460f8b590b1e031472b8183179d20ee74282491df23b9c1da841d00e6026400486050c0618042ff85c50b7a0a4c12380251cf63bec32c80c7175e168c29b8be10b1e149c57f883b16720f6c0478ac09df7060c0c48bae9df33b9c1da841d00e6188404c80090c023be45cc82930486091c1248025172639ec0638b910302196277cc5591757181430185c50b7a168c29b8bab1def163c2938b389deb092c5bc4ee780122f341da8009013218845cb8053083a01cc13d8601018e060c05186450c3a1a1c605858f1dcd3bce6028eeb8a5e317a310c6211dd63bca752cea5010118f635c863c9caf395c1544ef380120ed4778cc030a4a302a777c0c11ddb39cc5bd4eeb8c420ed4774c52f0a4e31a2773ce8905593b965d98ee38a4e2f1a76dc0c717993b4e0668ed1808a0242765c0c7179d3a66038805503820f9411986730d7219fa70ec05507c9208e0638bda8c4300242e285bd0a7e208c3108ed7045e2cf255fc6011d862ce2310cecb104601c40048eb50336396c1da809904f62afc5d981c107ca19cc310867f046615647398bc0957f181441182291da209ac0ea81eb1d96002475a85bd0b8a14fc1da809904f603347398e99157e3b4c76a8e1c9da7163c6384abf8c0217fc2ac8a8b13f62bf459c8b250292163c2888839072e023c55f4e1d980a2d9c1f280c51c393b4600485bd0b8a14fc4604ecb9046002475a85bd0b8a14fc0cd8e5b076a026413d8e851da23b2c0388b7b16ea2ddc1f280c7030239a2768c421170e3b2e12688c09047002475a85bd0b8a14fc0cd8e5b076a026413d85ff1db63b2c5fc8c1716b210840628ed116fa00bc76983c3182a37c460c8b7d176a39ac2ff817d179e05c4770883907b6208a770c18102e2028c03f8edd8c8a1adc31d4ed19dba3b6c7658b59182e3b441e18c151dbf0334208804701293b7676d8ecb16b2305c3028e8504d607ac7688045078e0f0c60d8c15082211b41d94edb81a23b5276cc03b01211f163e287d903ae20c276bc60113fd20ee30085ff15fe27f40a4883a9dab016c01e812f00d53b4e017862d00ca07f431880130c3a1a5c1dc4e73884a39ca749c41d0842317a317c69f014618bc327462d8ce219e430e862d0c621a747494ed180123b2c75a83b5013209ec5fc8c1716b210840628ec1016e39cc60c838107721a5c34e861d0c5a18c433c8065000a07f2767c6251d9b19240514ecb83363a3a764c0a30c8a192430e86250c621a64749ce9300c93b1e35a86989d83066c7384ebf8cf21ab434e4eb580aa015c6014eb383fa3abe0dd824687cb07040fe409980120ed45fd8eb31d6a026405d8ebf03363a3c6078ec1007607040cd8e5b176e0a1475786730cf2188431683e50d3a30bc762c4271d6201547398c2b1d7b30a475cc52f1d793abe14280551d710f96758867f0d423abc7398c2b0ab212cc11983e504920fe404a4e738bfe39ca75fceb51d7e3b065ad80c317a13afe00483b51d663afc7478eb50176308c01d8bfb181e18142e285bd0b6a086429b8c3117d2146413585271d820252761c22f13f93b062088407184e30ac284855916493afe5cd8eb50176026475983b51d6200245fd8285016602d40cb8bb717a2035c0618b5b1d3e0864618852700760154302860117d206f40fe86730cf21884316861f0d3a3afc014837b048e00541358039012a10446134ebf8bfe0fdc6158c291d7b0e041de4eb5876a3ac40048bfb050a01543008eb5016605fc0cb8bb700de028c32486250cea30c429381fd037607041238c0e9d6b00245fd83b51d7e3af475a4e8f8c023a3a75fc60100de01c45db8c0f1c7e0a4c75dc025048d3ad6758828500aa180405186490c4a19d41ac8293181e070475c4eb3876a3ac40048bfb050a01547428b7f1cc601b46078eb31d763ad40518ebd97a206040c18bb71cb62e6a75dc1c1050a015432486250cea3ae60fe8eb78a4e30c2759ceb316fd3ad6036817f01463ace05f8bd09d6310846144eaf884610946158c291d3b15641c084b307cd229e29783ba8013180414b800902fe0d62004c3b5114e002430186011d3a0a0403882970c02082c109835106b20d6c0cf819b1d5e3acc7588b7716e62de47298b4c9d672f445f48b5b1ca62e6a758c071049a03047484eaf88463ab62108c64914f00247428e63052e) (ReplayFast.packedGroup 6 0x31927b3c05100660f3c0314f65850e30827b1cf310b1a305c6148bd9188a09fc0628f6186ba0ab27afc1991cb63d762de85c708fd3a3605a80b3015a17fc62383f7188a00a41bd8e8d040d3d6e1e183b89d5f02cc3008e5f03f63abc5cc4f598166180472f81fb1eaf3abc5e74e7580a23aa4356867903f6003c0028e749d53014431c86571d513d562118e4a9ea717fc4cd4f519ca22eb27a7c25d16e53d3620f8ba29e9730941808b9a9e9318041468afe9e8f035c0c48071064a0c040a781151d36197232fc60117d2197c6074f439e862f2279dc1c71e753d1605b84449e870c946104f4187ee30aa79fc28917f13b7606c8ed68d3f1a5434f425d8c0209741214ecf9dba028a741c17f1d063b3a79ecc0f064a30925c0c16f02e2098c5c04f3b8c02096c1224f1b8c4a06c25d3cf1b174d3ce6192814e9e6f188431f411581ae045257bcaf707b62ada79ac07104613c8e79180a29e670a241234f318c023cb2797c0510186060c0d881151d361992768c48109dd098e06582631da13cb60e68291048d1a161e18bbc8c571a1400a86ad0c553c8e357864a9e373c6c5c9812d169d3c6e095812916a52e9e5d38bdd024e2daa728c59d0b0d38662b8853e948b112c246846291872eec72d8b9e85ab0b54176422b8bfe180411588c3148a386472d8f1b184a2e7c0298bd5018e060c79480b3016a06646258f231826091c728802917fe0fdc13b8c4700e6106c72b858d0b0e3c867908c4e9e47031c03882751e46313c2c3858d1cae3cae20f8c449e47108c7914f298bfe1804793c0db02d93c961fb8c469e4709d403880c71cae3c862c78c4c9e3f082c61a4f1d848e304a78dc6031e2e0ddc74f4e19948a2eec70c8f1786b629047004e19845629145dd88c711862edc13c86030c0a3a7c1b98f1b176a39ac78b826b176608640e08b510466031433ec67d1c320a9a78dc603118629145dd8e9f06e60c2c1148e01129e3c6616a832c9d3f180474f4f178c0a231c135820b17713bde02a86011cbe07ec7578bb49d3f29044e24a45918608ac77d8bb7148a02647878ef6948b0abc78786051ca23a7c105826a918708ac4618efb0456230c300835106d22ee2461ce0111863c64520c9b7067e2922461cf17053e31341b085c50b6a085430285191186083c2de887914760afc52285410a762902461c2bb062e0b2446188b90a9a231278bcf171e330aec4634f179492380461a833f136d08ae1158e009e2b30d4105820f17da092c6124f119dfe311a190c60106412fd60e3824495ff065c1ac4321848a090c01280b31c7d08ae1158321065a0b644db432b842a0dda190c321067a16d42e485c50c0618144db833f14920cac70f894f15fe0c5c5a4837705922d1c28c8b3103ae15345fa4aff8c060dd2195c60306ea075457f42db8a8617b2115c32906560b6c16c82d504563c4478a8efb16a22ee410d8219176e092c5d84f1597762d7c78a8f1317053c56127824d17da085c6124f119e222eec5ea8e5b173e030c0938f149cb7065472d4f159e2a014403086310d6e19c472f8bff1e262e0c127824d17da08246124f138bfe18047894f158bfe18040178b831e27036c0bd816a9e23014403886011e1e3bec7888355016a05fc0cd819f17222f145d780c3024e045432886550d6e1abc318864b0146107c20d8abf17813c465dc830b11b13c3e14d8f0d851a0262785c29b1ce13c2620880949e0b2ed42ac8bc09bf737ec5a842af855e3a7a781c5c50b7a3bba780c42901713b0613a827717f13a7e14f8e9e855f398c14f860101320a6c7608e71016a05fc0cb819f0b16161c735858d1e02084c773835106b60abc34586b50c6a3c145cc8b4f17262ea413a80511e06395a782cee700a63c145e78bdf17b209d420f8e569e0b014c78382751cae3c0c6328b6d1e0a31e2783c05316b2307c60b8f05824e0f240334f03883e106c5b28abf18bd3c062e285bd0a753bf60648ed89df7036c73d4e4d814e393277cc0c716ed3bde2e285bd1ce23bd605a8eef8a76162a76bc05b0336048a767cefb172206045c943e181460f8433f4ecb8d6e19f232cc6591dea2df2748c4e908f52afe77f8ba3005e049c03048c18bfe0fcc77f83f9107700bc03f465984a209345f346258cca188635a86348c3b108460142ff80a63b2a04cc60106a21874004883b180a0ed404c86210c4a2fe40388c03084216f42e2853f1dde2e5c17f86050c0618041ad8bcd03063a442d18c0b045e163c29289fc8c3b3a7c17f883b0c420ed404c80090c0a180c2e285bd1dfa187410c85a30a6e19645d28b6718e2163c29387ad024e2f6a32ccee90cb223047398e8490470b5417546599dd218945a0858f1dae08bc60f461d85fe20ec04c8009076a181430185c50b7a168c29b861d17e22fd4312858f0a4e09ac5f38abf118118762e285b50c0a1464110861d0c4a09ac32c858f0ae6307c12588c08cb3232c1258251182e2df460f852f019200ec59380950a12102c60a46258c0217fc767461d837a015413d8ef318e218940fe858f0ce21874343882305511896124824b1cc6306217fc83b0c4218042ff82ff0c4a2e947678b988c4b0bfc41d8621013200241da86010bfe189432c8bf91d9f0a4c123802907ee2eae05a83588cb317fc029827b0cb202dc14983f7182e2f3c013837b0842))) (q (q (ReplayFast.packedGroup 6 0xd1a1afcf5f033a2e440378b93018602cc300824304ba09247b78b72868b01bc141817f016a02cc2ff86011d5e19e433886750d5a1adc35a864d0d0e1a440518345064a2e641238243005209241fb82a7174a2e6c20e8f50869310845ec4001800215e41af8b8105060c04328834897d702d4059858b0b0e14842c68beb04010d261418f5f02fe02cc77b86750d6a1a441a44e7d816a02cc7284b81970200045ea4e75850a014406280a30c8a192435b86b50d0e19d415681fd0ae6292270dc277016a02cc2c585870a4216340fe8beb9c360ab25c0c0b300020d7c2bc80b51cca2e0413b827d050a2f445e78be31cc60b0c2c34b81816a02cc028860117a60da45e880c511be2f8c2c585870a421634156868b0d6a19d40fe83e51ead237e2b8809886bf00047af88df0cae0d7c5d74657833e2f521afc0b30226000446f8bdf06b615e405a86011cca195c1af827704fa0a145c08f4a86bf3c740288beb03fa19e4356869d1cea311c20d835e9ceb02d42ff83f7188a0dec20f83bc97d702d405985210b16313c2938c4c86bf01bc0bf80510c9a028c062835e8caf3c7406b817f00a22fac32b81fa97d702d4059860104ee09f41428c251703304c6278243057e161a32bc6790d5a195c08d48df8af200047af8baf06020a0c328c0d702fe014408d86550d5e19dc7ac457980022f321a0c5ff0c023d4c19f89ec83ff17fc519400183fe0d0400085791cf22ff22bcc341016a02cc2e285bd1dde0262000c1270186014400086650d6a18d43298061024e05fc0288003022d000646f8127018605fc02881b102de2e0432886550d6e1abc31886870c9619dc030802d00020014017803317d605fc05a80a7016609dc15382ad014607f4124858d0af202442c38b8e97d7029c5bf8f7f184d2e060bf80c3024e06c40b781b717d6180c300835111be0de40cf8f5f00a22e045d88bc509be2f0c08b80d500920bdc09e810697d7180446f812701863d7c0598051107618c431a86b70d6a19443458b81176e09dc15382490496090c5da4b8182fe035c08b48df833e049c0618f5f02fe014473c8bb9187a035c46f8beb1f0a20ea46fcf5f177201bc09380c302fe02d40288f3b170230440d88e7f04fa199c05186af0836107c32088c1187120ee0288f72868307fc09380c31ebe05fc028834111be3df473a8bbb184a035c08a8f2f0ca205bc0b886b710762e0c318806304c600c45f64e7582fe0d0446f812701860a0c73a48df86823d7c0ff8127018605fc059805117662ffc06b81151eea3cbc3298b7b02de1ad43488e4d1f062fe413f8343864a0d121a0cf5f03fe049c061817f016601441a08bb317fe01bc06b82fd1eea2dec1a1816f1c9a09247c18bf904fe0c9446f826317ca06fc1188e7d0d01237e7af8bb317fe2fe41928bfd0c061814300837704d60bdc17688de9f070924028825d04be2fec5f2827900620a9c0308f798c421a2a1a1cf7516f63d7c5d981ff024e030c0bf80b300a218040d88ec10cce0d0c19286af17f21a34121825d04920a9c5fd4f759ebe2ecc03781ff024e030c0bf80b300a218040b881b11d82199c19286af17f219041218249005e01f2760c0d700de3b021a0cf5f024e030c0bf805106022eec06b834102de3de40d8434186023e0a0ffc60106b607fc1a8834106023dd47c1c83b1ebe2eec06b8127018605fc0288f8300c63e1631886b70ca2045a7c1c0a7005a00bc0198b831efe310a78ec0b30c0206ec0e08f1c907720ec62183c3188920ee7af8bbb01ae01bc09380c302fe02d40538051022e194435b863b0cc23e0c0d984dd08820fe4208883b17053e0e053817117063e060218f7f8822024a7bacf5f0c020d441808bbb01ae049c061817f00a205bc7ba81b31ef339f43324f759ebe05f4300835106022eec06b812702fe02d4053805109ba045c32886b70c623dd462283c3088210446214f75824e030c028806686830d6c30081ff06a2049c7af817f00a22ecc5ff806f01ae0cfc5fe875b068205bc760c14f1d5339f432e43419ebe2ecc05386010ff205c45bd8043027a024c603841118020f344ec41ff824e030c7af817f00a20d040ff8bb300de045432886550d6e1abc318864b1d52028c7608be51ee700c40304ec18186029c0288061005a00bc5bd826301222fec12f8ec09edf00bc7bc4ea9816a02cc2e285bd0c3a3bbc60641ff824e030c7af817f1efa3dbc5db81ff17623cec7b98bb483ff049c0618f5f02fe02d40598051037a39d475482850d5a2f2433c81fe9edf05fc7be8f6f024e030c02881150ca21adc3188f7516fe00bc0304f7d824e030c13b8e749eeb0144093817f022a195435786770ca21adc31880c3016a02cc7ba8e7500c20a1400280311eee07fe0ff8f7b8a42162a7bcc17100f93dde6108f3b17ed3dd6093817f01863dce13e8e749ee3162c619434186823d7c0be8f6f80a2049c0bf8f6f022a194435b86310caa1abc33b8127018605fc05a80b300a239d4030827704fa0a1400280310cbe07fc12e85210b1630827b7c12701863d7c0bf80b31cea09dc13e8bb704ba2ed21a0cf5f02fa05bc09380c302fe01445d9806f01ae045432a86530d5e1ad4325865d029e05441a08e7318090d06037817f096630240cf8bff1e2e0d041ee80a29edb09fc13a8c249ed73c4c5bb4f698832) (ReplayFast.packedGroup 6 0x14431a82ab18d239545c684191ce631c231ac2a900be093413a80010b1a3d7c7988e6b02fe014431886350d6e1ad4322868b01463d8c7b084191706392e7398c468d13049c5ca820b17390aae053805100ce3d9c03083c918a600b47848b8680bf000432f858d1e62017c60e819f033a3a2c6098b991ec23de478342a98c0a000432f858d1ebe3cc4735817f00a2392c1368e730552307460b8c19033e10647458e56855318140008f311c9609b4739865f0b1a3d7c735817f00a209d4344819f05520aac1ae8bbf1782106474b468980023d7c7988e6b02fe01446328c6f0832395a155c2750c0618140008f311c9609b4739865f0b1a3d7c735817f00a217fc300837705520d741928e97055627044e2868b0d120f7435a86b918e2317c31a867f079208c400280649c97000432f858d1e62180c15783771d160aa41ae887c855301446258c4d188a06741e48b9f0552049c34780670d5a18e2436c35d064a21b232fc0011e623d7c05a85ff0c0a197c20d841f1c96305c62f8c691ce637c477f817d04da314c0b8824d079e1ef232fc58d1ebe00047988e6b02fe014432f8e8b0146399432286b70d0e3d8478f4e8b9eda09e46094e658146395c32286b70d0e3d84609824b17d9197e0008f5f1e6239ac0bf80511cca0d6c74582750cbe028a745c00103363cc40bf805100be2e6475581271f0a3c1a72acf31183e09d405186450d6e1a1c7b082ad1d163132727ce6b176a070455f4e4b883e2efa5c8c0c50b3a2f42000c0b501663c0c00046f581460d7432fce5505590d1615f8242800300040cd83450aef15dc142828717fd15de6068283189d0d162bb800103360d147af817f01660144300865f181a2f245f18c4f18f6392c03780a30c8a1adc318866b0dea308412382430376071c1248bf700622afc03281db0a8a31f237acf5f179201bc0bf80511c96028c32386b90cfe196c05a80a70bfe0c940e082310492393c0a78153000612cc63983f307f23b84348ce73171d197e2bb800103360d147af865f1812312c5e28691183a0c947568691183a07047af8bc500de05fc05a80510bfe028c32386490d721ad433f8699046a156463783f718ca0dec1c2852f1eb63162348cf5f178a01bc0bf80b5016601442ff8601048e00a40dd83f718de107455f852f18c9197e2bb8001033605fc02885ff0c06108c77183770d221bd403780a30c921ad434c8b910cbe2f345ff8c051dee2fea73ac35d1465197e73a860303360ddc05985ff0c0206ec0de8f1d048e197c5e78c191def0d742598a329ceb108c0bf805100de028c32586af0d56180c0cd83771e5e3bdc73a8bdb09660d02797c42302fe3abc6234ef79cea0d7477b83409ceb01bc21185ff146639d477bc4b318551bd6301800103360ddc2118f5f02fe02cc3008bb317762ebc5db8bb506ba091c37a81bb1ce91a46301800103363b8c1bb84231ebe05fc038869117662eec5d78bb703820d7473a4ee3884615dc7af817f016a01442ff8ef704562ecc7718e6b1e0a028c1fb86491dca2efc1bd83850d6a2ef434c8f5a9dc73d7c0bf80b300a21804123825d03762dd40368ee3157d3bde211857702fe014403780a30c92192c35a86af0d321aac3488b911dee3abc5ed4ef7884615dc0bf805100de028c32486b50d321a445c8864b0d5e1aac32286b70c7602cc3008ef709663064121825d04923dbc5c44ef782fe132a757c4b3099539fe2ff8c1909662c025c8c0b5016601442ff860107ee00a41bd8385048e30545fc8b81182d1a46211857702fe014403780a30c961abc34986490d6a19d434c86450d6e18ec000819b016a17fc34883f307ee0fe41bd83851ce62e447578e7f170e05c44604eaf80de30045bd803302e201fa73fc0511cd314bc1f24b9180a22f345ec8bd7170314bc7ad469182fe17fc3488651188d1a462ff8601064a27b41a58a03096612c42ab8c050af30c0c17dc2fb0b610d7e2ff860106be2f522bbc00103360d147af80b30bfe180406180c5017a2ebc5ea8bdf17c62f445bb825d1ce62f3c1afcbdb064a156425989ea80030d140008f5f02fe02cc0288b91172e2ea4037835f1e9a15e45cc8691175a0a142bb8abf018a02f47a78b9a8d2300047af8b91068a2ea405a8601016615e45cc8b9704863d341af806f02fe01442c585870a421a4455f8277057e2e6a55fce6903f915e6000834517523d345cb835f1ebe2e44037817f016a02cc028827d0af22eb42c585870a4207f433c86ad0c9a028c348c0c50b3a2e6a2bcc001172e09f41a28ba91e9a3d7c5c885ff0af22e94328c4b30c87156458345799ebe2e44037817f016a01442ff83f717460dec1c2852f17420f0c1dc86990d6a192405180c317250d16000819d172e067c5cf8b93016a02cc1a2835d1e2e0d045cd8f5106be3d7c5c8806f0506030c0bf80b500a215e433c86ad0c9a18e405183dd08422afc5d24579850615dc0fe4345800206745cb835f033e2e7c14180b5016601441a281fd0a42162c5d685778a5e2e8a1afc0b30c0206ec0e0824717310d160288001033a067c5cf8f5f17222e5c5c980c3068a01bc141817f016a02cc30186790ce21ab435b864d0d0e0d7c7a58377055a3a7c2c685770b0e2eb21afc19d00023d7c5c88b97033e2e7c141817f0cf21ab433a86b50d22190c1af8b99064a)) (q (ReplayFast.packedGroup 6 0x39540a28bc9176a39f414080a2828b209452680011e6217fc3008145029a27ac0a8819f1826313c7718559188d054674e8f5c829b051474e882502fe01440a68151033e195c70a8b9e82a33a7472a8a4d1ebe00047988e6b02fe01440d083b502a2028c140869b01ae2e620a8cba1029b3a7472a8a4d028e08b40cf869b1d5905160a28e9d104a39545268f5f00023cc4735817f00a205340a880a31d123d720a8ce9d104a017c7af80011e6239ac0bf86470d72196c0a880d70c5e2e7a0a6c1451d3a209472a8a4d1ebe00047988e6b02fe01440a682a901461a6c744c19f170b304c1408c4e8d3700047988f5f02fe02d402885ff03420ed41408bcf173230742598b85183219541fb86af06f60e1434d83b707863052154c82502fe192435a8653174213240cf8657170a0aa25d0c6450d6e198474e805f1ebe05fc30081a11cf22f4c5d081271d1206c25d0ce9d016a17fc5d484b3174a0fdc749838517413a764128e55149a3d7c0008f311cd605fc028811303360aa46098c4f0502028c32386b90d423b8c74e8c469dc73d7c0008f311cd639540bf8051104a29346278c130502028c05a85ff07ee3a4c1c28c42828b0514116819f045a066c7ae4ead845a066c02f80011cf239547af8f311cd605fc02880a30c921ad43298bd3170a2e72116c16f104a3954526805f1ebe00047988e6b02fe01446098c4f17aa0a040b880a31706191c1318e4d0d722fb4124861f0cfe08b2755c0a30c8a1adc31880649cfb29347af80b50bfe3b041fb8e93070a2ef2730c3f907e52e160288127022d20967af80011e6239ac72a817f00a2293474b80a30c961abc35586490d6a194c32286b70cc22e147608e6118322f3c4128eab0c8a1adc318805f00023cc4028816f04c62f9c02180311d5a39f460a4e61949a2e147608f5f00023cc47358e5502fe014474b80a30c8e1ae433f83251dc608c41248e609dc729347af80011e6239ac72a817f00a23a5c05186450d6e18c402f8005187e0f240324e61949a2e1476083250002017c7308ec9879230fe1078c3e9cc33d7c0008f311cd639540bf8051149a3a5c05186470d72196c32286b70c62017c053820900ca000c0178031029e39845bc4ec180023cc47af8eaf84563c145e443e78ab20f9a756c0a71efd3aae7558f5f00023cc45da817f00a23ab2412c0011e622f3c7af8bb502fe01445be817d02e2209460e8ead833a2e6409381151d820cfc0d848258bfe12cc4124eab9d5e307274bc27f1ec92e1672a8a4d1ebe00047988e6b02fe02d402885ff07e6100c73983f9170a308460a82871d26028a5c2ce551ebe00047988e6b02fe014413f80a31d262ef45c2802f1dc22f5a749c6450d6e18c40288e8d806639f61e180649cab29340008f311ebe05fc0288421083e0aac5e48c21076a31ec7398c4f033a2e3c1928be3175a05c470ac1271d81293673e805e8fe339e461e462f9cf22e7202fc0011ebe05fc05a80b300a2017c5db862f184a066c0cf800917a22e6c617858b024e035c2908c3118520f2420f81171c2a0eea317c0011e62017c6078f5f176e1804192862f186230a41e48419185639cc5e8817d16fe1f260b887f08c5f017c3178c288d131564501401184fe0c94008801302aa0f7c11a462f9ebe00047988e6b00be303c13f817f00a2028c32486b50d3202d42ff8c31079218bc1dc837b07023d02317c0b5016614842928f70860b0f2431a405f8c5e09e405a80b3060a1814000858b0a42017c7af8f311cd605fc3008baf179e2f845ec8325079218d420c8bdb1ce609b45bb824d10dd18d60288ec88c5f0c1400080b50166162c290805f1ebe3cc4735817f00a2195c5e78be117b22f7c13a83c9083e18bc1dd430580be3d7c0008f311cd601442ff80091d1618d418280011e62002402f8f5f0c0618045d78bcf06ee1a1619289c6860b017c1828be28ca30edc1e18c5c860b01447af800100be00247988e8b0ca239ac0bf80b50bfe3c5c5e785590692028c32486b50d320c145e083f7177e197e1bd83850d0a0eda182c32500be000479886050c022f4c1058bcb04d6092c43a42fd860a0bf42d846519e6239ac2ff86358cae2eec6278c13189619440bf8f2b0146192435a86991d1908b60008f3118263d7c73580b500a217fc01881bf002a08cc1bd85591e49017e00080b50166017c2c380090c6a08b41ae8f20845b017c00080b50166161c004860306ee18d41168f311d163d7c735817f00a217fc30286010d12197c5e48c211e8621b44e089c504da39641ee8e7318e5197e7af80011e6239ac0bf80510cbd1a267af80011e6239ac0bf8051189e197e72c85758aea2922116c0b50166161c79082a31d3e0a8c30089c7016a02cc2c38f5f00023cc47a1822f045918d63018001016a02cc02f858700120ddc31a8a4d1e620d7478a8c128c6b000479880b50166017c2c380091d16180c1bb8f5f0c0a29341ae8635177601d40b8817d04da1f2231ac0b506ba313c31a841d08423c4231acf5f00023cc4735817f00a2395a155ce9318d6106463942a9989606745cf405f8cbe3d7c0008f311cd605fc02882a90492017c13a824b049a1a2431a819f18f22e2c1558e730c6231bc35b8f690d171914051468980021a240ce8bf3041630f231ac2a900be093412480010b1a3d7c7988e6b02fe) (ReplayFast.packedGroup 6 0xa241fb8c4517fe30941c2852f018a395462144b18af2070c2ff860109612fde1da8c4e8af308046098c690c8630845fc8285038617fc05b83f7070a39f2100c201016e02bc2bc4bcb9ce63aa22bcc5bd0bfe070c1fb80270002171c23f84750266048a2abc05118d63a3462e42018386190c7aa818d00de01442ff830304023cc460b8e97014637c47498c148607000430080bb017a051412380211d410806321833d0aee17fc0e18f55031a01bc02886010146191435b863b04020c0c258c24700520d2e21283f6864700bc04043038c863d54037818d067a15dc02880a30c8a1adc31d85bd0bfe070c2e2853f0c02305c5fc852f13fe05240a28425005e398403f420180de17fc3008c210486091c1248029038e0fd45fb83f9080e00c40408b8e838712cc5e58ead0966070c60c8bcb04e6190c7aa818d00de01441928303051630ac06280a30c961abc34982008607190c2598c73038630645e582731eaa063403780511dc212cc6028601064a280c2ab84b1031a192c35786930af20d2a0e1cbcb04e6190c2598f55031a01bc02882930512311c61580c50146192c3578693038608061a3835d17b5070e3218f5500de06345e5827300a212cc1448c2b018a3cc46028c730526311c25883231dd6028c32486b50cea2afc10081c3060616c25e5c643096631cc5e58c1905023d540c6806f00a23b04770c0a301862f6a760c64309662f2c60c80010c022e4432686ad0d6231cc1408f55064a317c6398ec10b1a15f42928c709d83180450185c50b7a281c2b9853513fd3aae63985c50b7a18047554bcb8c8612cc6398f55031a01bc5e580c5017a30ac12e8b889d5b3c3c6234eab8a7e3bcc4ff4c5b8a5a14ac2d84bcb80a218047988247180a06ec1428ef3157d190e037800100a217fc3218c5b179610b441283f718ca30741c28c5900660f0c7398b8b017a39c4139828f053230bc604824d038208c403286210d0139c62168a4d8bfe0fdc0118a4d0b0d2f2e62d806f00a231bc5e58273051e0a6414d8295185e30246258c1d018a07040c58e7118c93a761ee8e009ce3106455f852918f12f2e2148c5b18de01bc00086010b0e167461789f318f230745e582750b1614846328e4b818a10641824bcb83162f2a70ac369187931a60008e7098b7385405b84b3031a190c03785ff1d3a0fcc2018e4b18b6314c1e78c6898b70f241e18c5a9d53031405e8b7e9cfb06340378051028a305c60a80bd005e107c73e4e9d85320a3c1398c2b180a31c462f8e89818a107c29483049cfb0f0c7554e55878618d270ac4b3031a01bc00080510c02385421485870b1a16744f98c3f188e30646158355018a09d41ad82ad0d1e1ab432680a3083e317a61fc5ff187d392e30089d89c2b12cc00085ff0852161c61b8c3f87ee008c5264c37800210a42c3859d13e630dc05c805d1e0527ce3008247004227ca61bcc2b18320cf430186050c0203345ed8377171209b45cfc24d10d929362ff8b8507e527ce30286010486091c05c81c713e5190e3218b9f015e0a6c5268c4a973f00043008b9f17970d646254b9f8c020c945268c1d0042091a321c149029601bc0288643173e09cc147829b052a0aa46098f2b184a02f4017824d1d9e01f25cfc429000217fc2c38b9f07e60fdc21d8ba1804602e25cfc643096600043008b9186b2311a526c0010c0a18041928c1d052a090c12381c7085229325c2c43b0171190e25983250c86305c4128c5e949b161c05c859d13e7033413848258c020a5412380290bfe10b41fb469b8a422afa321c325083e12cc03780510bfe10a43158c19179e05141f980c3005e0fe4770827304f202742c3462b885217142de8f31052a3bba02fc295048d000605980b51ebe017c06280bd00022edc5ba8e731ca23b021bfc5870b3a30a21afce7317150aa66258b830966392a0a2cc1d16fa12cc7398c18813b1674607400180be03140618bd1000239e45e9400180be030c05e8b771ce62f6c0008f31179e05145f185590bfe18045ea809d064a0dfc4f58bd707b210444ee409d80be030c05e8b771ce62f6c0008f31179e05145f18559018a2f4404e8f5f1cd62f541af832517be06745c980d7055208245e542a980a200c40df862b0469051602f80c3016a02cc5c8858680bf3d7c0a2805f177d05363218c4680bf05341548a4d028a02d402f868997b20aac0b88efe8caf3114327c5ff0c0218be19289ec8c47193c05145b5864a180434442a9833a067c0a28f5f00023cc4735817f00a22f645d182a901ae049c75442a99746305c62280d71e7108b635a862280bf05340ce819f00bd054674b8b8480bf05bc0a2805f1ebe00047988e6b02fe2f645d18c17188a05c413f8b8704c6394c5f7414d829a017c7af81a11cf2051461b414d8002017c0a281511e62305c7af8e6b02fe01440cd8c45064a09fc051814d0c8e1ae432d867f149a053c001800f046209247af80011e6239ac0bf80510146193435686b10c961abc34986450d6e18c40a2805f014e02cc2da85c50c0a1804635834706b60b3c1048c3f0b1a019428c857d0a8a27e20a8c0b5016639447aa8c64829b00047988145182e066c622827f1ebe39ac0bf80510146192c3578693188a09fc192834717b2180c30081a9034627cc3ad813309dd05167af80011e6239ac0bf8051149a)))) (q (q (q (ReplayFast.packedGroup 6 0x10ac1fb838506f6008c014833d00a218041008f31104a091c2bb82890146191432486b70d6a18c434c8557050e3104601428780a20edc1de83c30a5e3002100c5ff000210ac1fb837b00a2305c1a386990d6a192405182731ce23a5a04ec1c3013a0aac31a82870316070c03780510146192435a869904023cc460c8c171e620e042138347800201442ff84db076e0f1c29642018c6a0a1c0c581c30c8608041a38c5f031601bc60184b5050e01440518c07015e310632486b50cea191435b86870c620a1c00080510c0230a461f8249048a00940dd81c703f62fbc180883b174604940914c3f850e0a9c1ae8bd8980f18041218247049206ec0e386490d6a19d432286b70cd60a1c0288bef006207640fe81fb05a6316a1a3c28700de062c02880a30c921ad433a8699068e301477981fd00260ef21a3c06f00a2028c32486b50d3200042ff8381068e2e8405b84db076e0f1c5e5c4e9180d2e8632286b70cd618c402886010486091c124801b004a06ec0e38be5006201840ec8065024a0ba41e383c3180e390c60043478702014405186490d6a1a641a342a983762afa100c06f00a2028c30082891e7609741218247049206ec10082a918bd2de606980b88553191c35c861f0c8a1adc31d806f00a22fbc5c380310551080603780510146191c35c861f0c8a1adc31d8b79006215f46028b7b070208022bec0510af92de632386b90c3e191435b863b00de01445f88b79070200bc100c20100f9190e143806f0316014405186490d6a1a6460c8bf9182e014475c46358386027463982ab18423cc419e8577031601bc02880a30c921ad434c8c6b000217fc1c08635078e31dc21384e909b518d602883b68607192435a86750c8a1adc3188c211e62303419e8577000201443008f77051206f441d824703f6049401080250602048c5d6409d831601bc028842f06063cc414c8587182e2e8431a86990d6a1924051827901390c0e1818a070c862e861af862b182d0d7e20c835e940f09e41418bfa8c8710bc0c5806f00a2028c32486b50d3219d431a8c170c86229e14a8f7a8fe30a544f9464380a218046018c17052a3aca31ac5ff000210bc26d805106be0e041de83b70a420f1c2c582950a5b13a460d435f8c563062181c42f05ff0a3c72842fb81ae0c0417f41c38c86070c17d8c6506060d7c1918c4b0a5a06045ef452d98f614b4140842100de01440e0857d8a5e2afa191c35f00de062c191435f817a0d7a191cc7b050217fc632842100a2028c32286b70c760c8c6178e73084a2e045c543238fe231ec63284210502014405186490d6a1a642be8c7b18ca108402888a718110c0e32181c318f60bec632842100de30747988c09050a14bc18183231896062c31a43038386307417d80c506060a2461746358fe218d463247f18bfe31941e18df118b10bee0e182fb01862f7a328c52513f514ae29789fa84bb0a2412e42fb838631bc17d852b189514b660487f1001114ae32181c301320004300828d1c2a0d52191c0011d1d0bee32181c318f60bec79885b518390bee32181c318f61074037818b00a20a1c05186470d7219fc60482fb183a156419281c104690bee0e18c090c8631ec20e806f0316014414380a3096a0c8c61782fb0b1e31e21ecc6b50d323ae21a3c52f07790bee14380a30c921ad433a86011cae092412281bb157e07ec296852b05f50c8e32386b90c3e191435b863b038601bc0288601051209741218247171609240dd802f05530c8c03e83d90403051c00a41c38c8600040e182010ca20d1c50380bd05520a5c2588008940f080432181c30ca20d1c5fb82811eaa063403780510bfe028c32286b70c76281c0048c2517420aa25c0c24d1701281e0e186510afb00042bcc28b09610d1e0c6806f064a15e41458bcb0bfe15e405b83f7070a0dec145827f04523d5402886050c02028c62086490c96193435a86af0d5a1a6434986b1068e39cc1368875140e15f461f82a31851281e30086051406180c2b985a3140d30fe028857d07720a8c1e18c268af315e4000805d01763a822bcc27f045217fc7aa800100a2181430080a30c961abc3498579068e39cc6f88c3f04da281c43a82a3184e27641e18c2898833d5413f80510146191435b863b186617fc3488ba1849a10945c0ce610645194610081c30c862e843288b81017a0aa41468bca9703190c0e18201174219442ff80b707ee0e141bd82731eaa063403780510146192435a86991e1a190c5fb8051188a2ffc5c08c428ca317fc05b83f7070a0dec13985bd0b8a14fc1148f55031a01bc0288601067a0c9414e8651014602f477f869113fe14bc77646518b7a171429f86010ca227fc5018573056e281a328c6490d6a1a647aa80510ca231aa5d0c1c300022e842588bca974308043218ba11882313c7aa806f031a2fdc14080510146192435a86751cd202645ff4c4f81323112620c579038512c62ff84b09743190c0e18201031a01bc1928ba10c02280c2de85c50a7e27fc2b98a07000230fe2128c3e97432e8405e8690974330340e0827f0bfe3d5402880a30c8a191c35b86b90c6219fc11885791866155c1268385171e102c1fa45798bfe0004258c42501a62e841fb42018002180410084b11e62310460944b18c8608045fb81c31eaa063403785ff0af212c405b82730526) (ReplayFast.packedGroup 6 0x420e1c009000217fc30081c30606034c4f6871101720c9479f4303831601bc02881c305fe15dc18180a2899700242654303801200042ff85c50b7a14fc1ea88df0605070e21485770386062c03780510146192c35786ab001217142de853f068a00242ff87bd11bf14bc58047bd831601bc02880a3060700242ff86010c5e0c0a296c28901710f562ff85c50b7a1804635853f160227b458387110ae60c945858c1705120f5225bc0510146191435b863100ca001455f43d58c02090c1ddc2c501710d162658c08838702dc00485ff0b8a16f43008c6b0a7e27b45838b01064a15cc60b83451615051e5fc825d16f500461db83bb06f60e044ef8ef318e5002600081c30022002405d80c3018a2f545e8828d084e2302004c3d50012237c0048001028d0f56008800917ee080614d8c68801300440048c44828f18040a1c28d06b100260e185ff000214b426d801100de01440a1814707aa2fdc0048421184a08045ea827b078e060409680a30c8a192435b86b50c621a640318007076d0f56000801100de0a642c589dd0a4239c46008f0b184a3db46268e4b188d051e0a1852d0022070c0378051028e2fdc210886f07aa1a6435a86490146060404c8bd4828f17fc0e180010a5a136c0088579028e10643de83c7096e080414d8a4c8f7b14b40a18579028e106400881410c0a3c0c14d8295184a311c6098e73170609b40be8bd502e209343de45798b8a16f41398eee828f070c2ff80010a5a136c00885c50b7a051c1e3820105363bba100c4e91891051e296806f00a2051c05186450c921adc35a86310d3208041db414780220604781829b17a9050e000852d002201bc0288601028615e4145814717ee0aac4ee82811802028c5e58b90980318040c0835917a92f2e1c080510c921ad434c8ec9076d2776798860106b2304a0a3c28b1ca1050e2968011038601bc000805107062fdc21089dd10de1a6435a8649014606040a18bdb17aa0a342584143802214b41c18bf7084201bc00089dd00a2070c43786990d6a192405181430296060434b86b70c76050430083d3028e027403a802f00fe0f6c0be87f690df10842ff800109b60144437837b0702277c77984b70775277e2ff83f693bb09cc2bb80d31183392405c486f884217fc00084db00a20edc1de83c70a5e2f2a1eac27b050a2fea008c01101860f545ec47fb86021f262ac895e87ab004406180bd16ee03145e8809d064a02ec000852d07aa39cc0a343d580ba0a2c05c41478b8a16f430083830a7e2f6c5f18bcd0ab214aa04ecbcf04ba2dda008c1c300021814300809d04520c94008842b028e0f543e4857918523bfc03a824d04da21d23e4c1c3085608a40a086050c021f241c18c291dfe01d4126826d17b205f40b887ba8f9310ac0a086011dfe01d4344817d0ff10f560a381c30002004404e832508420f542ab8691853239c22abc5ff08560fdc1c2800109b60fcc1928229067a180c3028601070639cc274843704da0ddc2ab864313aa21bc15189bc8c870f1c1e18c568aaf05040be8601184e2dfc5e883c30f910f562ff81c308560fdc1c283f30282180462e84070d220f0c5f1817d0f91051e2ff81c30002004421584db07ee0e141bd83f307f2027413f818b00de014405186450c921adc35a863b0d320f546298033028e300c2bc8c291dfe09340404147802217fc0e1842b07ee0e1400084db06f6027413f806f0316014405186450d6e192435a869907aa314c01986470d72187c31d81c1002a051c46043d580a20edc1e383c309d2315a008c1c300220dfc62f81c3013a00441bf85ff0002105c26d83250c0210741ea83dd13ba190c15582990aad190e20b8643070631aa321c33d0c06180478b8377138918d61ae89c48aaf10dc2c343838b8a16f42ab437f8bfe000420b84db09ba062c0288419055612dc2748c3717b631b4147812d18560d740338625036d004604e801106fe16d462f437f8022027413f806f0316014405186450d6e1a1c19e81c3070631ac1bf863518bd0dfe14c85871ec60a2c14f837e8c6b17fc0e180010706136c04e827f00de062c02880a30c8e1ae433f83250c02300c0e0823507b631ac31a8583086e277a31ac0510d350bee0c5806f05f50e0e2178c6a8023027413f806f0316014405186490d6a1a640e184c9000217fc00885b50a5a136c25b8383076d12de1e384e918d90e0e1c184b68a5b109c0e14201800e0192008c635002231cc14c8c368023027413f806f0316014405186490d6a1a6432386b90cfe196c0e180010bfe004410080b7053214b426d4635813a09fc037818b00a2028c32486b50cea18d460283e50a5231c231ac09d04fe01bc0c580510146192435a86990c8e1ae433f865b038600042ff8011084e136c1db83c9078e13a463a4201813a09fc037818b00a2028c32486b50d32191c35c867f0cb6070c00882008aaf0a3c777452d876e13a41a3c3c718ed080600080510bfe109c26d83b7077a0f1c290858b09d231da04ec18b038601bc2ff8601013a10ac1f983f707f200a41c28201050e20941238245051209241a38c6b1852314c0198eff1d4a30fa1a3c42118ba1a442ab80331e6e0202143c5ff08560fdc1c28001067a05043018c17182a10841e18c211ce639c45be817d051e2f3c1bb8171181e0d743fd42018bfe)) (q (ReplayFast.packedGroup 6 0x8041fb802706f60e1471f8bbd17923b941e1842107721c9434c86b50c92028c05e8e7316e908062de80bb068e171c10085bd0b8a14fc004800117922ecc1af80d30a5e0a2439180b886bf00247574347868e02dc05880bb1e620d4c2ff8601000205b40128b0286a700241158001179212c478243478012109c05b822b000217fc3008353068e2efc0b68025048e305c2ac84b118bd0d4e05b80010962002400880bb0aee00042ff86011e4e105c05b8009045618045e48bb317823c14039825d048e2dd40dd80bd0af90c0e2ac8b9885ff30842978bf88403396c23f419385062fe20a8c529178d05363148630817710a417f409d801200042ff86011776304c75d816c8023063c0c98ba91cb62f12004c001002202ec004809d01320a6c21488c0813b002400880c30605002604e8009002202f40a885ff04022e0c5fb8e7302990a1e5ff8bf70bfe17142de853f188a14bc57e42018c0217fc004862f013b002400880c502a217fc04e8c33181e3cc45fd82011d6e2c02100c011018a02740a88c0f1e620d4a04ec011017a030c04e41518022031421482ff13b900460a8801101320804008c0090bfe1804143862f00210d061ae89c0802300441a08f5517ee312c21083d486830a1c00880010682017414c8e7106be311420c8c4686bf105c2c380011ce200242ff8601064a30dc4f583d7017210ec4ed43418682193c6224341949a0a1c00884170012050400085ff0832107c1a08c4b188e136c5ea8e731be213a40be8b830c8605c440343418022107c20c815100120c941a0855706fd0d0611485ff0c0a18046378e7304da2e2c126887083ff0d040ff42878022054400482871eaa0ab41af842107aa31921afc60317ee0ddc5f1835586ba07fa156ceb118650a1e00881510002054c6098c17083e0d7c1438c1c82a7105c3f8401182a2004404c82010023002434486570d12054c156806f00a20f9c0a880111e623a2c05186470d721a8432286b70c7600242ff862b17ee0d546238e73084a2e045c1462b8c561a22355c58f16151a260088f311826193e0a880090af3180c1a0837703fd054e156806f00a20f9c0a880111e623a2c05186470d7219fc32d829902a615e4214858b0a4231141828c4c8af30a6402e800900de00041928155001e08c412684291ce2162c05c8c370a4203345c68e4b170d054e14c8f310852162c2908c17060a307a008c0110c9e0044622801118060044156806f00a2054c2bb83e702a200242ff86030c0a1a242bc8c6b160e15cc2d18b0a8d130f9c0a880090bfe180c1bb8e75179d15e605186450d6e1a1c3008abf03760d04122834584920a9a008c2ad00de01440a985770146192435a867500220d141928bff1cd22fda1a2c0090bfe18044f64323819a0242008c5bd02a6171429f80090bfe00445ff88df17ed00460048153055a01bc02885770146192c35786ab0c921ad434c8011181a2fe4191886f06890c8e05b8ba08023054c1568577064616f42e2853f001217fc46f806f00a2028c32486b50d320f9c0088c7b1d1231f2191c1530b7a171429f82ad00de01442bb80a30c8e1ae435083e70c0202dc213842506461c44121432398420c8c2978e7e82a70ab40a985790c9f3114315c0090c9d15e61568153085205443de8c16855b062c0c08bd482a715e40a88f6d07ce002403780510146191c35c865b0cfe0ab45ff832502aa054c007816f04620924126824b16f63b4c5f242ad8c921ad433a86450d6e1a1c214805107ca148429485830b1a0ab41a08c4c8af30f9c214862b0af2304c0c586890792307a388c24913950f9e0a883e7013208041f3c1511852054452680090e223cc41f38c0e949b05444eec429001200042ff86010fe23cf44f649cb80de014400483411cb11ef600087f08e2316f42e2853f0bfe2fec46f8c328d1301bc02880a30c921ad433a86470d72196c32286b70d0e18c40048bf9182612dc0328521000600142c1815503f6163419f82ac899717fc58543e78c9e30920e1c0650c621adc34b83b682a300040e1805d0516054420b8b7882a3070c145800102a2062c600415183860a2c000860106b205440e18f310012195c60b4347885231aa0a8c1c305160004300835903860a2c0a8805d00022de20a8c1c31e6201bc02883470852054405183e7084e312a1f3c6470d721a8421481c31e62109c191434783863cc4214815100de01441a380a2864700240378c7b183a0c8c637835587020f9a1a3c64b0d5e1aac265418d8316063462541c3800218040a181c286070004146860106aa0da45e941c38012070c1818417068d0c0e0e180090606312c21383468607070c004818d06060d1e17f8c4517ee2ffc2ff85c50b7a14bc29f8b008607070c5ff806f00a210942148c47188a15dc5fb83810a5e028c32486b50d320ee41e48c4c8387002400081c3082e0c0c1c1834707ab17fc20b800109b600240a082ab1ce637c4274817d18a61a2463183cd100d0d1e2ff84170002136c00481410c02108415584b11be213a414486431e86272a181c41706063d5463d842107a90c0e20b82fe8387070c213818b00de014400083830aee028c32486b50d32004443786450d6e198431885ff09b613742748bd918c604b40d9883b02de05c45f78263170d00462ff800109b6014463584e9068e) (ReplayFast.packedGroup 6 0x7fc74e822d050e06ac0d38c231e8e2e6c09ac13500d50a1e30089c507b626fc2088c27137a0f2c618422d80022d6c17d8ed5173505562ff842909b613a426e860306ee281c3008c0f179e306c1ae80c703fe05544e283db137e104460b8c15077e26f20aac18b00de05240da86670d5e192c05183dd1481051e02a818b00de1814300826d02fa055419281c1028e08b41438b77049a0304439823107ba0f82143c18d064a08b4300835d018e21b44e2824d0cb20f7401f82fb16e604bc6f9418d800218045a98b9f1699051e19280010c022d6c5e88b7f02e21eec127814717d105560c5806f0bfe303c5be8bcf02e203041ae8145836a20043fe866707ba3c8a007c0550c0600241bb8a07031601bc3008155031a051419281930af212cc5ef835d018e27141ee80a30c8e1ae432d867f001e092c5f982191879064e0338c2e828b01d43018377181e2f3c0a28354831b1814300826d02fa06341928193045a12cc5ef8b9f171508b62ff8601138221c41ae824d16ed064e2ff860117a22dfc617817109661fca0c6c5ff181e2df45e78c1d02e20d7425987fc82ab00042ff860116b22d6c5a98dfb064a0d020a3c219184501de251806a8013180400480b3014e02d40bf807717762f045d9807300aa0a0c05d8eaf17923cec12e8243083a2ec45ba8249006a051c00880bf175d051e1fc82bf088504de0b887e080ef01dc000820080ef002403b80b5070631cc77985bd0b8a14fc2ff8eab16020c940a48c19107a09740be4077801202d41c185770b7a171429f82ab1d6a01bc0bf80b30c0204dc0c9815504523cec12e8243048e05f412481bb031a08b46018b97179a051c5f2838101ae05c401a80bf002a01dc03e422d86022e8c5c98b730a5e02fc55f418d831a3bc4774818d8bfe18044ae899902921fa20aac5bd0b8a14fc3008155031a300c5fc8c0b064a156432841938b7a171429f85ff0c0230345d68c6b060231f4294895d13323d0c0a4825d02fa1fa209bc009016a0e0c301819d026e086c1ba80a103fd0636180835f064a2e620aac601051600b619287c8801318040048289048e00840a88f5d0c0200241448247004200b40a8c0d30297109c05c402d817618040048289048e00b409bc5bd0b8a14fc00085ff16ae2dc45b28dfb11bd01de116863e805b009401085bd0b8e048c09b847480233b3c04040098b8a16f4300802d00123abc0c58c4717fe304c5fb85590a7e3114143852f029627ea004c07717760024008407780120632016ce6b000205540c98eaf068e08043008325005a30145d2830112c100b60a8832506a6033c01680770b6a303203bc30104362e72016c3250bfe1804371895b12be0f74181855907be035c60681c105f6046c32a86530d5e1ad431386830cba0054118814f005a01dc124816f01222e3a100c20116bd0d7e300830117462eb4181852a86a700043008b57169e1fec5b8434783263abc0aa815100022d646098bf91732015406b8301023619543578677042e0bfe5f381bd03f50a2e2e285bd182e14fc17f89b0832705540c94201843630d20c9c5bd0b8e002423f415582aa02ec7578193019e3b520e1c2b70171064e00085c50b7a18045ab8b5f16ce2dc419285590a7e14ac5b2415580022d6410d8c1082a3054413f827d17fd05460c98c12814312cc61e409d9812019e25981fe801f08c400781c102aa30142598c08801310bc1c1400180123c3c300800106b20026004806706fe2eea04dc4191889019e04e80090002019c04d8f3104021a44050818506a6396c5d740a18bfe002400085bd0c02171c0508347177d02862ff80010b7a18042e381510516002402880a082a300240288e5b01432edc7358bc9018a108405186490d6a1a64212865f13bd026e033800900a2054404d80a1002210ac4ef835306f60e1472d8473177a2efc3218033038505462ff8009000218041db809d00ce17fc00085bd0c02171c0a883479cb60a2e0b6802707ee10ac23f4151940e0544004805117922edc5d98ee50842031421289df070a2ef41e184b70c5a002c0fe415180120004028842d104a277c01383851c7e2ef45db8bbf17662ed401983c3018a019431886b70ce205441f24067868e019c1458f3106fe0d7a181c30317590c166158c0f0ab230ca145c09d00ce15dc1bf82ab00122f245e08bb3051614bc0398009176e03141828bc6876f3c9c5df406780ce0d1a1bfc0011e51019e00085ff0c023c9c0334353831e06145c94067885202740048bb7178209e403980670532162c2908bc71c960a2e0c28bae80cf0e0420c809d00122edc06280010bfe0a2c26d806709d22f0a033c00900a20f1c1db86970d6e18c4033812d175d0a2e0048bb300e609e40088bc51d122f1a100cf6d1d16303a04ec009045600042ff8601017608045dd8bf702da009c04e85590696311a04ec201013a0a246094201817600041008f3105163ca41a9420184020d1e0008f2900122efa100c0bb0aee0d1c004800100a217fc300820107ee00a4013837b1c7e2f245d98ee508420ef434e86ad0cf23ccc004805107ca2ed2100c3470bfe000410084db017615dc2de85c706fe396c748437f855600240288bc917662f041af852f07023cec1de8bb10d3a06f4356867903f908062de80bb0b8a14fc2bb83470012000402885ff0022))) (q (q (ReplayFast.packedGroup 6 0x2f0403980091776281c5db822b0c0618041bb8baf030a0d7406380771d5e2f2420e80a30c8a1adc3438e591ec209242b982a9048901de5dd8bb3045601dc04dc3dd06a901de063818500e6026c2c680768137031c0c280550de901de02a84290b0e160c14a85211c9d019e0208df2801f003c0048c4700ee2fdc6128bff0b8a16f430186050b4614dc0338c4c80ef30d46128bd517fe045404d800116be08645f681bd085e031c0c0827700aa01bc55f88a700ed027614a858a80ef304c063818104ee015403780a300ee031c13b8055000202745af40778c921ad433a842f00ed04565ea818100022d7c02c806f0c02312c20d842901a2045414a824713e6006c09a81a0822b00045af8429184a031c02a82770146192435a8675182601dc04ec2191cc901de13b80550b1a160c29083e480cf163c2938b40805b15cc580400f822a0024503860306ee003c0168c0518562f6c02a835d018e01dc637819d174a0c044b3402d801e02cc301800906ee04543008067099206740ff802d0486051c09b8bcd17260c044b38f1707b6027209bc24903fe12d4503818b00de04dc1ae80c71d3e0f740a58555028a2e5c17e8966829730340a2c0551cb104de0ff84b50c022fec7a589671e2e37ac04ec96103fe05243f7808f131100b63018377140e180409b809d179a2f3c5f18b93060200b204ec1ff031601bc1ae80c71d3e0f7418180530146192c3578693013a156417d8bf8813b062c6068c2106020d0a033c60300120ddc0338192801f180c0048377022a281c0c5806f000217fc0078b67180a30ac6398bdb00aa0d7406381a700ee31bc04e814509b606ec33386af0c961a3405185751ec1051620b8230813b2f6c5c4817d02a901de0008b6700b22f6c0c5806f0bfe18047aa80a31466271c32281490d6e2014330803d02fa06c40648144801f180c0048377022a17fc007814b00ce02740fe8bd3084e136c0008b53019200ec03b80590b7a171c09a847a83fb281c0c5806f000217fc1ae80c703fa30345ab861d084e136c0dd86670d5e192c75a80a283fb031c1ae818b00de17fc02a81fd083a028c32286b70cc208b411881bb09b508c602a8601016e090c1248e58845b062c03780c700aa107405186490d6a1a640008eb916c907f602a80c706ba062c03780010bfe2dc421384db0376199c357864b0146106463541bb89ba032401d8059036e0516092806a813b281c0c5806f0bfe05f40a380b709b6137404e8bcd17c60d245bb80550182028c32486b50d323ae45ec409d831601bc1ae80c7028a2dec0b886cf013905160c5806f00aa02740b88b8f083a028c32483d9170d02762ff814480cf180c0048377022a06ec033809c8377180c2ff860517c62f7c25985a30d562f82033c60306ee06ec0c5806f018e0154503841d0146192435a86990c060ddc033841d00aa3ae463241bb98f612cc1aa414b8c060ddc5038bfb17a20ab46198067185e052c0dd8c290a5e3b1475f8152837718040dd81bd048a097c5f4415380aa07f20a5c055031601bc5bf80bf0146192435a86991d79051e30286010d46090a007c60300120ddc08a829d026e003c0a98059028e03240a54147801204543018377026e1814300826d02fa08b4145800f0c0600241bb8a070bfe109c26d84dd028d08b65e78b7d06ba05560b8880482a700043008b7116b22d4c2ac83250c6904de1828f3d1c0104560048115052a17142de8ef50c0a0a543008243048e071c13880210492054c503818b00de055409b800116ae2d4c773805506ba39620aac00116b604de0648f00822b00240aa8115180a30640e0805518562f6c1ae80c71c3504560aa80b50166161c2c6858b0a42029c0568009140e062c03786030c020ddc007819d03fe04dc1168325050e00ec0358125022a08c45e68edb172e0d747b08053138a1a3c1ee8e6684630c940c5806f00aa07041f286790cea1ab435a864d0d0208d411883dd0492028c76c80c702de3d1c5c94115940e062c5fd8b9b1e9601541f28e7702290a1e000860116ae2d6c5a98b4f06ba0c044aa422d833a08b209bc60300120ddc0aa80b50166162c007819d03fe1484503818b00de1814300826d02fa08b41928137050e0a2e5e68b9f16f50a1e02a83e50382015433c86750d5a1ad43268681046a08c41ee824d1df2028a09bc60117f62f447a5813716fd08b65038c0f17f22f3c5cc805506ba031c1808bea831b1814136800116b206345ad400f8012003c60484b30af105560048155034d06ae02c806a834f30641928c2b0c0618041bb8bdb06ba271a03bc05900ed05562148009140e062c03780010bfe180c300837702aa2d5c5fc8bfb179a0164068832506ba031c37589c513820f7425980a31812191426d86b709ba19840da81b702e204945bd804300d50556301800906ee10a4503818b00de17fc302860100aa003c26d84dd09d2051c0668155064a07040d381ab03fe08b45ee8e9d050e0a2c1508bd310ea0864135428b8c0227141ed89bf08222f5c4de83cb17c10a1e17d8ed5172508b602a84290c020d7406389c507b60f744df84370d36160a0d5c4e9000217fc3008b5316d60d744e289c107b626fc2088b61137a0efc5b241a7801201540078a070c060ddc21485ff09b613740a38155064a0334274800116b62f4461680590076) (ReplayFast.packedGroup 6 0x1a2614980b88d0f014c7404685837e093c79a46838c1e38b204dc275054e026c79a468180f61002132c2650196025233fc4c506f112b6256833a8cfb13cc286467983ce0a8233bc6110c15044606d81648217044400c810a8ceb0a4c1ab4671899e0fc2337c5ff0c1519b6306860a8767120c23343ab875600741d94667819a025232fc3850759196e16982ea8cb317341554657891e17ba32ac6150592168a329c4850bdd194624685ee8c9f184c305464d8b960ccc17d804d070e0eb2325c3a30555192630b83748c8f13f417d464587220aa2321c15f060918fe16882ec8c6b13fc015462f8c2a0b241bc41158baa0452316c6150c1518ae23185a70bdd18a60d784e687c313fc1f04627889e0bf230fc15f0c3b115418243bb85660eea30dc5b30c1517f624d84ee8bf712042f74255854609522fcc5d70c1517de0e382408b6b06a40ba458f884e10f405c457d89ea15822bcc44b09750536149832f15fd002e02a869d1d8e39bc766800b02a5015e039841d06f501461c083c900ae0534028403b8076024a2bbc4d708aa0bf22bac19501c205922abc56d08290f8e05580a90b0d072e2e881cb07c5155622a84cd05f914ae276860a8a3f0a34167451d882e0eb228dc44d055114660ce81228a2f16842cf860a899702f4192c02f00c1062e192818b00dd131e1a780b8898b0a340cf81508987159430544b5833e12d2260c1090222037415044b7882e0ec2051c02f02e2028a25ac29b1c1912ce31281b284cf099c30544b183f211ce01483ae88df0b64194403f807e06aa08cc0d9024501c60c480d7022d0016126827500e20f740028118882f0e241c385d087cf1834702437f83b20dfc34043e5818200d412883dc87c707e41f0c4fd00550f7e1ca8460823309d408c43dd80da3a9a008c06d00210f6602a8abe87af015470d43d58306394a1dec5d31c1d0ee63008e22829f09f474c4065800237ea028c05100c90186028806080c70144031406f80de053a0fdc05503f50206036808080af015c1dc407d80da01f21dbc07307c50ed602b83bc8237014c08d411780a6045a03fc06d00fd0e0e35a86a686ff1ad4337437b8d6e1a2a1a1c6b706850d7e34a86b286ab1ab435843538d5e1aa21a4c6af0ccd005635c8014868f1ae433640158c3e00521a1c61b0029028e061805101450d062f28e388677174c2fe43378ba6382219ac5d31c150cce2ea8518840f017410343218c020cd2182c5ff09850c0e2ff84c485ff17fc26342fd8bfe1302091c05b02450bee2ea851685f3175428f42ad8baa146a155c5d50a390aa62eb846e8543176417c429d8ba617da145c5d30bf50a1e2e985f884bf180419d425d8c020cda11ac6010665003e1e9800e846704c476e42318bc617d2116c5d91c2508ae02e8dd2840300045b641ff80022daa0fec00116cd06ee0008b64836300045ad41a780022d620d0c00116ad064e0008b52831b00045a7415580022d320a5c00116a1051e0008b5e826b00045b741198cfa08ca08ac5690c15028e78d8060814315b4135409b9d4619fa035c03b00b20324035402d89b61154263400f80123d242ff800f160e003c016822a801f002473c8bb900120a343008359016a0d442ff85c50b7a00b41648587001d00b6004828d0c020d640cf8e790141003e29b83b5005a132a004c009001e02ec79480a70296002203bc06d0182094401a807c801f0024007807700022d9c1098c0504322fc40de8c47140e396c5d28053060207ec33886b70d0e30ac0a0822b0c0618041bb8bdb018e0d744aa82a7045e09241908c1880ef026c10982191cb601dc03981410146230c5ff8bd5184a31345f6818304ee031c0de80db1c7e02cc05a819918963cac55f85210a4e162c5fb40a38c060ddc72d807700e605041158a0703fe0f741ed8115031e3ca4059811917a22f341808f590cf21ab432680a301823daa08cc18f140e396c03b8f13026a051c08c835d0cb2396208ccb7f17d2303c12780350021045672d8b9317362e540c280c706ba3964124824b06422e6204dc073028208ac72d80010c062d7c5ad8b4f04f2014c0c783771dce2d4c08a835d0642092404d8e58822b00045ad8b5306ba00045ac8b5b0c0a3c4c5a6826d049a21f2007c001001e083c1088b5c817700045ae400f8002080400486030c02003c067803d01760c841448247057e009471f80b5033206ac09d84ef088902ee004800f043602ec10b8577019e05140928c391cb601dc0a0822b0606063c08a8bfd0232195435786771cbe0bfa0a5c5bd007a396c2e380db1c7e06640d5813b08f1051601e81aa826f036c015411586022ff203bc05300aa2e5a007c1410456396c00085ff16ae2d9c5a98b4f00aa0a0c0398185060202ec5b8841d0ab22d641908f3b04ba09245aa8b4d017e00d400883db133500260008009001e2d441098bb8801f003c004800116be084c61a400f8c06003c1bb80091e62180403b8c2b17b630641ae868480ef0024007860306ee01dc02e803d022904d606380bf16fd0456068806b01a216f42e38ed5027611ea03bcf31000217fc3008b5916b62d4c0c6832506ba27144e08b6507b626fc5b78411137a0f045b0400f8012000403b80090002003c05d8009042200045b880011e6216d45ac407784222d7a007c21116cd00260078bb300aa)) (q (ReplayFast.packedGroup 6 0x1bca35dc13d0d8a1c1c257862d0d8606a43608103063912ce09384b300c106ce2f3847e806700cc10089c68067129c01983cf018a18c408a805b003e005c09e8d410322255426e8d650186049c0308637069206cc0b7849b021102061288080894f08040628d9b0c62016c69c8001094e255435d81271abd1aee6df813d18a21b1c36685f30c15129e10080c51b3618c409e805b1a72007c00b8d5f024e1aec36386cd094e230a363c54b0aa6154436486cb0d8e1c362b187fa8d7708046df80c5818a0f241e1820100b6358c0938d3c818b08044e38631027a045410083c307921c340c8841f13821aec02e804f1afa03146c8859d0a722d346e249c1879202c40528631088a120425089c08e1b016c69e420184021c3431846bf8be21afa1b7c36f0c151c3608a84c90046007c00b846d0e1a04f41d8810d05ee2d564e28332960708bc6ea49c580b61c6e2e585bf08fd080610086310162029402e805901762d4c38d89c508891c6e02c80bb0a551a1e2e1847e8c6304542648694818b031413b837b0d0e18c400180608e1f0f141e58cea879b0f346dd83d11b7d0f361e6871a89d70f0c1e483c71b8104565818b550e1e04542754b5983ae0bc2275c3c3078e2d742758b5896bb080462a4b59878e0f241e180010c162d4c6e04b558e1e045458184eb00022d646308dc9079e2d546dd4b5b84fa38725accb0307a20f34387811509d600046df8c6716ab182c5a9c0b1014a103c4cc844289d72d4c2758dc707a2372a5a9c3c9078e13ac6e74b4d8a5e1b22581c70f022a1a5458180b1014a01645a6844316a62d541e283cb16c62d646754b5596a62d545818201014a02c42218b59933237fa5abc4cd1be12d5602c83bf99f60efc6784b53814a02c42218b0309d601645b48cf70c1634044cc83c119d92d4600b8667169f159c3054b4d822a01645a68b4f0e431c8467b4b4f969a01645a78ceb079633ea5a7c059077e0f146784b4d8e1e045434a8b03081e08046ff4b0380b638f257fc315020d2bf674a82a6957f04a40c181b6951b09341288cb49077093c66542018046005c2eb85d50761045638780590046005c08a84e909da08046708cf9027a340c1e0883b19dd1c362368a8c8e0f007c00b85d90bae0432347c00f03f913963478707072e1c3208ac70f022a0f0c1e784e91b95045638784e509d20452546c023002e0ec42b483ac822b00040118017022a13b46b08a8d107711b41d8883b07592a3609e8d5a907715a43794115951a016c00f8017018604546de8da11a7e11b409e8183021a042417b816f107635c208ac3c909da126c6e180010046005c1d88115075920ee259883a951b00040118017151a11b41d883ad0baa15a42954a8d80b613a469d81271ac12a1667183c119b51c8667683c11a011c6e1e78dc88e3316a4176470f89ca1c62377c71b0e411b5e0d786ee89cb1374261805b00b21384240848f09061244272870f0d9a03dc09f83150dad29362b8805d0a4a14e436481af0caa1bba520cd05078233ca503c5d70a7927ee27d83328e37152c2a8871a93e7172c2df847a8de7007c00b86b902191b5e36b81a90de527b630a88728a7b166430545398a7a16fc29c49dd878e368a4edcd31024e355a4e3c9c713970f3c1e18da2938f366c1e48d9c938b145c11249c18be21b324dfc4bd09b5266601180170aca158c1d7495d827a11b4257471d8162008c4ae46df8896118236cc6d90dbe075c38e495f83ae14424aec56507e11ef616987bc90031794400495b8bca257a261c95d0bca130c05880ad00b6256c26d49619a4a32ec0938d4e92bf016c226847a92bb016c261847c92b7115423d48df99be04a464844c3898602c405684db08e2174c46f85f30bfe182c4aac0b1014a11142b284408987179426188df8162029414e860d0889130e02c82010ba602c405285f3088a130c22048c386260432352c56b03e6196632c82a08cf701742bdc4fb0a750f6613b83d887df172c2e781d2876f02ac054858a86bf0e141f74355876e15ec1aa86a4831f115c1c685d08237063c08d42a587d615da0a7c0730ab207041ec8153029e19ec152835f0af523060d18362914f10b41c683f090eb01ec0bc48738c02182a438c39910df13d4285486d88aa11fa412c3970aa2142a403c60906ed200618b87228ffb05f402180948ff713ec17d47f38a8a1fc6279850a8cbf0ccc17d804d0cbd1fa627682a88ab715cc27c855a8fc315b4047826c8f93079c13447bd8bc213e42d847bb8c221c962f2829c8147060405147238c220a72388c4a11c091c262b1860a8dff0e4415646f78bbe17b237ac2d305d9143627a850c8dd7121431546e38896121c2314051805e106402846cf85b21aca194c2d906511ae62ec860a8653052419446b785b20bb235ac4851bb90a1e2f284a50c220a1a359c22f064d073e0e781d10ba11ac62e881d106710d0e02a81bd06851abe20e83810a5e0ed2356c0c1018e31fa355c197065e0592354c4090c151a9e144825b038e08fa351c5510a9a2a32350c5dd0bd91a762a3854b0a862a1234dc54f0732144234cc54d0a211a5e2a385ec8d2b016c23e4693892a3772348c4f50a1d1a3e34786f707321c22347c39b072a1bfa346c44b08c51a0e151836083131794341406f8312035c037468389421a0a345cf3700f9) (ReplayFast.packedGroup 6 0x23c3fb827111ca0af429648e5804202bc12347f7838e1fda160c2c104e11fde0f487268cef174c33b432d865a18723fac57315d11f9e2be89428e4f091c057802a8e2f15f459b47119bba1f9a370cb150da71ad44d6447796922c7c35a89b6865b08a41e9814108ee1b4c196871304521ba2196c3d304520cb44a746d38dc20fac1e986d304521c42380c0010e011c4638987268dc30fac37086d28ddb1ba42be8f1913f11ba678c8a028dbb1bb4393432d8ac216b419688ea8da710e43654477828208a41e9840708ee1b7437487130da51ba61e9822911ca24d42b085ad06591b761f583ed0e22271c36e86f50dd11c461f5822907a61c5c38886cb0dae075417847c38afa2c5238bc22907a61b32389c5610b5a0bb2388c7170afa1c4a369cf1913e11b0e2a58b0e8b433c644f74477880e0fac36186d30e2211dc3e184448aeb07ac15544778da60fac3888575080612fc0a0822907a6111430a85a10c1a09c40ea84770de62bb223bc3d308ee252c3fb857d1386208c3fa49c38d5a3c644e147f7949a208c3fb4a4d8d5a29224a5c8f7129615f435687d6929724fc481894b0aa22532520c48510db21b423147c38b421f0a36dc0010db5271e11d81630d9600ac06981f504e11b4e3698403137d27062ee85ee937f07ac17c46f38afa2b8a369c23b02c60fac1f686d3088a0294379471f8906121454346ed8afa1c7a369c4bf07d608a41e9861508761b2c02d84770da61ab4376495b87321a624aac3990d21252e3ed88f1127e240c0d483991ac5230e0f5833290db16ac2b047c383d609c23afc5db1296240c71d894c8dab06943af46d180021b42369c6d30afa1b5237cc0010df11c762a788708de306a40b946ed8dda15f437846c38d8617fc30d857510d911de24084768e2b0a542d140198036006412380b302c91c4605480a7048e00940b247078d7e253a361c407097e0fac1f685ff02c608ec30586c30d961bce01586ef81a607a413846d7857a09c2361c5b30d851b36498857d12691b2e11c816101711b2648d857d123d1b1e23186c58b5e0bb2361c05b08fd1b0614a85868d7f15842d684f5065a239a35ecddd11b91aee2418485120d1ab60d484e686ab10741aa43dd81820f72350c5430d411a8e1cb87f2800b030400244eb81a20512040c03501010f3627583cc8d3f150c351414f8332053a019c199006515062a0867c82d317fc300816b004e05a405a83f7032e002234ec601015e02b401185ff01620fdc1ac80088d170b7411a4631893a256a311c60f0e210a1e18c828685230a446f345f38a4e162404a45b187e60fc4014838b0c8609122cfc3af0551162600d801d0b0b090405b83f0897716ac25d458382be0c0a29ec42507e114be0af8529860a173c19c4527815202ac120802907e112ce27c8560894f057c0e244478a9a17c2211c2dd0641107e6d38dad0ab2362220dc39b0d210f666ec87de876b153c2a4855316510df65488573152d0a1627d853484fb1dd42a3876e84f715042a7854d151d0326543869d150102f601780bc8077032401d4201807a03640978108839b1efc3e1839b0f81071622783048377066408841ad8a0600aa0c8c33906b1061e0e68446817b02f43458060829f10ac4df413d8c262d3a08ac5e70a6903160cd83568187071410340578b0602dc2c2404f868e19ca01bc2d30b6100ce25e8166802f0a8c1b340118306030c259400d84f6015a005c4cd02cd000605880a5022a18c41008001002211144aa8017094e002c02c8caf19f604f402e8cc7001a00dc2cc8cfd0a4e00ca01bc0590376182a019c05d0a72168c38a86c90c2a1b5a006c05903761684305400b92aa02c4052844500ba016c02c841f0066331464a8cf1027a06442948cad001633442ce85391482293438a400b8a5209dc063800b076a003400983d8806717cc20f84a7016202944aa844500ba016c02c837d0782326c09e81911962332429e805d00b214e4520804f050a14bc38a86c90d7a0ed476381ad1d99005e000820100b2005a008c001040201640088caf00b232b402c83c119610046000820100b2004400bca8519b900460198001040218c408a8059094e005c6758cfb00b206ec276801119060314305401180b213b40dd8187017e00dc30580af00b20084008859f0ace165c38e8cd3048233f467a8277199a108c293814e802302c405780a500b2013c010844307f215b4202824119ea333420d827d002209341278cd3042a32da00bc6310936005a062c609016202942098b510885005e01982010c620454264801f002e04f408682f7018a14a418989c5055a1bbc272c05d0bce14ea062c201000201646788631027a000408a80330942007c00b810d05e6042435d841f030e120405780ad014a00841be84e5086e15b420984050d7e09040be855502da08d42c480c506d20b3a062c059009e031431186ad017e3202062c2770189162620f80b1015e016434f83b50a4214bc2c48d0489cb02c405284430ac6139235dc1150be618c4253852a8be7132402d8f5c894f007c00b85d90bae04f408640c584fa332a019c0010402017402c8cc7198a0f046644001894e0f3c0628631006617cc276800118ce182a2f9c4a7079e03146b28033094e0f3c06282010c62271c05880a5088a000402d813d1a82049c35d85f3093a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x239e2be88e711d70e6c23348e78c562b12472c45504520cc437683d311ca120423a85b30bca179c439861311ce2cbc2428b1091cf12cc59486eb161d2396472810b8bca11d4252810a91cb21b43158b2e91b325042be894c8ddb057c182852908ba0e2c11d83f11c2202240be440783d609aa133c33104ce02d41fb838b04b6101c0cb819b0d0e0ce2203c0b507ee0e2c11a825d0b86065423f426784b6099c19c85bb0775099e12d833104ce059c01382e507ee08d405b835684cf180430a82c304d609b4219826707ee16ec0138339046a065c0b343bb8c02101a198c25b0a52058419883bb015e1bb43f4c35704691bb6294805b097e1a1a203c4070a2e09b21ddc25b07d614a40b0816307da0eec135826d011a077401543318586101c136401980320cc42ba8b650dda08da38bc1a903461e5a374c2bb043e088418a81aa8aeb113425d433180321bb4473823b0dd21f9c236842507ee0e342ba80190dd2239c376823b011e1f9c236842507ee376c2eb86010c161fa4240822907a61274393844501a605f4138833103aa063c2ed85e711b217bc38b48d98bde2cbc5a2854116751f9e6ed82a9070a1db6078802a8e4f023c4738239084a10ec05c815702f91ba611d801911ce1bb46ed86e9093e1c9c083475f838e17c2393c02706951c1e3a48ded11b91bb600e834a8dd30aa423e83a5070a1b5606c802a8d9b1b543ff46bf891e124c3b6464b88660fda2d0c0b506ad04de1548385026d12ee20182a8846f127c08341c78a9a153c54a4019889e0fb41f583050976239400c808f02ba05640808727038e08dc5bc82708033113c18284bb07da00642d083a301b61c9c47581d1055516862d0844f060a12ec0a0822907a61bb22d0c5a1089e0c1425d801902820fb42ff822907a61ba4325870707460aa425487028c9700641e986bf0bae08a40e881c7039e192c36687e7129a240c247875e8fef0aa4255870381b6041a374c44f060a00641f685e5089e0c142ff85d7039e1afe06d87268b43113c18280db0bfe175c2278305097600640a083ed04520f4c39381d1038e073c32585db0cde184c30686bf0dd215f42d0857d0e06195c46c47039e321fda35fc3d30d7e1c0a337c5d70cdd236678c89ce8e07253449a890311b21b762478ddc89770fac1f6822907a612ec22786310dba0e8c15484810d960004377cddd0dc91b2e00087028977058c11d86cb0056021c377432d816a048a15ec11f08f9096e15e825b011e12ec1968b6502da05f25b2c025004e091c05b83f6865b02cc05a832c96c7007408644bb84b60af425d4579892a17ba25dc579097608a41e9871296c337744d449b39bba26ca2bccaed0af22c1a473c02311cd15e61e9857896bf174c307860a8af3023c2bc814102f92d4622b802a950f11d42e5811493eb37744d649eb828215e24f2cddd136d274e15f8270897708ec23b808f0f860e7c25d88e781620fda3e1c42505f60e341fb44bb873e0e9c015815b02f911de11483d316a1096e15e825b04520f4c23b88e70f8612ea495c5e708e923a62f3853e897715f45af84bb029227e2473c22907a61f0c2be8afa88ef0af412d847711ce210c11487c311d124a62f2847491d323a44f289f5089611941cc89d291cf0af412d88e708ed23a60a48f1891cf0b544f544bb8976158223bc2bd04b611dc3e1c6c9048e02dc1fb86f3871a1bca38ac2890e291b260e881c7066511de11483d30d9211dc2be86bf11ce24a40a487d688ef23a449587db029215e2196c24700520fda12dc32d04b608a41e9847715e22bcc57685610b4a29a42a985ec8d2f128c23a4477950e08e4196825b08ee2d7411483d30f862d84389869695f312142448a788d2f1a5c57c8b3c8d2f177434b4a7b890a122453d4b618dea26e23e1c22907a62a3c2b084f10b5616b43e14af989f60452543c92507a608a4196825b12a6253c4a885610b4a24242448e3a948b0e4417d4a418902118a3e1c2ef08ca07541c882aa8de70e1417d466d9bba236223bc25b04720af411483d30f8619b430b84770e261f9a23bc7c315da1bcc5208af908ee29142e187a3094611f408f811d06ae059c1904a41950e0e6454b447795f229143d184a308fa11d408f84768de72cbc582844b08ca0e6454a466d845218046f2860b0b66290437985b30cda21b25aec42d0b0d29065768de5160e112c33684628f872d743798a410f852d7e2be88369483290438b4b5d95da2c7c5a484850d1a2c1a5a8c7e7129d2d3e2be8561106a16943294b4d8e3217b2547c6f51369096e212825a950f2c1c360c44b08c9096e15e832d150a183c1fb838d0d8208ec11c8a4d088a029c068820704b60c6c5014a858ba621ca12dc22504b6088a526c5e30a69280e1c580270bca27c6091847e865b10cc19649c78afa28fa4e1c02b05ca247e22c85d088ef173c6ef835706410cb615e83f7070a0e3417d82bd086e180431683d3065a247c23b494b804e0074087491f84521c4a23bc47715d90cb621b86010c5a0cb448f83d31295247e48f87db11e224d44a681a9090a139a4d0c6f51341252e11487e68cdb120423a462d8ba619b2196c2390c2a0b0c21983f700460cb4300862d0b7610ec2638320865b0cbc1bb42bd857a0cb2475c1c703ea1c9a3fbc57d13ed0af6047817d0c3e0fac1f6815d02b2) (ReplayFast.packedGroup 6 0x154453441f5839a10dc472810b039a14bc15581f5105e204442384830be627ec0ea83d88557057c18285cb0b9e0ee4155840b02f9097e2e683b883eb073421b852f0baa27b40fa825f149e28e450b860d090611240d28767094a0ef212fc25f0c0207d45b8862d0a5111260b9844908c5097e30085c103eb14bc2ea89ed03ea097c3758a0d0912118c23385af07222d94177425f82160f4c0fa86eb0c56122457c88810c7e097a297c10b039a14bc2d48b590dea21aa2d4c6f51359097e17882ed0b5a1584114824f049605dc1b08141067a097a284c2f105da16bc2d484650a1217b2389c6f5133914be4a787130a5e250a2e0c62d12a50a5614a82348a5f14bc54289528a5f17044678ddd090a10dc29747bf9bba235a38ac4891bb91c4e309860d0c35070e16581c28c37254c0fac1f5127517062a888708a5f14bc2a888fe8a5f21c447f4407886e24ea16dc5e105b50a0637a8864839b101c29781cd1042073408583d3050113ce17582d312f90a06554847711410736203852f02160a042e081cd10261f1c118853f106508c60eb839b0c36210428785ab09e6118441c84810461186e28885430a1e20e42d58b6708c1073629f81cc8be720f43ea882e839b042c203852f050207341e985f3102d07361e987bf039a0fea2f9c585106d17063dc853f07a61f6c3e887d70b0b0e6c2be83ff049e106a140c53f02160a042c283d30b6e170403d86f507fe0e6c4d445c196b22ae22dbc6f510cd16161e9853f10b10a0629f828102161612224c44902820c122c2c3d30b0a0f4c2db45b980f62db40bb45b788ee16ce5ac8abc8b0b22f456f889285030a0429fc6f30a790dfe6ee88d080f301e42be428182160f4c2c2831f0a7e245c03cc39b1cda0a041ff841b00f601e40df837f0d0914fe1e9853e8b0b15f429fc90f10aa11de03d83fc880f042c2c2840708ee14fc2d9861f103916ce11483d30afa17cc40c815f02f9157e3e3883303ae196c3f5447788ee18542c4853f02161614203818707a6157c4098adf106516260af88730b720c122afc22907a621cc2dc85b30b6e0c140af857d0966157c70c88308a7f042c2c2858902de043a278c88f130a12fe0eb865a88ef042c2c28407030e08a41e987150c3611dc25f8841158a2cbc0af839b060a112423244bf8afa15842af883509e213e42b8815f0a7e2ca223bc61b02161c542c28407030e08a41e984770c3e12fc41988e70d422d9c41c44bf87a608a438a8b4f097e2dda23bc3d308ee187c3ed44778abe15842be857109e21f5c23b815f0a7f14fc2e083048c37042c38a8585080e08a41e9861b0e26291c2be8a3c8e27042c30d87150b0a101c11483d311b221b438947158c1a10941f880290e2a0902389c8c5158a1c4c597486d90ea08a430083d30c5a15f458986131da221b243ac3d3045215f40d48875130212cc4368481046205e403d88b6930315f437a898090eb22ec43a8aba91b3236442c857d0abe158423b857109e22932389c1d704af01ec12b461b8216161420386eb0c3618ac25fc481045218041e9861d097e1c4c23a85b30bce182c3098b110d422c5a30dc3d304521bac0c3860110b215f42af8561126211dc2b884f10c26186c29f4585804a009c2c2485990b224fc489839b0ddb01ec1ff44078b121bcc1f886c91c2105d642c891300f605d2022c0450125042e300862d02150cc65bc8b7306ad0a7e1698b748217101c57683310dda101c41083310dda101c0858b73124a28bc1e98b7f0c262dac2dd85d5046a0cf45c18361053e09b403a83fc97072a7c73683610ae20a7c2d148c38352273c1b382d1053e230c1754b7f96fe0b4417581d504d60a7c1b381a915b52dfe4e78ada96fb0a7c13547d5890a2702294c6f51345101e19886ed02162dcc5bc840716d614a42dd81610fd1101e19886ed02162dcc20387d496f302a405b82b307e209b400e809296e70b0c5be4b6583aa0be2203c2bf080d273e0d48339046a050419e85b506ca01d414f826c8fab042c19886ed07a62de43ea8b111562273c49a47d58faa2c4c5b98ab28fab2dfc41387d516ee12043508b6510512dfe5bf82f105da0754168826f067201d45c0c14102ed2dfe4988b7312192de619883d316f21bac5978adf15892de608583310dda0f4c3758b79106a2dcc40a4b7996f228f45b98a2096f306a43788179028201d412e826d067a2de25b9c39b07fe2dcc3484b7d84d609b40f48b7b819a024a5bcc29f06c92dde2f785a70be237642308509106d2dce0ea807504dd2c3e15f88c383aa09aa0fac4850d79042e198810b118608ec0fa82bf161d230e198810b11861bb45b9884296eb07541754b738c2a17545b5861d028229243788b1e96e32db43784b6f844e00ec13841f583ea009c29e4b6d828218720fac4fb06660bec0fa83851c220fc25b5c61310e5230e085822907a6158427888c282c711740b1830496d31bd44c24b6789022d9622a892a961f168c212809c95bf0e6c1fd49418d422512472c6010c5911de49f84b31279042e114833107a6115408584770afa2a8c53185a5872e0fea23bcadf09662b742b0855f0bce13c42d2857108ea293424085ef15c1042e22a847704520cc437683d311ca15f4085848108ea16cc2f288730c2625044e7c39b0d8b1b142324941958a1214558410b8216)) (q (ReplayFast.packedGroup 6 0x175c379c56513d91b461fa8385071607d22fdc3f5070a0e2c0fa80788ae311340fa44bb87461f0a0fac2a9090214fa09bc0790bae113c2538305028204dc4f685670aca12ec0fa87dd122a0cc442d41f5897601e409b85d713da158c2b384a703ea1f2c41a81d705de0b4c3f641f5897601e409b857103ea175c4f685670aca22441e985a5111107d603c81370976175c4f685650ae20f4c0eb847703ea0bba2b8c5d713da15942b1856711762aec03d8281157512ee03c84a70ae212ec3ef4571826e01e425d85708b6b17ec15445718bae27b42b18567094e20dc3ea8551102112ee09b8079089e0c142eb89ed0aca158c2b381410ae213d41e984bb08ee20944454571957a0cc445e44bb957a29644c485510ded04de09b840700f212ec2538a4f108e113c21b830502821bc4591450989fe139e0f08332897704dc03c84bb0a120e8c386844f09ce0aa2284c079089e0e8c15484810a1214fe38c85ee8a1301e41d1870d089e0aa424084a7060a050421b85090de21f3c71a87d88a1324cc71a88fe89cf290c2ee85fa897704dc203c5630a7d078e27f81e30665096e02481ca826f01e4253825b089e058c18281370976101c28484370ae220b440187cb101e075c3eb869107220f2c15484e7035e127c39b4571889e10dc2b88a3710f628540eb852f0d220e441e582a909ce069424f87648ae3113c182843702821bc45ac88b28a13101c03c84a704b6113c0b18305026e12ec28488150f96075c3488397101d1426203825b026e0f4c2848a2110f601ec1ff83971429142603c844f094e058c1828023080e096c09b83d30ae222cc559807b07fe0e5c53e440780f2129c12d844f02c60c1409b88bb080e10dc51e84a7106a113c18281410de22c4a203ca3d106a05040118abb080e2c4a25dc14110b612ec21b87dd11ea1bc449c44bb8fba23d40a08023122a24e4203c07b0b690e962f385d0826f096c03c84070a1212ec03c84a7089e0c141e986d10e221bcc2be86a1090208a41548391074a1a4409b81d50f8a0b8c101850303a51c4638884810ae912ee25d8a3f10fa14bc2a88a168977113c1e98839107a120425d483d9bb217c40eb8551111520e621b844f060a05040bb86f105e20bb445685ad049e1582284c079094e096c2038509106e1bcc24088388de737640eb87cc8a13096c2038079089e0c140a084a702c6008c28486f309ea288c4128a168de7286c19888768a1301e4227830502821424378883909021bca41cc44f05520e1402583ae8de737640eb88b48a13113c18281410ae22ab419888ac880f01e425387df04b601e4253844f060a058c28488f7080e15c6227830502821bc2284c1410046142437888ef06622122011c42507e200a4011801d020e12a409b450990a62434198c07b02ed096e12d856700f2129c00c85670bae0eea12dc56700f2175c5b5844f060a050425383d304b60cc42848a3d09ea15841148b0f0cb62592284cb230de2211a198c25b06620f4c2b38967138e0b4c1148b0f05d50cc62b380790bae2dac227830502c2129c1e985a91cda15f4350857104520cc411a85c30b9a142446187ef107a177c42a425b80f2129c2eb856716d6159c1e9895311ee1f7c4a1893b1cda15f42b88229139e170c2e6853511ba0b6c4a4407984b601e457644f38ac61bca03cc4f300f22076300881680f301e42dc825b103a20e457983d3109a39b42b8871910ab179c2f78481150d213e2478a68909b1a84574483984b62b8a410c3970a15207612d8924903324fc4a0894c8b73158c2dc48178aca18b23f0c38b0fc11fae1cd86de84b7096c03c856504611f8650184a508e91a8e49f8913128a1a8c481425b91ca096a3ebc7cb0a5e20d23eac8370a5e1f3212dc25b00f217ce21b823084b701e42f9825a8fa712242428a7e8fa317742ef89b08f830e5430dc4830dbd142629a8b1884b7096c30d8509166e1b8646681d70cb626ea284c5090dc11ee60eb8dd88d5b1214535463586ae0b32133c48914e9096e03c823104ce096c15f87e08be71bcc1fb843307e917061de8b308b731bcc1a545b7953a075c4aa45b3848208d2297c1d70a1914a637a89ba89e701e4118c42507e507362e185cd0a69042e551881d08ee226a03cc2310216187c03c84f30ac620642b387c103ae0732279c2310216159c2b280790ac60f4c294852f08ee075c2b284f28a5f159c4504529912e11dc54f42318216159c2b2861f00f2213c48587d300f6158c48d856512160f4c1ff839711f507d6169898680f3042c2b285630ace0f4c30f807903ea20cc3ed87c70462204a0fac5650ac6159c0fa8859077b2d642db41f5957216e445c407987a607d403c85850216158c30f883700f207d403d828187a60ff203cc07903ea042c2b285630b6507d60fa828107a62b7a140c10b0ace159403c86f510bd07d6085856700f2158c1404079821601e41e983bd0b0a07d21dec565122d07d62b1894280f3187c085856707a60c7c2b185650f72215403c884c821707d4085861f1041073632d87e4821707d40e683bd0216058c30085d507da1be4224840305f6172c2e685bf03e2072a224c2f906660e9c31a43bd839a10dc08581f50779102e164837287b3123c47d43bd924a2bb44508ae315b6075c2868691077a2bcc2e989ed14d228bc1e586ac877b) (ReplayFast.packedGroup 6 0x13f470884ab077501e608585690c3201e41cf83a7016217ec31683330772173c2e183a7073e1702316c5cd09fe1c622dac5b5144d17ee190825d05c611da2e0c5d50c02174419680ad015e0d5a058c10b0c3201e41d3839f072200640af815702b602c42e081e107761a5400086f909021b7c37d45c18ad22d5422440b18ad2136c058855f1c210f661ec89071272120c49143d98b821aec1ec45c191fe122448c45b5891e282a2d7c98d091225ba02ec05900ba08922d6c79d0eea120c3c740798ad206cc00c815f02ae37d40ad85690baa180403c841501160bec17c85cb0b9a16fc4e281ca855715a415585828ae31b2423b423d8042074c11e80b888ef11dc1dd455f83c2112225dc0a50162111200cc4bb00320e841d4844d0c6217941c683ba8ab7377446a450f89f215cc2ae44f38bbe17aa278c53b0a6a08142c344bb829e006600c80f70206254c383893a8957136c4e24477815e0902195c32b06e911c62a98900881323fc2a9893687770cb4015834b82b61c62196c2e305ca00aa166c3f3065a11fa0fac34b0829006600c844f02be0bfc253842b03ea0aa4238838d0c7e1c620fac3a302eb0e141f8401980320b340fa83bb0956102423b8b0d16920e440ba44ab80320b340fa83bb09922ad445a8af516462c7c1ed8deb0ae216ac2d783910ac20ffc12782ea8777053c1d483a1089a13242f284c301e200ac1c6c5d50c020b8c27f85d083eb0e8c0fa8dfc859b0b34204847707760e3458643bb87460e441dd838d02eb05d456544778812053c29444098a7e124c24780f70eed0fae248862883eb158c0fa42cd963e2bd41668391074605d455a438b9bba2692166c571029e2c8a12fc5630c59096e27e876c83eb10540bd81b385f6097c17c417587b60fea0a7c44d04b5006600c842b029e136c0b0c0b3033e0b3200cc2e90031042e2ea856910e500661c6810b02ea129c00c83d303ea156c0b083f307ea02d4013838b01ee048c37a81b3136107d64dc8b4b1bda03dc3da417580320e345918b21134a177c2f6855314fd058e29d842d0532161a085c10b0b810316190833905260312085c10b0722058c0ba8aed07220ecc54b41758d8a2b52085c3eb02c60f4c0ba810b07a607d45b483fb08ee0e5444241f5902610241ca880a82eb07d42b489a107d6058c3008175169219dc4218b711491101e27d82ac87d7187c0fac01903ea0fac1f983f5016a2d242f287e087d7175430085690c160fac3088b4887d71fec5a388c714922cf454b83318a92375a177c2a30b2507d60b18b1f02eb0cd43298aec82c705d4253844f060a05042eb801907a607d40b1833107d60e44203856f08120fec1778ac488130fec40944078722175c20484bb080e0bbe25582ee89771f1c41f88331016153c4af44ab8c2221ca1f5c175089e0aa40b181f5093a1f5a198c16303ea05d400c8b1b11622c745888a790a9e0cc41c8895e8663113c12dc49d0551058e0fa8175089e0f4c0b1839107460fec3258ac482c705d4253844f060a07d425d81410552058c2788173034a096c198850f1189096e56284ab0efd058e0ba83eb0032058c3008569089e175c22280a505f60be42e685bf04b513c624e8840897705042278b1d100615a41d187df0fed07d600c8175089e12ec0fa839106322cc44af88c6897705d41e984bb09e20e441fd8ac689e305d422781f48977113c1d181f4880f2d144628b2f03ae071c288417582ea0eee226864b16910e36226864a86330c642a6855315050c665968551152505d600c8b1f02ea0c6219ac5df136d0c662f4844d063226cc3af8b608633120449587dc82eb1b440b0c569097504de1d181150b9616d208ac3a3004715a417d4019804617cc09b8161004600641fa838d07e610b42798115129a2934351411582c204dc011801907ea13cc1f9838d085a17a408a881882c3008c00c83f5071604dc03c81610c962a3a0b0c019004617ea00cc137129e01e40b0856502ea1c4409b8319003229244618842863304dc58f417582c2008c1dd416182c204dc2e041618b72008e03c8161089e0c140b184a7086e008a0b0c079089e0c140a084a7026e175c30081610c1a16b42ba84070cee158c18c83350e8e1f6c49a81a502e90cd62af833509e20cc439f81a502e513c62788ab8866b1fb4558431989560c6419a440780f2175c0b0860d0aea113c2d683050282129c09b84070c8a23c43ed8935035205d2322c44f060a050440182ef0abd16b640e81608a1f12ac39f42ef8de2113c51d887903ae05cc17781a50b5a1d8428784ab0c8915d62b3887282c304dc0b084070aea2c7a401cab110561fb619888b08fbf012417c47dd891e2a0c3508a8a8faf2cbc3eac8c50e0312fc4da457596922cc454b8551091e17c20b0c079089e04dc253830502c61c4438083eb02c210ec05c8575093e041c024803d063a0adc11347c589fe0bea09bc7c500f204dc3ea83f50716192a3eac60d0bae1f2e2b288728f8b01e409b844f0c951c9e0eb86908c97127449443bb80f215942eb83ba846f075c4664137826e08c409b82370052192a11bc079026e15942eb87c5046e0eee39383ba8f8b01e438881370c0208dc2dc85d7084a10ec28b83f7003a07e407b831d0f8706ac1134719867238841904237826e01e4212857507ee009c00e82368e23))) (q (q (ReplayFast.packedGroup 6 0x282a273c5e5143e139630683ba89bf022c0e48a191462040c512839b012a1a4225cc8ab125e075c32d899a88ef228424387ea83930064300881708ee2cd423b8019039216a44a141c988ee006404580f5020628fc0e48ae301ea1b8c3d441c9914a07243c944778c02205c04580ab08c72c2c465846312a2075c32d89b888c703d408187b50dc62bc2055c5e508ee02aa18dc4a50bca0c6a177c2530ab20bba12ac92503ae196c4cb40ab815609543a183eb1115095612a80ab03921d240eb865b0ea9095604580ab09ca040c12a874302060794450425585ba005c0d787910896118c25c8141067205f4114807504a9118e26f846289cb22ac0e48794815717940558477894a0c6e18d828a8157022c5198a4910fa02ac47b852f0a9e285a055c76702061b8c517409583aa02aa045c15f0116187c22a84d909ae0bfc1f8801d0c6a02a404a817c8117057c2e985e50c3e115426482ff09860fb41fd832d011605f21fdc6010d621c621efc54f0a5d0aae2a2867c85270e6436f4281882e0eba0adc1d7083502b61cd886e81570c4c11640378f061f043bb4019806e057c0558281055602ac01b828102be006430f8161015a19d42e785c305ca0bfc21583f1003a0434252847b02620a2a056c0190c3e0a040af862d0baa18042f2828708aa135c2e882ff05ca02b2055c15b006e0b740af842306720a4c055861f02c20d5a0adc03702be0b7438c802102b502ae0af8601069e1ff40558527005a160a1b3c49114cd0cc605a844084bf12346ee41e5890e18a20e4c2a306cd042e16e8e40816310ac1f940a5872201760f782ac806f00dc35d82dd1c82029401b805d0d76072453f40a5814a00dc02e86bb00321be40ad40a5806e017408586190d7602940e48a72814b03fc052848501620726000815b85ba15a4323815b01fe18c417d8333073e07da058c6df0bde0e442ee870d152102962b48a9d0e52120c058405d8032017456d805d006e191202ec019006e1a8c01b805d161a29cc247875e80bb006401b86bb05ba03fc33d815b014a158c0a0805d09061f0438580b18c62291436f40a585ba19ec0a080a5160e2b1c3e0805c814b0b7433d81410c020cc427d85d50bce13942e8845708ed017602e8a58806f00dc3008801016218fc12f80a5073e072449d8801016218fc300825f014a0e7c0e480370032249440080b10c7e180412f80a5073e07241c88037125e186c01b8908839315a42b882dd0d160ce40cb815b0392139c22441c983ca0fea058c1c9006e245c40080b08393200401b801907f20724058c2dd01fe006433d815702b602c41ef847709cf00841fd4477875a07dc15643df88ae0f7a1fdc02b08ee02bc1ab868a80bb19dc02e43df8baa18042f280b10ba10eee189829c839324ec49781b3924a112c1ef8908815b2d8c1f8405d8f822a5a01bc2e900ba2004140803702be187c26484c303921f1a01bc1b3003200dc05684e707761bd44cd43bb89f60eec1ed83fb07220ab40ea865b12f60e544cb43bb93122aa452c865b0896120c0ea86ff08c102b629180ad087d0cc61dd8a7316162c04455833114650eee2c987db0fee19dc561889306622962056c523006e06cc00c863f015a02941c88595073e056c0ab8569077617341968333053e1b9a1ddc5690c7e15c411a8357015e0eea2cac59508961b7c241897b0f7a2a422cacae9145e2284578833114d1029631f85690149164e5748af114d215242fd452390060a0201bc1b30502006401b87fb09cf0a042f184fb0ad218fc2734037900600645768a49118e2d1c59e8b07136e0a8c2f0844b0b2a164c2918036815b15a405648038c02097a3fdcaed158e2a5c3e08b068fef288c33b8a328fb72b2433b8b0a8bf717ec4504675867219d419045fb95d228bc57885730b230a8c2c843ff849e0ffa0d9c6f5134902b60d981c9073e02b405783570bf50aae15584c9098607262b481b3074e07222afc2890469139e27387fa8777157c1dd428180ba254c140801900ba1bac49247c782c21fb2140c93b00bb017435d87c702be2b2c0be845500ea0a0417f47c78f8e006437586f5132d1f1e3e389a50fb637723f6c7fd015218d23f0c42b07e11f766ee89928fb7122453f47c780322b6a2aec2290ab91dfe6ee88da8ec3080c29d475f9bba266a3a3c56313f51cfe2b182f886cf06bc1b347079bba233a368cddd11a51aee02e86ba87bf120c1ef46c9872a169a35dc0190d761b2436886fb961a2b2c3e08a9c8da312146ee899b090a377436f8989072a25ea364c0190d7619163228b228d772b6c351caf3109e1a566ee89968cf718b41dc8719003600a41d682ac8cef112c6f0464b803600a41d645a78bde169c23046478c5a0ee4199464594fe2bd432284890dbd191655a839514fd18c627f84fd0775139e1cf84e6839318b42b482fb06660e7c0e483ba89cf19ec27383ba897718c42d6436d890a1224246876a86d7123c56940a589761f1432383ba80f3177c2ee898e80bb01e405280850baa15a44f6805d054a111202ec079014a18fc316810b0ad20bec199839f077217ec196836b06da0172052c5d50ad201e44f6815f02b618fc058833305f60e7c0f08e1107760294222463f8ad2007404583a703e918c6243848b14f917064278ada8957268c24189788163056c0ab815f09fe) (ReplayFast.packedGroup 6 0x170c17182a901ee04041c88e2d03f20c746b686d903661f9c6d2815f02c223140eb894c82c30f6c49687271151057e0af82fe80e7022c30080210bae025400c86130f960404143844d055208dc1c880f7029e0724305831d09de356436580850be6165c033858f024636946d58cdf04e605846998073083a0f5434842378bca0a020a7c019089e057c38c802904cd0256045814f050e008404a844d0552254c1c882370d21053e00c860116be15bc010840f029d0a1e010849b0031099e253867105fd074605480a706ad025604a88c4836722440eb8914807f089401f821e82c31f5c4a6415b8a8a2cfa045c103004300844f2808a81571f442f54021811600841778286804300840558157861618ba055c08b0d2a37744dc871d12f50086045802105ba02ac16882eb0cd902ae0ab802105ba16ec045801902b6184c3e58161015637640eb81b30dbe37741cd885e81570dfc1cd80ab0dbe2142055c4e70155058600c85bb0c261f2c1c5415b80420b74045825d0f723774223886882af008416e808b02ae0582010c15b01160744133802103661b7c1cc888a84cf022c0ad81d104ce0d2c36f839916b21c1a1a5c08b02b6074401080ab04cf006430985d90f9623ac6ee898883a31a5404541578f721b42010c15f00420ce40ab867482b7022c0ad826703a10c5e18182a084cf111c1338b0a83a3111c3ee41619bba21820adc3170031022e00c81d10b760b741a581610c261f2c1ef815b01150f7e44f8aeb154e248c26f8a6682b7057c21e87fc81170f7c3ea815b119a1b7c1cd808a82b722a40ad8aaa82c307441a5816087bf24544a6885b09ce24b20b0c019062e2bcc0b08019062e0fea1c5c5cf0032057c32184d10fd90d2e00c860f0b860d2a149c0b9069a0dda0e8c1d107160f7c00c831707fe1fac1498a5687ff23ac55543df83a20e2c00c889f154e2bac18b8acd07b613d453383970ac20ffc3484317899a187a0e8c38b062e074420d840b062e074400c83df086e0fea1efc019113e248c21b8aef07be299a205c31703a2102c20dc16115d5102e18b8af303a2176437983fb8d1a102a18bc31707f62bca205cb090e3a29c21fdc68d16190e2e0c48018869712847164161960a0a4c54a4157803202d426885b10b0502160ab81608043159400c861302be02140108718810b057c2c483210672021426784d10d11099e1498a9a806f0c2c1ba402d887210c405c4019806e00641a5802d02061c4c498402d87f600dc00c834b005a2c4c1338ad086970d2c01b8019071603dc35f83fb80320d2c01b89f487170d2c01b80190da62b8a1a5c019006e00b459b42eb85d6075c20542cd81620b3211ec5e70ba206b628081ac806f00dc11e88b5097e2692187c5030ec100de11e8037020624ea01bc30f006e08f456d893b091a03d43cf430f806e08f41c54037847a00b449c8103006d08f61a583fb09260c3c11e8b5901ee1d0a205cddd10cd0fee187883d06950c3e1a583fb0926123c187840b01ee1d12205c3fb061e00b41ec43fb86960c3c6ee88cf077b15442f843638c2a102a18bc15f062e187a1a5c02d061e1b844a9431789b219d2187c10304790c0e0ef81ed00550bbe177852f09e62372177c2870aa2242425f897a850f3774435423d847a00da12ec44712a108f611e84850be209562a882539bba25ea11ec8a104aa265c6f680f50f2100de0168019006e2cda0e8c15f06720ee438c818702be0ce40e8802906420d3c30f845509ae0bfc11e808507e1079618a862e806f00b4466802d006e025401681e5006e16dc4a94037805a2c8c0f2803704a600b412e425385ba094a01bc02d03ca00dc12ecb0d01ea1b8c3db403785ba057c21183390cea0cf4114816106060f4c2be803684a7057c1dc8e1e83cb00b457941b39bba218a055c7b90ab50256380894c811712fc4c34037948e0d8c0d780f50f6100b6016803700322c52016c02d006e2c7a016c0ab012a00b401b808b116a053c1c881b30d21022e45a808b03ca106c27381d7124d079648684bf12fd022e045891881570254016803701ea040c05588a3111a1cec44a87eb09162202055caf515b6139c3bd8a510732122c36f4095806e22d404a80370366269432d893a812b00b401b80ab116a040c30088170bca2bd404a8ad708960c4c520828a812b2bd4081809505ba14342a78a0d05de094c114833913d62b6a0e4c025069506ce0eb893a8117225425f898c805b174c300815f0bca187c22a83fb0992135c26c802d05ba0b94261808b0c220a1c0d94037900200da0d9c1230366021405c834d04ba14b418b8372836717941f8847b003a127408640ab8bca0c3c39140378032022c0e48037147e2bec55e8a890f820fac57180f70f5100de01b80ab077a253a055c1c9015600dc23b84b90366232c30681e511161f0445041b388ee07240558037011612e41ed858508c618340f281b314d2137e0eb83970d2112e648b8ac71592224c0eb860d0d22079452c8399155111de0458037097107962f2849d1c5900de05581c909be079408185e501ea139423b80370f2111de081847702060fac54b8a6909cf0f6c2c244e589ca2b220f2c4df01ea022c081879503ca2b3a26fc0f50156072426f810309ce287451587c11421139e2f284e707b6148c3f58481090e17d43b145238b4a)) (q (ReplayFast.packedGroup 6 0xa74304833285c7140429d42cb8ac607bc2848df906660e2402582c181d600aa020c041035509fe0938d24846f189403141e3862a04fa0e5c2d9067e0c1a0c5c5670c2a0b0c2d1415d811e155a060c5630fbd02060608080823715ac0f1410d857e079c11340e78096389408440e383d627ea070c04b075902be151836481072be4531848f15a9011e04182c0803f02cc05a8586800317542b180011bf207bc1c583330622172c2e285bf0c9e257407780728003158c0238001011e07ac4e94001808e10dc02382e30ac6142400083a304ba0be40ea81ca8003000402382e3015e007c08640af8002011c17185630a1202bc17d84fd095e1b544f940d5879a1c82057c001008e006405782e30ac6142406a84fb0a260c7407080a9056e1f0a070c31d040e0c14165821e81ab035402385630a120b8c1cf802b08ba057420182fe81ab158c19981d50002006411b80190ac6142402382e3015e00041cf802b095e175406a84590bce0384071831d01cd038622c847a81ab00642b1850901c2011c17180af00020e7c01584af07f205bc06c80d50ac61424122858d063a0d446a28d871a66365c13f818b0cba3a6c08d83011af2081c2dc829906a903862b1833303aa000400c80e1046f0f6414080e990460f7a070c0190ac6142402382e300020e7c070802a81cf30ec2e840e181ce03840a084af046e11ea000c0f701d21b2c00084cf0ddd03a62b183a705f613f4284804705c603a21d3c04705c6158c284839f01d303a401542378bb617bc11b42e38ac60e9c3ef40af8ac6175430a8e290c160bec2088422808f158c28485d5015e07ac15f82f9066609c42e285cd0b7e13f402380830c9e14741f8801f0ed9097627e83a105f5085617c833309fa0eb2057c563015e27ec0ea825d0e1a0e8410b8509039713cc3b640af84ba085c10a85630a12072c30985a3086a0b8c17d84fd015d0b8e0e582150ac6184c21a85a304ba085c28483a1015f162c057876c8397158c28485d50ac6097410a825b0906180c10b8ddb05c60be417d85cd0b7e03c40e542e384ba096c10b83fe84b7000438242178ac60ea43ef42158ac6096c4fd8217042a02ec10484fb0baa182c2cd88e884b70b8c0f081f103aa09742b184f308ee096c17d447785c6075427981e103e209741ffc3a10ed90b8e15b82cb059209742b182f906660ea427f820705c60c1618e81ab04450b8e07b825d8ac609743ef82f905f613f42e281d50f8a175432783ff09e60c14171423787aa08da12ece2504ba137a21cc5330ba1097612e85631dbe14942ea84d685c711dc6ec86bc84bb149c0ea83ff0ac610e429285270a26197c32685d505c60d440048e2503c20b9c2e885db0bde0972171c61505c6029c0668288887338942b1864d0a4a175416582b70a4e07540f8851303c2085c10a83ff075a197c17380bb082e176c279843905fa0bfc2bb81990171149e2b185d5066617142e685bf0096147221cc5ef087114962b185d50a472dac00c44f38db6000432d86e489cb047c09f43ff87b2196c0ebc3ff03ad137e025810c84bb06cc12e83fa860b0c14015440b8816293a26bc6130c9e05f414485ff01d2118c05a83f30011134622b838e856709bc13882b3048d133e37c8001090a1bf2263c4cd0c39130e0d882af02a912ee4a4854b121112e62b183328957067c19044a7894e360c687824f1ad5129e253824b04a23432253cd0b049a35a2250c15d029d0a263058f2902f908fe144823e88ef097423b4331814e0cc2241c2e3076e168a23bcaf30dbe2c32157ce63055e09340d34195832a03840914463832e05b2225c22f1e31108e34e817d0846036c77d804b0012111e1c2802a87bf0f7c4e6848913c10f7e24283de88732bcc37d8b2288630b0c138425d84ba2b2a211c029004a17fc0b68e7b016a10764ef800887ff16bc24783fe88370a6c2c543d587aa2332205ca09067e26ea1f8ce1108810c1622e815d060a1f8417f430585fa0c141f8815d1c2105660ac830487ff25ac4b7848512f10b8e17185a283ef03bc0fb43fb88ce2bca1aacdab1b52361c6cf8da5070214942ac835487bf123c4e443d5969208bc504438b86661734150437f866613f427f836781de00aa1a5c881090a21fa177c2df05c200aa175c8891166120c44f42e388521102149c42708810a1e143876909262972143c48d090a1daa140c4bb0b5a0d9c56c41b38366099e3e985c084bb2a741ca8af2846f282478c895283af12ac4ca41c9839228545168483146d07262da8489090a28320d9ca9d15e6120c5914161867e1d6a06ec0dd123d053e22e830482030d34263408589120212063c909092a03dc3a44095812a12242468770812b298c24a878a8117022c244848d0eed022e5348085892a1e42028c7b709162a72010c0190c0200842eb80510c2e182c045856f0c0200642eb86170c16113424d84ef055210d421e8517010a2664149408b80320084028849b0c0200642eb86170c16103c28d405180a200842e7828701ee0b942e1807388f6146423a4051850e00842eb8019012a184c3e5814f00e617a40458601089a03dc08082a9063a35642f9851700ce199c3508da51b1e36a466f8d111b3e031c028409580e614fc04a415f8bbe26e204ac07301160972039c08b0042175c00c8287012a184c3e580730b9e) (ReplayFast.packedGroup 6 0xc3c171802a8007185c1ad84dd0bae01d4020800b08da13bc02d8003174e01bc031810302fa182c01b8005001a00bc1b4806100a500be020846d00b6000c5d385d70c2e05a427740058c2e0cac037861709de109c02580bf06b613741b4820b00a601fc124856704c201dc0da809f030601f4002802f07b900166468c97000a327203ec29b0b0d01de130824900a602fc331863d00ee01f413a8277005e330203fc515081e12c203bc6691d2a014c05f834480c70104236805b000601bc5d3800b06b613742eb8063049237dc2b6807701e2003203bc0bf006a01f431d86411d960d240da817f013e06140c0818306a6036c088831f0d0a01dc0968d29065e34da03bcc930d563232037c8df025a049c699406380de000c02d861708da13bc02085d700c501be001805b08da002c020835b09ba014c037861706f20104236805b00062e9c092804b0c2e175c17b8107004a07e428a860a80a7014c09681271a59014e0298c8e80c72e9c213806280df0184006c00d025a09fa030c0bf00ee0f94320809f069206d2029c12919ad003665d81291915000e02d861708da13bc213800b017e010403a835b09ba175c0dc86650cc619843108e9b0c7a05440ce8053001a21cc0dd8061000601bc00481b11d0a0aba037c00d0bae37da001c61708da034c2eb887309de109c164844307f201fc001806f0d720dbc09f872d10461caa037ce83022e0632030c873006a01fc1fc806101a60b242214061806a01f4124807700da052c0308233193e3354669829101ae0e041a18cc2801b014c0ce815106b6137400580bf0372198c31e8e870cca1884763805b0c2e11b427784270082175c302840f00c60de41bb80c7063e0d3407880d100ee052c037800d01b60cbc04d8232829734b464783c71a55034618f8e8708da03440a6800d00de349464583c71a4503c602582f70a2a052a068c07504d203c43e640c78c2e11b427785d7084e18140318377033e0de45a9840f0096031c21e85630b2e159c34483af0052009c2c7829704e603440db80f1005e01f2068c2f701a103c603a84a7046e03c2063c40f084e031c221427380c208ca078ccbd078e35ca063c0a9017b067c1ac40538c2e11b427780f100ea05f42eb8427033238fc0318289100e103c0a8835b09ba002c05f81b90cc618f4332838300b6012c02080bd0492159c2b5807d08860ebc0178035015200a40298269065e091a029c56b0ace03dc1ad839108be09840298499018e1a643d440c78f4a1a443d740bd8c2e11b42eb807509de05f40cc828916a6103c0788103009602f428a847301a102f630b846d09de03c403a817d0bae109c0cc8e3f00c6040c0a8800b00b6010430b84ef0bae01d40be81990512201c07b835b09ba02fc0dc86650706117c266816d065e02f424c80c7049b1bd43aa4237878a0f445468cd2817b01d425380bd00a5067602d846d0082078c3bb41518c2e11b45ab84ee80c300d4030405b8c2e11b4277805b01b204c6098851880b7185c1ba861708da13bc0ce805b02a106de11981b7197108ce01a8077107601f20dbccb3197e1abc65b41518c2e11b42778379051a054201bc6a9085612f41af400b846e01040b78171022600dc30b835b0bae11b42778427033e018c1398873069a0de400680db0015014e05f806d193233dc67f8cd7199e014c0c18419049a09d472c409b8466012c192802f017e026c09683c7157e01840db8d2b1a4e18e404f824d15f9026e01780bf013601840db8639013e060c74a8d2d1a520934153409b824a049c0838d2d1a520bdc04d8d24864b00bc11980bf0cca19a43108e9500c204b40938d291a5a093413a82a6801b08cc5a9819f017e13741b2835300a6060c0db86650cc21884192840f084e327c2c781750b0e328c0068ca884e7185c23684ef02de06ec2eb8037017e01040b88113046e109c031806d06b613741bc823306a60d940c181b70cc2014c0cf84cd1be20d64139829b06f60d546a58d4907a232821b2cd1d19120f4468f435386ca32940938d1c846f185c2fe86170bae01040b78171022605a6213806306ed052e1d7802715fd044e0b4814a80c7182c20783a6806f185c03180370c2e11b4277819f00c603cc07e816f0082117c005817109ba3b5c1ad823702260c2c68d4113817e04a41f840638c2e11b40258171017e01041ad84dd08be044c1c483ff06ee0de411984111912347403183530c6d104630b83ff06f2012c0b780db15fd0ffe23683ff081e181430b84ef084e175c1d3c51701a6110a1c4c16f024a1c0c1c4411388da012c0b7804106b6137422f8113074e036c0f18106874f060c089804b02e202fc1c48237074e06da1ffc61708da13bc0b8816f0082175c43981bb0296182a1f8cabf074f19941c1849686a70d4c24b438982e205bc092810701b20d9411b4063805e018a1b2c12d0252322211bc0bf194a34740178183024e08dc0db424b814e02d42214175884a05d20b2c19902c90346026802b074207e2020c0d10081026e0df824b01350166014802705ce105a002c5590009010630b804109520c54277805906f10d5620c84211a9901662138059056a135405c41a586aa28e43b381a510090d561aa882f03461e7a1aac1af03521ce2183c5630ca90c162b3826a83f301340fc429d862607bc15085c30b9a)))) (q (q (q (ReplayFast.packedGroup 6 0x387c176c1ed05b70ee4144c0db021108c618a831e81330c54211408f85ba0c2c33c40658ace17e477d8e4701323a1414481ab0906023c118806485ab000c54e41778d5a296a0b9c49b0a35000e4bd85df068a0e9c16a89d905b6000c53f85ef092607943bb40039022276424d84bd0a3605cc001817685b7177c16d8a6905b2204454484c5091a1ddc237833d061a0bb2262ca6908ce0e6c21b8a5887cb13341f2446f897a11ba1d3c2d5006225ec4ec8811142e0e9c7178a7e874f285c40883a7097b05040a484c714e512de4b78493096d0b6e0d985ee85ab0b6c1a282d513b20b640ab82ed85da242216ac2db068a255c16a8157119d0b6e4bd84bd05b5130e6f68756897b276408186b712110b6e4bd89d9151229a416d8a16896f03dc3a54345953a069614881a4808f0c2c07a81e70576112407f82270c12011c0d5433f92d612343a5431f868a0dea148ca89063e2a6a0d2c1a50bd900c619f829112c50046018801085230cfc14889bc867f276419f897a820f041c3f041cf839e091225ac44d047912ae255874a89630fa41e844ab8c5225ba029c0531aa50fbe10183ee8953088c10f80cf0355104e0cb824b082605f220ac6eb14e9096e12d84148837096c20d43f984b60fe220cc25b08310d8612d8360875f096c1d740fb84b603ea1a2c25b0689070e12d81c28603096c18040df84b6037a0d6c25b035908f612d823c85af096c16b44a784b63a821f0c25b07c1126612d89c2800b096c00242cb84b60b2a160c25b05810dfe12d837e888f096c22341f784b607da080c25b0201125e12d876c85df096c177402d84b600b2181c25b06050cb612d832c825b096c096448384b612d223cc25b09890ae612d82b888ef096c6f740b984b602e2015c25b005511ce12d8dda88d704f4010445f811a09ba22ec2dd062219e216dc2db00e1116e22e845a87bf0f7c4eb445d8e3e29d222dcddd12e111662ec826088930c2c15d8378861317646f141cb8ada023c137407185b20cfc2ef81cb1bba0c24246807088730c4411642fd88b60bf2219c0eb062f096c18b4431873a0aa21b3c25b01fe0d9a1c5c1f30ad60e2a186c30d0c9110be2b48342885715942fc44238c2e0de20edc56503b507ee04781fa8843158c6fc441d80da36e220dc433170910662ea8601071a270a20ac5d701ba11ac1b044119e5a09aa18cca050a9e275a0e3c319165e071c5a2440387620eb41ffc56913f50fe62ff85d108ba116c01540b5814e02d4222439387261fe21f8c489090a22021f2c45508f10f760648da887a3034c22243c583d60afc39f83b586c609c21d9c8e3091223821d7c1dd03d200aa1c9c3931009043e712810e8707126c1c143a7867e11ba1c9c33f0fdd0e261ca83b28707133427743278b8616ec2e485cf033901c6237832700e239dc5ad43818b9a170c2e485cf039e3cb402f853681f703b407d802a83730a0c0dc41698bae05a2071c3ed01c500862838020802b034c00a437b8c2e13ba13fc61504fd08ce2f3823286ef04ec0a2436f9d0a130a05fc4a3017d0c16161830485c7179c17143698ace10c201bc44d006d0d962de85c50a76015a1b1c0cd1f010ace2b382b28187030c1124361809238c21afc13909d50d762a18a8a86af159c2fc4355836a00621a9c5d50e110d2627d857b0a6a0a6419243458c2e19fc32441b58ada21ca0a5c5d70c9d034614b822b046901b65a18b4b0ae62d2202ac14b19b1005621481b4800f06f402a8251006a01b43398007068e005406881d882b313640ac425980f609621a1c6170d710d060ba855481b311ec06c8072851712941454297852e081a197c19706ad04c622682a900960ebc0138475026211ea195c39908cd0c962178586863f153c2a68a9c8253049c0948c84861f006c012810886030094014864b025a0ec216bc0ff01de06b2157c04b096d0a9e30b887285230cfc50b4289808605f206fc0df16a10a1e04e841b04690a06306834084ff159c337427b81b6059a13cc04316f509de0218092834b177c4bd415b834a3562064c0c9076a056c2a8854b164d056e1da8b330a0e0ed40ad427580520912139c13b09d509862b2864e846f159c0f489d28467140429a41fb8ada09c2083c027003a041a0fcc5670ada110a095c0d31c0501be037812a83b7185435c41bb8c120c8c20a40c981921a7c13d8a9883730c040fd41b78a6210e20dac59d088906760e7824682eb100c0ba419985020a1c1b68495091e1e120c6c7b10eb21b3c3a940d78ace0afc06b4185948627fc19f89b0830726b451f833f13f105863aa81610ecd030e061822682573564655812b1a41043e025810e83030ce40cb823482ff265c4f4833f145d05a622683a482cb158c0f7838a82a30cfc359414f83de1d1a0a6c60d0e49052e6aa81271a5d04fe2f2828a825b15a422441178b860a82078c06b04e1038e013845b05fe059417e40cb8196024a06bc1e704d5034616b82ec818f081c10e40bf8c0e1354277409f8b02168a04dc30b06c5020619f8dd506c208a45be407f85fe06ec17e4077803611ca03ac56b03e627ea031c1eb0ad60cca030c1990955016e1ae827907c9010620e8385001100de24d802f80960aa2009c56b01c5001e1288013000e19cc31e83470102076c27b83930a1500362b482f88017036c0a740058bce) (ReplayFast.packedGroup 6 0x17a411983af065a126407d831d02420cc406d8674824300fc2f3841b0242018426b40cd857e159c2f4826b04e208ec09c80f7093e033401d8131044d04e618e806b044d041e32d84ce813f15440208065057e159c2f4809f03aa27d42478931104627ba066c49f09b1027e1358f2d043e088409c831c80cb010430a804d0bae15d4020862f0316013402c820b0afe0b0c30a827f0aa20b8c1fb809f06ae03dc004806515f5027e020862f03161604105857f05861854026835b0ace077410c81e9048e09b40668093013e10ac0d381a10362070477383d680b3062c2bf830506d203342208711011a3cb43744041809a0164083870d0752158c12e874709f6179c22682b904b610641a88040820f013408380590ac61d1c2f480010bae0a9c5fa85d70ac60a9c309870d04ba1d1c27d85e70bfa0e0c18382b904b605ac26a85810b920644020410780b21c341c8804d09f604542f48001020e05d424a848f0e761dec340882e82eb377402c804d0e1a0e4427d81150bd200040ba4107820e01620bac9890fde1a044354107809a1d1c2b1825d01da078202cc04d00b203dc03f84810bce03a622680d880b3013402c81070aa203f4074410780b215440ba810700fd05d607e804c81d301fc1e58495086e05d4398405981d201642a884371bba0f2c41b81758aa222f43408abc820f1254247879681d315444d6807f091e1bd449840bf889e071408382fe80ff377402cc5511359013605f801300b201345344071833217ba026c0bf00b201342a980711326177c44e807f01ea15e43c6407f8aa607bc4fd8569154a13ec02e83910d02207a038c059009a154c4c98921053e02fc02680590aa6264c03889fb0c12377424085e7069213ba038c6dd15ad016605f80e903de01fc02c817501d202fc27d85d50a42101c4fd83910c0a15a412a85a7091a03d419f875700e21d7212ac64b05ba03fc1d2407f81d202fc0f7805901d202fc20389fb072215a43258e2500fe09542d3848d06221dda12ac0bf080e013415081170b9e012c26083490d2d01fe2f4839100fe169c188819882eb03a405f81ef02ea03a405f840713f60e442b48e2504aa03d41b6846682ef2734261895682eb03a405f81ef01d20164026830b017e101c4fd85690c9638940ba807f872208b415085cf0096111c03f84670d8205da12fca930dda169c1e983db14f61554537405981d202fc0f780bf0912016212ac0e1003a0e141858649084608b4132817d0aaa118a0bac40709f608b408b804b02120c342118535056a053e00f8358829307bc1ff40e9817e03a448482f103aa101c087c3910d8903a6074804d0aa612243bf40e9891202fc6ec81d500b30394203404d817e1d1c0f7804d017e1c342f4800104ce10dc087404d817e1d1c0f780bf0e8e01340ea851c809b02fc0a780bf0bd2000402c85630a1218043a3870d009a13ec2ea85e71296126202cc0bf0e8e075402c861301d20952072c3910b4d016605f805906a21c3427d85e7057201041a94059817e1d1c0ea80e500b207bc4b5865b11f5016605f85630baa27b405f870d0bd2000416483630e8e07bc0ea825500b203a62f480e881cb02fc00980bf0ac617544f680bf0e8e07bc16480e5017e1c342f4800106c61d1c0ea805901d303a41ec40e5817e1d1c12f81ef0ac6142405f870d02ea17a40008747009a13ec2f380e51bba262c4ac88d310c21f944c881490895097e2448255817e1c341c8846680b313ec2f382b90e8e1c3402685d5086e0eb41718059041a0dbc02040e58baa11541fc82e701ca0bfa05fc5e904be153405f84c5091a122425e8557052102fe2a685d904be179c2f480bf03ce09545448553166a159c15f80d704e201ac11082031e5a3cc416e804301be06dc2d180d90c2612ba2abc5d903ce117418880d707020a822a6c4cf0b52154409ec6f512f502fe12f85e9098a15340d984890522000c2b382bf0c2618042d1857f0b0210f409e80bf0171097e2ab84c5097a12344fa855104be25ea01fc0a9040a00fa2abc5570bd215640018551135a1c5457145598622176430082dd045a077c0f680eb035a0e922abc4c5099e15342448a8916b2222a2a6c25513e914ee37a852e8a6f125424487868a5f233c4b88b5910b914b64fe854b13a9149e476855311e514962a58547110d09f613e877289ff21fc2a5889880470e7c011447981ba0422096c569025911c623c854708e111e6482854b128d0ab60f784fe83e30ab4154845108a607860f881e100550dd61ba847909dd0ab615685cb055113fe15684fd09fe120a1b0c84b11f21a043e742fb84ba175417d85cb0b8a16fc1b0451d9bb224921f0ca770dd629821b5c48906d50116022826c85f30be419983a907c104b617c839f02591166300845889cf161427383d30aaa29b228cc5510d85145657b8b248a27070c11045078c2a0de227bc44d08fd13ce544854b1655056622a8158857315fc29a409f8c2a0ae404f80b889bf1404241c1050905136626c82a9073a03ea26cc45101f500be2e58501005e167a26bc5cb08fd019e0338220899f24242a88942898b29a42a88ae2897b1ea42a8877682d7036c0b5448381e600aa237c5e7093604c218ac2dd1c3e077c0f6808f0bb2180406f83a5047a0b5c07980eb06290e9606f83a4874f115c11e431585ba)) (q (ReplayFast.packedGroup 6 0xbc03f85631bf20e441658079091212543c440798bde169c03c407f817e01fc2a58551005e2b7441888b7156e0e5455b86ed07a6155428a40bf805e01fc05f80370bd20b2c0cc854b1bba263c4c18389133d02fe2a5855115ba2adc1c4851880ff10dc05f85df00fe00dc2f48071859601c205fc56500fe152c01b802f0bd2075c4c780e51bf101fe2a58551005e0472022c27d0902011201bc07f006e00bc03a86f508e100de01b802f097500de03f802f0bd200dc00086f5013b25c42a18972806f00dc04e854c808300bc1ae8a82806f1bd403f80f7006e03342b1825d008217742eb897510ba1f8c4b482170a1201ec04b802b021e184c07d80db017e25b41fa83db1712182a087c5630a1201fc01b825d12de17bc24980fb0e9503de06680410bba043a066c0410a8601fc37a8970808301fc017804080ff00bc2f485510a9601fc238893d000215442a5893d013a152c3ec8857019a244403d80f70796100207bc54b0f7d03362a588d70bbe10dc066407f805e152c2a9807f0dea26ba03fc07f0bd2000403f803701ee152c2a8802f134e048634987a080ff01fc04e854b0aa200bc37a89a6823b269c36e851880ff00dc017804d0ac601fc21b811d04ba152c1e584950a1203ec399877d0d021cf208ec02f006e01346ee856304ba152c28480fb0ea2125429f407f809a152c017807f0bbe043c08e83cb091e20a44578681155d04760178ddd00fd043e09b803680ff152c4cf848f0a7d01362a58551005e22dc4d388310bbe195c28c807f079610dc3408ab6806f013401b81070a8e2a6a083c02f1521011608e89f2806f013401b802f0bd20114087810714c2150c0008a5e821f159c01785e90c2600040018b6b057e16ec2d18435050d041e2f48001005e17a43e881070a86116a083c65314ed011601b804d005e01145308543013a297a022c037008a041a04ec567078901163098567005e0afc21b85a3076e10d404e804504d5041e01b8567009a00bc1f08543057e041c20a404d805e154c2a5810f15ce1224026410f806e00bc2f4814b021e04820a5c5670a9615440a583c515b9052e244862a8243159c2a5855115ba0afc0f581fb04e2022410a410f8002122403f4107937e07ac1da4037805e12ec01b802f020e1bd403a4107806e29a4083853a80831bd44b94037806e00bc2a885530a96010424483cb091e2b7427f8ae715a617542b184370a462a84340881a819b195c499404d9bba26ba020c54b005e18ac6ee898e806f00bc0208037009a03344a784711202212c1d98437045e23e425983d307b6155447e40cd890200bc2f4810f00ea020c032848d04fa08c409085470a4a2a4c0668a1282432a2c44180cd141d045640485471019043e2f4800314d2041e17881d5021e1cfa076cddd00e9013601b804c810714b42a389d080eb25cc2a38976806f00bc2a9854b006e122424a891d09fe278c4c78ae715ca1e2406681e51451010601785e9008201d41a583d903ae0f7c0cc8083019a07240f2806514f612142a38a76819b0b4c0a84075808201366ee804c80cb29842a38a64809b00bc4e08972808300bc2a5836b006f152c01780370f7e152c2a9802f1bba263c4d78dd90b4e07541c8873e806f152c2a88ddd134d00be01b802f009a01042f480750006016616e81050c0203cc0904037805e004c0268041005e25ec2f481a5000601642f3803701990166020802f0bd206942b3804d000618040a58059006f0754083402f809a0194081804d008200bc076816b034e17a40d28175006e00c2076c041005e05ac0328019009a03dc0bb80ed0dea253c4258b030a4d03b64b184b7095501960768041005e17a402681a5022a01942ef85ef090201042f4802f034a01340d0815e834f010437a89088343180427d85e7089a05a4713838d05ca0ea41d0802a82eb21744bb868312c505ae02680410bd200bc0d28139008200bc0d081750bbe05ac02685e9034a045427d85ef090207c41bd83a90742109c221849707c6080c47441a182ea01340b58041005e03dc37a87451bda10220bac04112f505ae02680410bd200bc0d2813901db0104017804d01da177c2f481a50bde12040f88041005e01342f481a5022a0e4437a836081db013402085e9005e069408a806592ea21743f1896900f60ff41e983db12da113c5c082fe805f00bc3a381ef0bd200bc0008041009a04543a381d50e1a0e44032865b1211019642e87e30d0225a2017c0ed009a01942408437005e01042f480030c0205ac16e816882d70104544804102d614ba076c0410bd2000c300804d00ca03b4544817505ba06460b4818b8a06137a0bac04102d7222c25f84ce81db25c442e896f09261d2c07e8b59119d01961298041808201342a8855300ca120424a8b350f6a07c41d083a901da03ec101800482bf13ec0f782ad07520e8417784830406074c6f488e8806f13ec2f3844d093600dc28d83a10831045627d811482730ab472083a102630b7c24140658082154c0af85ee8083013402080650c26159c15f85a30afe160421e80b9013f13542fe40658082004c020806503ce019402680f3013e180416e81050243175c25a409f808201942b382bf01ae155c1388f2d00d60882032c09f008201940268121008201343008567140d04862f380cd03d2077430082bf0bae) (ReplayFast.packedGroup 6 0x256c39741ad9ac6351c68a80a319e103c63d780f10f55066e0cd8370834f21045008329160906862338aea833f009c00e81088337045c05a8e45088905e62b4839f0cb105de146824b06b105d603680571ba105ae44f88711175053e14d814e82bf0df454d415d844a0a5c1b9415986de0dca0a9c3cd077d052e4ee8ce2828704140d541398c2e38da09bce370121045608a82a9073a03cc090c131062d03b62ec82dd031603b208ecec3117d045e05b8baa82230a840248e0681e315043d140ed88d2174205fc6a503e60102052c39908c216ac28540938bc60eea006c121014a00342f88997091225ea047c08f01260aca052c0a501fa04840068b4d11b902c60f78438814b04843aa8111024212544bd4099895e01ca047c56701520b14193826a810f021c38b86cd1469023616e80ec811717a40d2402389fa008a00dc01b0601012e02582ea808b07dc02240878ffe1cc40d78826810b184c2ba404b86960fc424788948083012c260400380060104188808703ce021433c85c30b9e117407e80f5002604dc251869708f61354269820101720814158821c810f01040098003062203f433c85cd075611742e185cf01f204dc01284d10d2e133405840858ada021c36b408381de0b5c30083a5017e08f2001c003011501fe0c087e88007016400140679b6a33a41e18db280bb15b40f3867905be013c260808d007309c401c826e809f072c0fd80398562091a001c04100fe017402081e70bb2023c0018679070203c40e5801d0981000e00981e7014a0b8c04a85e9000609241748521001a0d4403380851afe36dc6ba8dc1037a0a0c01c81d9009e054a033c1e700ce029400982e3012a15b408b830f095e026412380a905620ddc041411783ce07ec0ae82d705622d74474409983ce15b42ec80a104360262078c56d0bb20e0422f82ee812b012c1d8408f8082004c02e85e90006003404a85f080ff023c304844880bb01040f380670bb2017403f8679020a173c1c082ef01420e74154849b002a08ca03fc0a503ce019c07985d9020a0bcc0d6844d00fe08f2052c1e71e5a083c0504099826a14aa03fc36511d1019e2b382bf01e2020a02ec04100ba019c33c85cf023a0aa2033c0410206019c29c8f2d041e09e43e4406787c610a4221405d8082079c02e80d7057e3cb4033405d8082017433c85c30b9a13c421481cc80bb010400985e90722000c006846f0222123c24a879910de1e5a020c04103de017418881170af60814142874701490176045804109f601741d483a103de27ec30282ef02d1010603f855900fe010404c80fd094610dc1d585e90006003409c85eb1b82177c4fa8397131104e62f48003091204844cb4099813204de2f4814b0005026607e807f80fe022a04ac00d012a14dc244849509ea20843bc408b801a022c2f8407f82a201fc08880590bd204840018495091e1d3a020c5e9034a04dc09c8099001a27d40208ddd10e226da04cc489008303f4251855913d22bb44508997045e37545178099061a01040a14139826e17a40d28151001a021409c41518bce126c07441378bd2069409b80fd0297003413381398bd6177c19a899710e226b209bc5e9034a044424784950f3d04b6176822c804b0c4417780248243003437b407f801a044437b807e823b1204088411b87d213c208ac30b0b9e114c2288316822300342f8410f840a041e00f832513e103ee10183a4804b0b04012831681ef1404268408f861617640f382bb011e19e41c0826a81db0c4421940e5817e11ca03fc07f090a124c3a640e18546096205fc23b07dd02962148586813b0b5c1d24089811208da041c411044101fe3a7848d131901ee0cb811080eb01140ef836680e3056422a84a113e101962e7804d85c201ca022c2a101fe0bba020c19f033611f201bc2dd045a00bc19783b8805f0b7411685f7046900860598241069e1a2a006c5e9005e00dc01080c9008200342b5811b0716018c6fc831109fa0e4413e848300ca1234233400d805e008402080370bd2003407a827d0206019424680ec801b0084020802f022a01342a38525004201040178037001a295403d8a9300ea17a406481ef008a284c5818083045a0c4413e81a302f101160208037005e17a401080c91c8204e42e68065014a097a006c0750bbe17a406481ef0ad2003409683a3066601946ee86510089013608380418aa600842a5802f135e00dc0208ae701fa1a4c3d640418aa600842a5802f006e17a406480411582122436440418aa6152c4d781ef001a0e8c38a8ae6804300dc01785e900f201340208001000603d407285e900022a043b78103004212345304041806e01c402085630a1207bc25c84fd1bf2120c27e80e080e310dc01b804100fe013401785e907c217740384041809a00bc01b80790082027405f80f70c2603942f4800305ba2a044418a5309ce29846ee84810a36027c1a0807704f61c6207bc09d01ca2a0453b8a531bda1dbc07e8a610736121423340bf806e0134017809d086e02fc072c54309e502fe53b8ded0ede03f435a8a60809b00bc01b8079009a02fc066c56303de03fc1bf40bf8aa200bc2a5803700f2269c02680f5024101e62b380d703ce0afc11582710442087c188806a809b01e401b804d03de158c07982f880ff15941d1873f01e60bea03cc54b006e))) (q (q (ReplayFast.packedGroup 6 0x60c2a78046816b031c25780730bca0a842e7847f0256089a048c351006201543bb40738006044408c82f5008b02ac113400f80060034007807305ba08b41dc8037013605040548143008a0f9c03787370f3a1bc43b2404580060b7401b822d0152050c15b81df008a0344112404d8b9e170c0264073801e02d41f3800306a20034079810500e63bf40488e4d0152048c121806f02c21d0439b87590f3a1d943d8822f03523542039c10501e6003c05a83e7000613ac080807303be0c0c239843101da030a039c4eb00e503b6198812300dd030e00687590ea60b6400681610e821d6435987b0816b02d40f6800f0186025c21d8090818702d417a81df03da120c0f7800f0006176427581010a2e030c078802706a2003414083a701da01543db40c3804e048c1d380b3018504061a881470226064c0aa8171072503b60b080b9009102d600784eb054202be2e480738bb2074a007c003001e00dc0548f44808b18042f380ec801f13ac00781df0906011401381df03da11cc00180b500de01cc2f280ae808b000c00781ef03be040402285e70215011600782f5000607bc0ef81ed020211cc022810b893a02bc0648048808b17640c580448203120c05ac027016a048a007c2a101e6173c2e1800f00e502be0b0800d0e821cdc3d9879d0eca06a4057400f85420b7c2418105001e05141f182df046602a410384a8801f0a8416f800f090503c624e82d4801f0a8411385cf08da173421f800f07a1033e2ec814500d6033c054802c818f053425740bd8bca036205dc0311b2d02e60c28545030502ae05980a7059d028e0b386748137065476e832081330b3c063402b81c600aa045c5731655001606f80050bce043c119407b8e360e92024cce31aba049c69a404789c22c82022c0bb0ba1003e1f4838e8007003c001830b02720514251831e805b0674134400f82ae000c2758069027604bc701847c8007000c185800f063e108c251802d0b920a8410481e90d1d00b6001800f0616192421185d91bee145c20980030616003c2118649051a0c7c2518075027200b401384570172390409184d30d0d00b6001830b001e108c324828d063e128c08180750272009c22b80b90246134c23f802d094e16fc1d584d0801f0c2c001800f01ea040c3dd84af03c9003e00780470005003e001830b001e01143dd8000808b003c085800f053a0c2c0cd80030616003c022847701ea000c1858103005e0ad40f781f2805f009c2f38098802b0a3c02b83251255003e185800f0a0e000c00c830b0336003e1648015001e000c18580ff01de03d42ec8075074e1eec0cc84af07b9003e17a800e802b040c001400f8616000c15085c3020603d407787230b86173c04c40038616000c2e482a103de0c2c00a86170006172415081c502b2003c001830b002a188c04d85c50b7a0ad45ae81350a6a0322001c30b002a108c164800303ce005430b830b06f2000c00a830b03de02f401783ab081e0d0a017c0150616185c01784a306e900be1858015000602ac05e81ef00920bd413181d50c460d6c088810901b600bc0ee831506720324114808b036206b40d780a3190e32c40b88ca6805f00541858003015602f417a8111056a07bc10481d50c461a9c16a817706861014016801f0a72032401781b101e1000e00a830b08460aec00a830b056a02ac00184a303c6047c0eb40038616005405580bd056a08b415082df047e17342e185d908f20074001842f02ed000e00a830b045a01ec263833d05420b4431182d503ee000c08b814f07ee2d2420f810102631acc08ac8bb0a9e2322080c31913ed02f630b85d90936045424d81e081570c2c3248015861602ec00a409b8b920a84024860303ce04dc164836f0135003e00481fd06de0824007401586161eec00a402f80ae107a010c1a7136900560ab8131017a07ec18581db0542077c0ae81cb0616076c15080491c8203240f8802503be037c33c82b5058e00540178021054a040200ac2c7056a16fc064830b05aa1a9c05a8015094e0e3c1c8814b090202ac20f81a082bb0c2c0fd8131017a076c15080491c8203240f8802503be037c33c85d9055e04cc0c781bb025605720f8c4af033236a20edc30b05be072c2e185cf03b607bc064830b0256005423a8481015601b46d640bd82ae04c405e81df03da07362f385d905ea037c11e80eb095e036205ec3150bce0c2c15085cf05c2026409980bd056a0c940e640bd843a0dc410280bc83b70c2c15082df03960ad40f941b18362338a098c1fb03b603f4185811508da03cc0f8813103be0c0c0e582b5058e02d47018123094e13dc2df84d082630c2c08a846d089a0a842e682df02620e3c25881ca83e307ec185811508da076c226831503e2062c1c783e907a2066a0fdc157087d07de18581f2826704cc23f41f38542088c16f820683e3062c0988168826704cc23a41eb852611f20f4c5bd0b8e13a4739847f032a05f20f2c103033207fa0f0c4ef01a6145c213844282a70b3401383f481ab03541e6870f02a507761a6834f0059075e11683588253341c0948d0883a7145c113402185ba1c64010827a8117022c4448a5704ae203a0a5c14b1b51072e112829706e107263d9854f0f4d071613183788383022c3ba41b19396276a051c3cf078635946a580a31a2d06be39a87310e6e) (ReplayFast.packedGroup 6 0x841d584eb01a900760058103095d005600580f50bb2229c216800b00ea005400e85bd0bce015c2cc85970c15007600e802907f20fca00ac5c3002a0192010c35101750056453800b0206031c02b85c302c5002e01680150016023401382dd00060094010403395e21fd457640258946155401980a28043005400580f9011a00b401080fd08ba000c01285bf0bca13441c881b3001a0fea019c061057900b6010801500160234013845d05ba000c1f680370166028a012c02901be0b7430085d9031e105c09981bb006e02a430585651c0500860058015016203f41d5808d05ba000c01a8021025e009c4f9847d09a20184019867480430054005808d00520b7422e802d004a00840688035086a089427281c28043000c0108539040a00da01ac00b09460092016c00b002a02c407e83ab004a08b40ea845d000600d4256802c806b023401380b108ba0b7400185d9006a0354034824b0886028c212842705f900d6300856f0a5500b60d28889101e295c50a80e115310096012800b025e01a409d81ea804b0054005808d00520b7421f855901a2000c22e8225056e00da010c581006d005601086790b9a018c00580210cf2170c14580210cf2172400183510bb201140168261001a102c00a806d00ae03246dc4015801600840f385d9008a19e42e4802d04c203e401282df094608cc2b685cf00be0054135402d8042079c01682bf0ace2dba016c021001603f4001835107560b54025800d005600b4064806d00ae3712016c67905be170c2e485cf03ce03e409285d905d2148401680351add00b65b7805d007600b202ec0a9016e07e201ac2490562032c1238d131b1600d40df81d90cd60d1c72e863316b6132c6bd821119c900ee01d8226808b008400581e70cf2170c2e78045057e035c796821d027604bc23d4045804219e42e4804500061864184405581921072025c18302fe01741954045801600840f3867905be03e4047843e805701cc0438ae08043002c010802b095a05940158021086e000c00580fd00aa0eac16a8003001a102c00580f901fa0d440398025005209146c5800d07a900ae00580f9009600ac0f78179004900ae010800b095a000c005800d081600ac07e800d08160b5402281d5169214344aa854f15e1011615082d1008a0e6423285ab0a16071c09883188097000c1a8804b053a07bc15085c30b9a0b7c0068245081601bc02b806d07aa3632037c285085213c2025c021001612b4001804b00ab060c006802a8097002c01080fd0096015419d800d16922bcc06480ad15950176205848902fd0156025800b01f2025c07e8003066e0034205835105aa0eac0398d1300aa07542888691038d015662185d9054235bc2e782d10b86073c0228d8b08ca093c2d581150a15012e00584a300430084025813e809b140408d404b80421294005402b93ee26ac59782d900dd008601581ed03de077c0ea800300aa002c16a800d0816012c01080e3058100860108b3712aa2bca025c055005607540f782d5001a01340f681df0016012c160404d966e01cc15586911675012e006800300aa00ac20581ed03be0d44171820d028e0732015c04d05420b7c2e682d1001603e4075800300aa0d4402e84b905aa00342058245008a012c015802100de06cc195404b8756025c0438d6f1a2636c40258d8a810f0e541cc8aba80e70e5c1cc8aa680bb0a8416f82d1001603e402a800d00ba10fc0bc82c080bb000c205805c8097093c025406f93ee1acc45d4045808a227a026c2a1001604ec057800b02760a8416f85c30b9e03e4075800300de10fc0158149009a04ca037c05505420034001840b05a2017616a8b4b16922cdc2a7816b10e2011202ac0fd0015013602684db1c2e02dc04c404d8166029c04c40418f3a06a43b2400b89d6002a007c0870391002e00582dd013608b40f68003001e017408480db0cea018423e400f80160b7411681ed0cf2003c16d403f844a00fc068400b801601040268678808b2bac35989e680170174020800b0c4619e42e480bf021a000c00584ed0612120416a807306a2011402a824b0231011602280910f4d011602285510391011604880a50f1d010602086230015010602e800306a201140f784c1008203042038057001a011e205806d1b31011600182d500ba0d4400585d9008e0114006840b028e01543d8878f0f4e09840e48870808b000c088811905ea10dc0224047800601741a8806f001a102c02a8046812317c4043c5530aa21e92039c183077a102a037c5d9022204642e482f503a6092a02ec05d0cf2173c2e1800f01b10176079800f0016188c0b9839100ba01cc037800d0e821cdc340878080e7046404f8613049501761ce8120801f126c005c00b03ce003c33c85c90b9e0b742e180cf021a017421f400f801619e4026800b0cf217240f385cf05ba170c067810d093a19e42e480030c320c2421f400b801e002c16e812c8017003c00584eb000601cc1f3819902b501ce0018351001a1764039806f02c2011c0a3829d066e021c0f681090a0a179406e4087809a0a82023c18d0e81002e139800f018e01cc05a81ed0646176400180c7095e0a7421f8109004e0ec404885e509020d4408084790a0a024c30481f500161324023816100ce030c04384e30f2d030e2a784e10f35011e1a880550092)) (q (ReplayFast.packedGroup 6 0xbdc0028459000e0b74000831100060024187807702e5002e0008313000600341888a9d001a1edc52783eb1645002606880090016144a003c2dd0c0200142ec800f000e0224009809c800f003c00285d90a46165c003400f800a0b74300800106221764007801103ce0afc2b3827100d6010c1108533036e14c407284788023000c16e8005001e160403f8001062218041208e2b02d20c3a007c003000a000418882dd001e18042ec800703ce0afc2b380d7002609c411c804304f2106c030807a801702cc1208180800f0b7400180070a7100160008313001a2d2c001800106260034005800503de00742b580108017002c00f800d00020c4c00b806d16862d2454e801b119a0054114850e803715242c84017800a07bc077810301fe0b7430085d90036101a005c01f00020c44189800d0f6e211c0d18b49001601b45a184f9002e23342ae8014802708ec00a400b800a07bc16e80010622000c0a484fb080e004c073800701e6002c474401f800600340008313149d006e1d38402802b079c16e800300fe0ce405482b1014209a40bd82768023282452780811375003e0ca80c48017009400f8b5d064a189c0514007840a061c03f400580060014000831300160b74003800d00da015c0b780c9002a137418882f701fe026c6bb8d671a860044682806b043606ac68c8d9303a2016c02a400780020c4c00280c90622000c0068057001601b416e800f1a0a01ac10d8219042634646c98d771b02026c01e81bd000e350c0d581b903a20152007c00500020c4c188800d153a01b402b80c9001e371400d802b08da008200dc3c71b99003e006806d00ae0f0c6e6400580020d7c011800f00020c4417b810301fe03bc04a801b0009008e0008313000600340118001001e009c0f380ff05e617640414027800600340008313004e008e1a882d50816008a013c00f01fe000417982f70006176430082d7004e03ec110402781a6147c2af82ce801f003c00a800106220542004c0b7001216ca007c00d00020c441898003005a00bc1d58363081e003c0f3801b0071003e1a2800f0722012c0138028805f000c016835100020c4c1a2804b0045009e0138114801f003c01a4027804e2ccc3418a3c805b0b74001800106260c440068345002a176417b819f0042179c01780d509da06d4016824b0a7a0c842aa827a805f0c3c300871901b600bc295856f080a155405180b3032e16ca017c2890086036c04d8021068a0f9405180ab006200bc3d987650e820a8c0078d90806300cc01840278a9e009a01ac7b10f4e00bc437403389162bca018c9610252014c12888cc805f1e9c1cc878e805b07440048442802b00041af800106260054001800b00020c4c2ec80030c3200b41aa843e805b000418980150006002c001800106220c4c00a82dd0192026c006805700da359c6828d43024e010439b402b801a05d200ac00106be000400a802b05e6000c1a88001062600342058147032100ae02c801580020c4c001831100560d4416a800d166e102c5a5854f002900ae00083130006186418884af087e17641aa802101aa0d12014cb3710de2d22013c8451182292a011c067004633941e48dae80470f3c1e08ce68043067c04a401d801a23340068b491412293c58189ba8017015c00683510015005625781991b6d002e20580548003000c2ec800b0002007400a8085006e0b7411682b70152077c07a8145007d0056000801d086e000c0008623002a07bc16a800b001a102c0818351075600ac6ca40158016000400e8613054217241a985c30bb209842e780f5002a054c15085cf0b9a040c1d58020803b007401382dd045a002c07a809b000600040f781d50cf2040c00680370152051431180c90092008a013c0010c46007402b8003001a0d440234025816e01f414a40238f661e9c3c7869b03810076005801d054203d40ef81ed01de001403a401d801603d400580750bce173c170823305c60a640834015899a1a5c038400180020b7400586790031002605b85a08003002c03a800b002a007400082d500120034011839104662cdc3f98b42803b040c00e4023800600341a881030842007416a840b166e08cc5798399168615146d9401d87ce03d406340158012000c1a8800b087e003400e8023004e0e440818387004a015401a802902be00542a78545168100960c28183004a15140184029805a2cd2013c009087e002c017801d00060d440118027166a00b46cc4027820600a4013827500060d4401d815f00660e646d98d8b0a8a153c08e8b388077000c01ac3511b3100be0058103087e008c00e80030062060c0bf8185073202e43f8401582be00cc0528481002900b60458b30804f079c027402583061fc40c2401d801208ca00ac0f5017900260018351002a007400480250aca166435c40258016009402b85e300ae01d4214850109e1009600e800b00ae009407a800b020601d41c3802e804b002c07b8074803b005400e8025102e16f471940258016000c00a8075001a00a402f801d01ae102c1a883d51b090076005807507da009c216858700ae007c14c801d004a178c0264025800618641b286b8803b05b4206817c802b00740a6801d053a0054005802500ea03dc02b402582060eaa00ec00b01ea0072010c38f00e90076001800b003a10fc08181990002) (ReplayFast.packedGroup 3 0x12000c000824d0e91000e000800b000e003c002893b000618a2003c0070017001437a800f132e002c4d24007801a23da001c003000e2b6a004c31b0011003e0c48008801b20040044005800a0022005c4870d8d001624e831b0009000e245800280130034294800112a5001e2488003827a000a002c5e501d1000e484800180020c4c001800d000a007c003822901ae0f52003ca091baa26ea001c003000a001c03c4003800a000c0668003020600041898005000600642ec8601001211ac188800d00a22bca004c00d166d000e00382dd000a0004001835f001607bc2b185090011002e000835f0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30440 : (runProg 6 (evenMask 217) (s30440,get4 s30440 0) p30440).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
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
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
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
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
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
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h69 h74 h80 h84 h91 h94 h99 h100 h104 h107 h110 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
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
  have good : Claims4 f s30440 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4987 u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z942 u20 20),(R Z5582 u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z6420,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z270,(R Z5251 u100 100),Z270,Z270⟩,⟨(R u7 Z1145 7),(R Z5693 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2242,Z6720,Z2242,Z2242⟩,Z3521⟩,⟨⟨(R u74 Z484 74),(R Z5358 u100 100),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨Z1358,(R (R Z5831 u63 63) u127 127),Z1358,Z1358⟩,⟨(R u121 Z2547 121),(R Z6879 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R (R Z4498 u100 100) u117 117)⟩,⟨⟨(R u7 Z707 7),(R Z5458 u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1672 1),(R Z6064 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2858,(R Z7632 u116 116),Z2858,Z2858⟩,Z4857⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z5020 u63 63) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5606,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1996 7),Z6492,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3320⟩,⟨⟨(R u7 Z315 7),(R (R Z5276 u63 63) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1196,Z5712,Z1196,Z1196⟩,⟨(R u107 Z2274 107),(R Z6772 u99 99),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3663⟩,⟨⟨(R u107 Z532 107),Z5379,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1458,(R (R Z5851 u63 63) u127 127),Z1458,Z1458⟩,⟨Z2613,(R (R Z7192 u28 28) u80 80),Z2613,Z2613⟩,Z4702⟩,⟨⟨(R Z754 u80 80),(R (R Z5490 u91 91) u117 117),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1746,Z6204,Z1746,Z1746⟩,⟨(R u104 Z2924 104),(R (R Z7751 u28 28) u99 99),(R u104 Z2924 104),(R u104 Z2924 104)⟩,Z4889⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5052 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z5643 u117 117),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u104 (R Z2078 u100 100) 104),(R Z6568 u28 28),(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,Z3376⟩,⟨⟨(R u7 Z337 7),(R (R Z5306 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1222,Z5744,Z1222,Z1222⟩,⟨(R Z2342 u110 110),Z6806,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3974⟩,⟨⟨Z599,Z5406,Z599,Z599⟩,⟨Z1555,(R (R Z5867 u63 63) u127 127),Z1555,Z1555⟩,⟨Z2667,(R (R Z7276 u99 99) u116 116),Z2667,Z2667⟩,Z4782⟩,⟨⟨(R u1 Z823 1),Z5513,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1821,Z6272,Z1821,Z1821⟩,⟨(R u121 Z2956 121),(R Z7813 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4927⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5212 u91 91),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1109,(R Z5667 u100 100),Z1109,Z1109⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6638 u99 99),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3469⟩,⟨⟨(R u65 Z424 65),(R Z5328 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1271 121),Z5777,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R Z6845 u28 28),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,(R (R Z4310 u63 63) u127 127)⟩,⟨⟨Z641,(R (R (R Z5430 u63 63) u91 91) u127 127),Z641,Z641⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6000,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7465 u80 80),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R Z4834 u117 117)⟩,⟨⟨(R u84 Z894 84),Z5544,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1893,(R (R Z6344 u80 80) u116 116),Z1893,Z1893⟩,(R u57 Z3033 57),(R Z4952 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4997 u100 100),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z997 84),(R (R Z5586 u63 63) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1956,Z6440,Z1956,Z1956⟩,(R u126 Z3201 126)⟩,⟨⟨Z290,(R Z5256 u100 100),Z290,Z290⟩,⟨(R u71 Z1158 71),(R (R (R Z5697 u63 63) u100 100) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2256,Z6748,Z2256,Z2256⟩,Z3546⟩,⟨⟨(R u74 Z488 74),(R (R (R Z5362 u63 63) u100 100) u127 127),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R (R Z1364 u28 28) u155 155),Z5835,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2576,(R Z6942 u80 80),Z2576,Z2576⟩,Z4530⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5463 u63 63) u91 91) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1695 65),Z6080,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2876 u127 127),(R (R Z7650 u28 28) u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4863⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5037,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,Z5612,Z1023,Z1023⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z6508 u99 99),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,Z3324⟩,⟨⟨(R u71 Z321 71),Z5290,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1205 u20 20),(R (R Z5716 u63 63) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2281,Z6778,Z2281,Z2281⟩,Z3729⟩,⟨⟨Z553,Z5391,Z553,Z553⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5855,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2623,Z7234,Z2623,Z2623⟩,(R (R Z4730 u63 63) u127 127)⟩,⟨⟨Z774,(R (R Z5495 u91 91) u117 117),Z774,Z774⟩,⟨Z1758,Z6224,Z1758,Z1758⟩,⟨(R u57 Z2941 57),(R (R Z7764 u28 28) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4893 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z5195,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1076,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1076,Z1076⟩,⟨Z2083,Z6588,Z2083,Z2083⟩,Z3385⟩,⟨⟨(R u71 Z361 71),Z5310,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1226 84),(R (R Z5751 u63 63) u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2401,(R Z6816 u116 116),Z2401,Z2401⟩,Z4030⟩,⟨⟨Z609,(R (R Z5411 u63 63) u127 127),Z609,Z609⟩,⟨(R Z1578 u63 63),(R (R (R Z5871 u63 63) u117 117) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2672,(R Z7379 u99 99),Z2672,Z2672⟩,(R (R Z4798 u63 63) u127 127)⟩,⟨⟨(R u65 Z845 65),(R Z5522 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1828,Z6292,Z1828,Z1828⟩,⟨(R u121 Z2960 121),(R (R Z7828 u99 99) u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4934⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z5219 u91 91),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1123 u94 94),(R (R (R Z5671 u63 63) u100 100) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u74 Z2166 74),(R (R Z6648 u99 99) u116 116),(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3473⟩,⟨⟨(R u74 Z467 74),(R Z5336 u117 117),(R u74 Z467 74),(R u74 Z467 74)⟩,⟨Z1288,(R (R Z5782 u63 63) u127 127),Z1288,Z1288⟩,⟨(R u104 Z2485 104),(R Z6854 u116 116),(R u104 Z2485 104),(R u104 Z2485 104)⟩,(R Z4342 u91 91)⟩,⟨⟨(R Z649 u69 69),(R (R Z5443 u91 91) u100 100),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1637,Z6014,Z1637,Z1637⟩,⟨(R u126 Z2815 126),Z7508,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4839 u100 100)⟩,⟨⟨(R u84 Z902 84),(R (R Z5550 u63 63) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1898,Z6360,Z1898,Z1898⟩,Z3071,(R Z4961 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5001 u63 63) u100 100) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1002 84),(R (R Z5594 u100 100) u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u104 Z1963 104),(R Z6456 u28 28),(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u126 Z3303 126)⟩,⟨⟨(R Z294 u69 69),Z5266,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u71 Z1167 71),(R (R (R Z5701 u63 63) u100 100) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2260,(R Z6754 u28 28),Z2260,Z2260⟩,Z3609⟩,⟨⟨(R u74 Z492 74),Z5368,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u84 Z1434 84),(R Z5839 u117 117),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z6997 u28 28),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,(R (R Z4646 u63 63) u127 127)⟩,⟨⟨(R u7 Z723 7),(R (R Z5469 u91 91) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1712,Z6172,Z1712,Z1712⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7710 u116 116),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,(R (R Z4867 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5042,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1044,(R Z5628 u117 117),Z1044,Z1044⟩,⟨(R u104 Z2058 104),(R Z6528 u116 116),(R u104 Z2058 104),(R u104 Z2058 104)⟩,Z3351⟩,⟨⟨(R u71 Z329 71),(R Z5294 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1209 84),(R Z5734 u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2308,(R (R Z6791 u80 80) u116 116),Z2308,Z2308⟩,Z3824⟩,⟨⟨(R u74 Z575 74),Z5397,(R u74 Z575 74),(R u74 Z575 74)⟩,⟨Z1490,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1490,Z1490⟩,⟨Z2652,(R Z7249 u28 28),Z2652,Z2652⟩,Z4745⟩,⟨⟨Z779,(R (R (R Z5502 u63 63) u91 91) u127 127),Z779,Z779⟩,⟨(R Z1762 u100 100),Z6240,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7772,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,(R Z4899 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5200,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1088,(R Z5656 u100 100),Z1088,Z1088⟩,⟨(R u121 Z2117 121),(R Z6602 u99 99),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3422⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z5316 u91 91),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1235,Z5768,Z1235,Z1235⟩,⟨Z2431,Z6831,Z2431,Z2431⟩,(R Z4074 u100 100)⟩,⟨⟨Z621,(R (R Z5416 u63 63) u127 127),Z621,Z621⟩,⟨(R (R Z1601 u91 91) u127 127),Z5968,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2680,(R Z7425 u80 80),Z2680,Z2680⟩,(R Z4808 u91 91)⟩,⟨⟨(R u65 Z856 65),(R Z5527 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1838,(R Z6308 u80 80),Z1838,Z1838⟩,⟨(R u121 Z2964 121),(R Z7851 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4941⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5227,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1128 u94 94),(R Z5685 u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u107 Z2221 107),(R Z6668 u116 116),(R u107 Z2221 107),(R u107 Z2221 107)⟩,Z3498⟩,⟨⟨(R u74 Z473 74),(R Z5348 u117 117),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R Z5787 u63 63) u127 127),(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2507,(R Z6861 u116 116),Z2507,Z2507⟩,(R Z4454 u117 117)⟩,⟨⟨Z654,(R (R Z5448 u91 91) u100 100),Z654,Z654⟩,⟨(R (R Z1653 u80 80) u94 94),Z6028,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2825,(R Z7549 u99 99),Z2825,Z2825⟩,(R (R Z4845 u100 100) u117 117)⟩,⟨⟨(R u84 Z906 84),(R Z5568 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6380,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z4967 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5015,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1010 84),Z5600,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1990 7),Z6472,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z3315 u127 127)⟩,⟨⟨(R u7 Z302 7),Z5272,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1174 71),(R Z5705 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2265 u43 43),Z6760,(R Z2265 u43 43),(R Z2265 u43 43)⟩,Z3645⟩,⟨⟨(R Z518 u43 43),Z5375,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1439,(R (R Z5846 u63 63) u127 127),Z1439,Z1439⟩,⟨(R Z2608 u116 116),(R Z7036 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,(R (R Z4670 u63 63) u127 127)⟩,⟨⟨(R u71 Z746 71),(R Z5483 u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1726,Z6188,Z1726,Z1726⟩,⟨(R u104 Z2912 104),(R Z7740 u28 28),(R u104 Z2912 104),(R u104 Z2912 104)⟩,(R Z4885 u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5047 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1051,(R (R Z5637 u63 63) u127 127),Z1051,Z1051⟩,⟨(R u104 Z2071 104),(R Z6548 u28 28),(R u104 Z2071 104),(R u104 Z2071 104)⟩,Z3357⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z5299 u117 117),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1217,(R Z5739 u117 117),Z1217,Z1217⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6800,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3868⟩,⟨⟨(R u74 Z586 74),Z5401,(R u74 Z586 74),(R u74 Z586 74)⟩,⟨(R Z1498 u94 94),(R Z5863 u117 117),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z7265 u99 99),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,(R (R Z4750 u63 63) u127 127)⟩,⟨⟨Z784,(R (R (R Z5507 u63 63) u91 91) u127 127),Z784,Z784⟩,⟨Z1788,(R Z6256 u28 28),Z1788,Z1788⟩,⟨(R u121 Z2952 121),(R Z7796 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4921⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5204 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z5662 u63 63) u100 100) u127 127),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6620,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3441⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z5323 u91 91) u117 117),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u57 Z1248 57),Z5772,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2440 107),(R Z6839 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z4246⟩,⟨⟨Z629,(R Z5421 u91 91),Z629,Z629⟩,⟨(R (R Z1605 u91 91) u127 127),Z5984,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2735,(R (R Z7449 u28 28) u80 80),Z2735,Z2735⟩,Z4824⟩,⟨⟨(R Z885 u20 20),(R (R (R Z5531 u63 63) u100 100) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1876,(R (R Z6324 u80 80) u99 99),Z1876,Z1876⟩,(R u126 (R u121 Z2998 121) 126),Z4947⟩⟩,⟨⟨⟨Z265,(R Z5243 u117 117),Z265,Z265⟩,⟨(R u7 Z1137 7),(R (R Z5689 u100 100) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2238 107),(R Z6704 u116 116),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3505⟩,⟨⟨(R u74 Z480 74),(R Z5352 u100 100),(R u74 Z480 74),(R u74 Z480 74)⟩,⟨(R Z1336 u94 94),(R Z5824 u117 117),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u57 Z2518 57),(R Z6866 u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4474 u100 100)⟩,⟨⟨(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142),(R (R Z5452 u91 91) u100 100),(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142)⟩,⟨(R (R Z1658 u80 80) u94 94),Z6048,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2831,(R Z7593 u28 28),Z2831,Z2831⟩,Z4849⟩,⟨⟨Z915,(R (R Z5576 u63 63) u127 127),Z915,Z915⟩,⟨Z1924,Z6404,Z1924,Z1924⟩,Z3120,(R (R Z4978 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4989,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z947 84),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u104 Z1951 104),(R Z6424 u99 99),(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u126 Z3195 126)⟩,⟨⟨Z287,(R Z5253 u100 100),Z287,Z287⟩,⟨(R u7 Z1146 7),(R (R Z5694 u100 100) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2253,(R Z6724 u99 99),Z2253,Z2253⟩,Z3522⟩,⟨⟨(R u74 Z485 74),(R (R Z5359 u100 100) u117 117),(R u74 Z485 74),(R u74 Z485 74)⟩,⟨Z1359,(R Z5832 u117 117),Z1359,Z1359⟩,⟨(R u121 Z2548 121),(R Z6881 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4506 u100 100)⟩,⟨⟨(R u7 Z710 7),(R Z5459 u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1674 1),Z6068,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2872 u117 117) u127 127),Z7639,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R (R Z4858 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z5031,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5607 u63 63) u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1997 7),(R Z6496 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3321⟩,⟨⟨(R u7 Z317 7),Z5285,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1197,(R Z5713 u117 117),Z1197,Z1197⟩,⟨(R u107 Z2275 107),Z6773,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3666⟩,⟨⟨(R Z540 u91 91),Z5380,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1459,(R (R Z5852 u63 63) u127 127),Z1459,Z1459⟩,⟨Z2614,(R Z7208 u99 99),Z2614,Z2614⟩,(R (R Z4706 u63 63) u127 127)⟩,⟨⟨Z770,(R Z5492 u91 91),Z770,Z770⟩,⟨Z1755,(R Z6208 u99 99),Z1755,Z1755⟩,⟨(R Z2926 u116 116),(R (R (R Z7752 u28 28) u99 99) u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩,(R Z4890 u117 117)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R (R Z1073 u69 69) u117 117),(R (R Z5646 u63 63) u127 127),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u104 (R Z2079 u100 100) 104),Z6572,(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,Z3378⟩,⟨⟨(R u7 Z339 7),(R Z5307 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1223,(R (R Z5746 u63 63) u127 127),Z1223,Z1223⟩,⟨(R Z2344 u110 110),Z6807,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3998⟩,⟨⟨Z603,(R (R Z5407 u63 63) u127 127),Z603,Z603⟩,⟨Z1564,(R (R Z5868 u63 63) u127 127),Z1564,Z1564⟩,⟨Z2668,(R Z7292 u116 116),Z2668,Z2668⟩,(R (R Z4783 u63 63) u127 127)⟩,⟨⟨(R u1 Z827 1),Z5515,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1822,Z6280,Z1822,Z1822⟩,⟨(R u121 Z2957 121),(R Z7815 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4931⟩⟩,⟨⟨⟨Z163,(R Z5214 u91 91),Z163,Z163⟩,⟨Z1114,(R (R Z5668 u100 100) u117 117),Z1114,Z1114⟩,⟨(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170),(R Z6640 u99 99),(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170)⟩,Z3470⟩,⟨⟨(R u65 Z427 65),Z5330,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1279 121),(R (R Z5778 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R Z6846 u28 28) u116 116),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,(R Z4313 u91 91)⟩,⟨⟨Z644,(R (R Z5431 u91 91) u100 100),Z644,Z644⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z6002 u99 99),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u126 Z2809 126),(R (R Z7466 u80 80) u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4835⟩,⟨⟨Z897,Z5546,Z897,Z897⟩,⟨Z1894,(R Z6348 u80 80),Z1894,Z1894⟩,(R u121 Z3046 121),(R (R Z4954 u91 91) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4998 u100 100) u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z998 84),(R Z5588 u100 100),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1957,(R Z6444 u116 116),Z1957,Z1957⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩,⟨⟨Z291,(R (R (R Z5257 u63 63) u100 100) u127 127),Z291,Z291⟩,⟨(R u71 Z1161 71),(R (R Z5698 u100 100) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2257,Z6750,Z2257,Z2257⟩,Z3547⟩,⟨⟨(R u74 Z489 74),Z5363,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u84 Z1431 84),(R (R Z5836 u63 63) u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6955,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,(R (R Z4550 u63 63) u127 127)⟩,⟨⟨(R u7 Z719 7),(R Z5465 u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),Z6092,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7652,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4864 u117 117)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z5038 u117 117),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1025,(R Z5613 u117 117),Z1025,Z1025⟩,⟨(R u71 Z2018 71),Z6512,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3325⟩,⟨⟨(R u71 Z322 71),(R (R Z5291 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1206,Z5730,Z1206,Z1206⟩,⟨Z2284,(R (R Z6783 u28 28) u80 80),Z2284,Z2284⟩,Z3754⟩,⟨⟨Z555,(R Z5393 u117 117),Z555,Z555⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R Z5856 u63 63) u127 127),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2626,(R Z7241 u99 99),Z2626,Z2626⟩,Z4735⟩,⟨⟨Z775,(R Z5497 u91 91),Z775,Z775⟩,⟨(R Z1759 u100 100),(R Z6228 u116 116),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u57 Z2945 57),(R Z7765 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4894 u117 117)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z5196 u100 100),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1077,Z5650,Z1077,Z1077⟩,⟨(R u57 Z2089 57),Z6592,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3386⟩,⟨⟨(R u71 Z363 71),(R (R Z5311 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1227 84),(R (R Z5752 u63 63) u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z2427 u43 43) u63 63),Z6818,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z4038⟩,⟨⟨Z615,(R Z5412 u117 117),Z615,Z615⟩,⟨(R Z1579 u63 63),(R (R Z5872 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2674,(R (R Z7381 u99 99) u116 116),Z2674,Z2674⟩,(R (R Z4801 u91 91) u100 100)⟩,⟨⟨(R u65 Z847 65),(R Z5524 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1832,(R Z6296 u80 80),Z1832,Z1832⟩,⟨(R u121 Z2961 121),(R (R Z7830 u99 99) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4935⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R (R Z5221 u63 63) u91 91) u127 127),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1124 u94 94),(R Z5680 u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u74 Z2171 74),(R Z6652 u99 99),(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3488⟩,⟨⟨(R u74 Z469 74),(R (R Z5339 u63 63) u127 127),(R u74 Z469 74),(R u74 Z469 74)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5784 u117 117),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u104 Z2488 104),(R Z6856 u99 99),(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z4369⟩,⟨⟨(R Z650 u69 69),(R (R Z5444 u91 91) u100 100),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1639,Z6016,Z1639,Z1639⟩,⟨(R u126 Z2816 126),Z7518,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4842 u100 100)⟩,⟨⟨(R u84 Z903 84),(R Z5562 u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1899,(R Z6364 u28 28),Z1899,Z1899⟩,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R Z4962 u91 91) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5008 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1004 84),(R Z5595 u100 100),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 Z1966 104),Z6460,(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u126 Z3304 126)⟩,⟨⟨(R Z295 u69 69),(R (R Z5267 u63 63) u127 127),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u71 Z1169 71),(R (R Z5702 u100 100) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2261,Z6755,Z2261,Z2261⟩,Z3610⟩,⟨⟨Z493,(R Z5369 u117 117),Z493,Z493⟩,⟨(R u84 Z1435 84),Z5841,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2596,Z7001,Z2596,Z2596⟩,Z4650⟩,⟨⟨(R u7 Z725 7),(R Z5470 u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1718,(R Z6176 u80 80),Z1718,Z1718⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R Z7732 u116 116),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩,Z4877⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5043 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1046,(R (R Z5631 u63 63) u127 127),Z1046,Z1046⟩,⟨(R u104 Z2059 104),Z6532,(R u104 Z2059 104),(R u104 Z2059 104)⟩,Z3352⟩,⟨⟨(R u71 Z330 71),Z5296,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1212,Z5736,Z1212,Z1212⟩,⟨Z2310,Z6793,Z2310,Z2310⟩,Z3825⟩,⟨⟨(R u74 Z576 74),Z5398,(R u74 Z576 74),(R u74 Z576 74)⟩,⟨(R Z1495 u94 94),Z5860,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2657,(R Z7253 u28 28),Z2657,Z2657⟩,Z4746⟩,⟨⟨Z780,(R (R Z5503 u91 91) u117 117),Z780,Z780⟩,⟨(R Z1764 u100 100),Z6244,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u121 Z2949 121),(R Z7774 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4901⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5201,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5658 u100 100),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2119 121),(R Z6604 u99 99),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3425⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z5317 u91 91),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u57 Z1239 57),Z5769,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2432 107),(R Z6832 u99 99),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z4098⟩,⟨⟨Z623,(R (R Z5417 u63 63) u127 127),Z623,Z623⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5972 u80 80),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2683,(R Z7440 u80 80),Z2683,Z2683⟩,(R Z4811 u91 91)⟩,⟨⟨Z859,(R (R Z5528 u100 100) u117 117),Z859,Z859⟩,⟨Z1871,(R (R Z6312 u28 28) u80 80),Z1871,Z1871⟩,(R u126 (R u121 Z2992 121) 126),Z4942⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5231 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,(R (R (R Z5686 u63 63) u100 100) u127 127),Z1129,Z1129⟩,⟨(R u107 Z2222 107),Z6672,(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3500⟩,⟨⟨(R u74 Z476 74),Z5349,(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R u74 Z1317 74),(R (R Z5788 u63 63) u127 127),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨(R u57 Z2509 57),Z6862,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4462⟩,⟨⟨(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142),(R (R Z5449 u91 91) u100 100),(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142)⟩,⟨(R Z1654 u94 94),Z6036,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2826,(R (R Z7550 u99 99) u116 116),Z2826,Z2826⟩,(R Z4846 u100 100)⟩,⟨⟨Z908,(R (R Z5571 u63 63) u127 127),Z908,Z908⟩,⟨(R (R Z1921 u69 69) u117 117),Z6392,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,Z3116,Z4971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5016,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1013 84),Z5602,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1992 7),Z6480,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3317⟩,⟨⟨(R u7 Z304 7),(R Z5273 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z5706 u63 63) u100 100) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2269 107),(R Z6762 u116 116),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3647⟩,⟨⟨(R Z519 u43 43),Z5376,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u84 Z1440 84),(R Z5847 u117 117),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2610 u116 116),(R Z7178 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z4674⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5487 u63 63) u91 91) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1729,Z6192,Z1729,Z1729⟩,⟨Z2913,(R (R Z7741 u28 28) u99 99),Z2913,Z2913⟩,Z4886⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5048,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1054,(R Z5639 u117 117),Z1054,Z1054⟩,⟨(R u104 Z2072 104),(R Z6556 u28 28),(R u104 Z2072 104),(R u104 Z2072 104)⟩,Z3372⟩,⟨⟨Z334,Z5301,Z334,Z334⟩,⟨(R u84 Z1219 84),Z5741,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6802,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3895⟩,⟨⟨(R u74 Z587 74),(R (R Z5402 u63 63) u127 127),(R u74 Z587 74),(R u74 Z587 74)⟩,⟨Z1499,(R Z5864 u117 117),Z1499,Z1499⟩,⟨(R (R Z2663 u99 99) u116 116),Z7269,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,Z4777⟩,⟨⟨Z811,(R (R (R Z5508 u63 63) u91 91) u127 127),Z811,Z811⟩,⟨(R Z1790 u43 43),Z6260,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u121 Z2953 121),(R Z7799 u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4923⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5206,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1103,(R Z5664 u100 100),Z1103,Z1103⟩,⟨(R u121 Z2126 121),(R Z6624 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3443⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z5324 u91 91),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u57 Z1254 57),(R (R Z5773 u63 63) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2451 u127 127),(R Z6840 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,(R Z4266 u100 100)⟩,⟨⟨Z631,(R Z5423 u91 91),Z631,Z631⟩,⟨Z1606,Z5988,Z1606,Z1606⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z7450 u28 28) u80 80),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,(R (R Z4825 u63 63) u127 127)⟩,⟨⟨(R Z887 u20 20),Z5534,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1879,(R Z6328 u80 80),Z1879,Z1879⟩,Z3018,(R Z4948 u117 117)⟩⟩,⟨⟨⟨Z267,Z5245,Z267,Z267⟩,⟨(R u7 Z1139 7),(R Z5690 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 (R Z2239 u99 99) 107),Z6708,(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,Z3506⟩,⟨⟨(R u74 Z481 74),(R Z5353 u100 100),(R u74 Z481 74),(R u74 Z481 74)⟩,⟨Z1352,(R (R Z5827 u63 63) u127 127),Z1352,Z1352⟩,⟨(R u121 Z2535 121),(R (R Z6867 u99 99) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z4482 u100 100)⟩,⟨⟨(R u74 Z683 74),(R (R (R (R Z5453 u63 63) u91 91) u100 100) u127 127),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1659,Z6052,Z1659,Z1659⟩,⟨Z2848,Z7597,Z2848,Z2848⟩,Z4852⟩,⟨⟨(R Z938 u20 20),(R Z5577 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z6408,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,(R Z3121 u116 116),(R Z4979 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4990 u63 63) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z950 84),Z5584,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u104 Z1953 104),Z6428,(R u104 Z1953 104),(R u104 Z1953 104)⟩,(R u126 Z3197 126)⟩,⟨⟨Z288,(R (R Z5254 u100 100) u117 117),Z288,Z288⟩,⟨(R u7 Z1148 7),(R Z5695 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2254,Z6727,Z2254,Z2254⟩,Z3524⟩,⟨⟨(R u74 Z486 74),(R Z5360 u100 100),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1360,(R Z5833 u117 117),Z1360,Z1360⟩,⟨(R Z2556 u117 117),(R Z6883 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R (R (R Z4510 u63 63) u100 100) u127 127)⟩,⟨⟨(R u7 Z713 7),(R (R Z5460 u91 91) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1692 65),Z6072,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z7643 u28 28),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,Z4861⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5035 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5609,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6500,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,Z3322⟩,⟨⟨(R u71 Z319 71),Z5286,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1198,Z5714,Z1198,Z1198⟩,⟨(R u107 Z2278 107),Z6775,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3668⟩,⟨⟨Z546,(R (R Z5381 u63 63) u127 127),Z546,Z546⟩,⟨Z1461,(R Z5853 u117 117),Z1461,Z1461⟩,⟨Z2619,Z7211,Z2619,Z2619⟩,(R (R Z4707 u63 63) u127 127)⟩,⟨⟨Z771,(R (R (R Z5493 u63 63) u91 91) u127 127),Z771,Z771⟩,⟨Z1756,Z6212,Z1756,Z1756⟩,⟨(R u57 Z2939 57),(R Z7755 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4891⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5054,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5647 u117 117),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z6576 u99 99),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,Z3382⟩,⟨⟨(R u7 Z340 7),(R Z5308 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1224,(R Z5748 u117 117),Z1224,Z1224⟩,⟨(R Z2345 u110 110),Z6810,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z4022⟩,⟨⟨Z605,(R Z5408 u117 117),Z605,Z605⟩,⟨Z1574,(R Z5869 u117 117),Z1574,Z1574⟩,⟨Z2669,(R Z7358 u28 28),Z2669,Z2669⟩,(R Z4787 u100 100)⟩,⟨⟨(R u65 Z840 65),(R Z5517 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1826,Z6284,Z1826,Z1826⟩,⟨(R u121 Z2958 121),(R Z7817 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4932⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5216 u91 91),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1118,(R Z5669 u100 100),Z1118,Z1118⟩,⟨(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170),(R Z6644 u99 99),(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170)⟩,Z3471⟩,⟨⟨(R u65 Z430 65),Z5333,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),(R Z5779 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z6848,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,(R (R Z4322 u91 91) u100 100)⟩,⟨⟨(R Z646 u69 69),(R Z5441 u91 91),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z6004 u99 99),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u126 Z2812 126),(R (R (R Z7472 u80 80) u99 99) u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4836⟩,⟨⟨Z899,(R Z5547 u117 117),Z899,Z899⟩,⟨Z1895,Z6352,Z1895,Z1895⟩,(R u121 (R u107 Z3047 107) 121),(R Z4956 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4999 u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z999 84),(R Z5591 u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1960,Z6448,Z1960,Z1960⟩,(R u126 Z3301 126)⟩,⟨⟨Z292,Z5261,Z292,Z292⟩,⟨(R u71 Z1163 71),(R Z5699 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2258,Z6752,Z2258,Z2258⟩,Z3548⟩,⟨⟨(R u74 Z490 74),Z5366,(R u74 Z490 74),(R u74 Z490 74)⟩,⟨Z1432,(R (R Z5837 u63 63) u127 127),Z1432,Z1432⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6978,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z4566⟩,⟨⟨(R u7 Z720 7),(R Z5466 u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),(R Z6096 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2878,Z7659,Z2878,Z2878⟩,Z4865⟩⟩,⟨⟨⟨Z35,Z5040,Z35,Z35⟩,⟨Z1027,Z5615,Z1027,Z1027⟩,⟨(R u71 Z2019 71),Z6520,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3326⟩,⟨⟨(R u71 Z327 71),Z5292,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1207 u20 20),Z5732,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2287,(R Z6785 u80 80),Z2287,Z2287⟩,Z3756⟩,⟨⟨Z564,Z5395,Z564,Z564⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5857 u117 117),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2631,Z7244,Z2631,Z2631⟩,Z4737⟩,⟨⟨Z776,(R (R (R Z5498 u63 63) u91 91) u127 127),Z776,Z776⟩,⟨(R Z1760 u100 100),Z6232,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u57 Z2946 57),(R (R Z7768 u28 28) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4895⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5197,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1079,(R (R Z5651 u63 63) u127 127),Z1079,Z1079⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6596 u116 116),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3388⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z5312 u63 63) u127 127),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1228,Z5766,Z1228,Z1228⟩,⟨(R u107 Z2428 107),(R Z6822 u99 99),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z4042⟩,⟨⟨Z618,(R Z5413 u117 117),Z618,Z618⟩,⟨Z1581,Z5956,Z1581,Z1581⟩,⟨Z2677,Z7387,Z2677,Z2677⟩,(R Z4803 u91 91)⟩,⟨⟨(R u65 Z849 65),(R Z5525 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1833,(R Z6300 u80 80),Z1833,Z1833⟩,⟨(R u121 Z2962 121),(R (R Z7832 u99 99) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4936 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5222,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1126 u94 94),(R Z5682 u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u74 Z2177 74),Z6660,(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3489⟩,⟨⟨(R u74 Z470 74),(R Z5340 u100 100),(R u74 Z470 74),(R u74 Z470 74)⟩,⟨(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R Z5785 u63 63) u117 117) u127 127),(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u104 Z2497 104),Z6859,(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z4446⟩,⟨⟨(R Z651 u69 69),(R (R Z5446 u91 91) u100 100),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1641,Z6020,Z1641,Z1641⟩,⟨(R u126 Z2818 126),(R Z7527 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4843 u100 100)⟩,⟨⟨(R u84 Z904 84),(R (R Z5565 u63 63) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1902,Z6368,Z1902,Z1902⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z4964 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5010,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1007 84),(R Z5596 u100 100),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1975 u110 110),Z6464,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u126 Z3305 126)⟩,⟨⟨(R Z296 u69 69),Z5270,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u71 Z1171 71),(R (R Z5703 u100 100) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2262,Z6756,Z2262,Z2262⟩,Z3613⟩,⟨⟨Z514,Z5371,Z514,Z514⟩,⟨(R u84 Z1437 84),(R (R Z5842 u63 63) u127 127),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2605,(R Z7014 u116 116),Z2605,Z2605⟩,Z4654⟩,⟨⟨(R u71 Z742 71),(R Z5471 u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1723,Z6180,Z1723,Z1723⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R Z7733 u28 28),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩,(R (R Z4882 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5045,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1049,Z5632,Z1049,Z1049⟩,⟨(R u104 Z2064 104),(R Z6536 u28 28),(R u104 Z2064 104),(R u104 Z2064 104)⟩,Z3353⟩,⟨⟨(R u71 Z331 71),(R (R Z5297 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1213 84),(R (R Z5737 u63 63) u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2313,Z6794,Z2313,Z2313⟩,Z3854⟩,⟨⟨Z580,(R Z5399 u117 117),Z580,Z580⟩,⟨(R Z1496 u94 94),(R (R Z5861 u63 63) u127 127),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2660 u99 99) u116 116),(R (R Z7255 u28 28) u116 116),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,Z4748⟩,⟨⟨Z782,(R (R Z5504 u91 91) u117 117),Z782,Z782⟩,⟨Z1771,Z6248,Z1771,Z1771⟩,⟨(R u121 Z2950 121),(R (R Z7780 u99 99) u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4902 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5202,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5660 u100 100),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6614,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3427⟩,⟨⟨Z387,(R Z5319 u91 91),Z387,Z387⟩,⟨(R u57 Z1242 57),(R Z5770 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2434 107),Z6833,(R u107 Z2434 107),(R u107 Z2434 107)⟩,(R Z4106 u117 117)⟩,⟨⟨Z625,(R Z5418 u91 91),Z625,Z625⟩,⟨(R Z1603 u127 127),Z5976,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2731,(R (R Z7444 u28 28) u80 80),Z2731,Z2731⟩,(R (R (R Z4812 u63 63) u91 91) u127 127)⟩,⟨⟨Z864,(R Z5529 u100 100),Z864,Z864⟩,⟨Z1873,(R Z6316 u80 80),Z1873,Z1873⟩,(R u126 (R u121 Z2996 121) 126),Z4945⟩⟩,⟨⟨⟨Z247,(R (R Z5234 u63 63) u127 127),Z247,Z247⟩,⟨(R u7 Z1132 7),(R Z5687 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 (R Z2236 u99 99) 107),(R Z6696 u116 116),(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,Z3501⟩,⟨⟨(R u74 Z478 74),Z5350,(R u74 Z478 74),(R u74 Z478 74)⟩,⟨(R u74 Z1322 74),(R (R Z5822 u63 63) u127 127),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R u57 Z2512 57),(R Z6863 u99 99),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R (R Z4467 u63 63) u127 127)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z5450 u91 91) u100 100) u117 117),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1655 u80 80) u94 94),Z6040,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2828,(R Z7562 u116 116),Z2828,Z2828⟩,(R Z4847 u100 100)⟩,⟨⟨Z909,(R Z5573 u117 117),Z909,Z909⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6396 u116 116),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R Z3118 u116 116),Z4973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5017 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1017 84),(R Z5604 u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1993 7),Z6484,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3318⟩,⟨⟨(R u7 Z305 7),Z5274,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1177,(R (R (R Z5707 u63 63) u100 100) u127 127),Z1177,Z1177⟩,⟨(R u107 Z2271 107),Z6763,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3649⟩,⟨⟨(R u107 Z523 107),Z5377,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R Z1443 u91 91),(R Z5848 u117 117),(R Z1443 u91 91),(R Z1443 u91 91)⟩,⟨Z2611,Z7184,Z2611,Z2611⟩,Z4686⟩,⟨⟨(R u71 Z749 71),(R Z5488 u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1743,(R Z6196 u28 28),Z1743,Z1743⟩,⟨(R u104 Z2914 104),(R (R Z7746 u28 28) u116 116),(R u104 Z2914 104),(R u104 Z2914 104)⟩,Z4887⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z5050 u63 63) u127 127),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1060,Z5641,Z1060,Z1060⟩,⟨(R u104 Z2076 104),(R Z6560 u28 28),(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z3373⟩,⟨⟨(R u7 Z335 7),(R (R Z5302 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1220 84),(R (R Z5742 u63 63) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2336,(R Z6804 u116 116),Z2336,Z2336⟩,Z3955⟩,⟨⟨(R u74 Z588 74),Z5403,(R u74 Z588 74),(R u74 Z588 74)⟩,⟨Z1553,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1553,Z1553⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z7270 u116 116),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,Z4779⟩,⟨⟨(R u1 Z814 1),(R Z5509 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1791 u43 43),Z6264,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 Z2954 121),(R Z7800 u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4925 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5210 u91 91) u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1105,(R Z5665 u100 100),Z1105,Z1105⟩,⟨(R u121 Z2128 121),Z6628,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3445⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R (R Z5326 u63 63) u91 91) u127 127),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u121 Z1268 121),Z5774,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2454,(R (R Z6841 u28 28) u99 99),Z2454,Z2454⟩,Z4286⟩,⟨⟨Z632,(R Z5426 u91 91),Z632,Z632⟩,⟨Z1614,(R Z5992 u28 28),Z1614,Z1614⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z7451 u28 28) u80 80) u116 116),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,(R Z4826 u100 100)⟩,⟨⟨(R u84 Z891 84),(R Z5538 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1885,(R Z6336 u80 80),Z1885,Z1885⟩,(R u57 Z3020 57),Z4950⟩⟩,⟨⟨⟨Z268,(R (R Z5246 u63 63) u127 127),Z268,Z268⟩,⟨(R u7 Z1141 7),(R Z5691 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 (R Z2240 u99 99) 107),(R Z6712 u116 116),(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,Z3517⟩,⟨⟨(R u74 Z482 74),(R Z5355 u100 100),(R u74 Z482 74),(R u74 Z482 74)⟩,⟨Z1353,(R Z5828 u117 117),Z1353,Z1353⟩,⟨(R u121 Z2541 121),(R Z6868 u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4486 u100 100)⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R Z5454 u91 91),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R u1 Z1663 1),Z6056,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2850 u63 63),(R Z7610 u116 116),(R Z2850 u63 63),(R Z2850 u63 63)⟩,Z4854⟩,⟨⟨(R Z940 u20 20),Z5578,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R Z6412 u28 28),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,(R Z3123 u116 116),Z4983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4994 u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z969 u91 91),(R (R Z5585 u63 63) u127 127),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u104 Z1954 104),Z6436,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u126 Z3200 126)⟩,⟨⟨Z289,(R Z5255 u100 100),Z289,Z289⟩,⟨(R u7 Z1149 7),(R Z5696 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2255,(R Z6729 u116 116),Z2255,Z2255⟩,Z3545⟩,⟨⟨(R u74 Z487 74),(R Z5361 u100 100),(R u74 Z487 74),(R u74 Z487 74)⟩,⟨(R (R Z1363 u28 28) u155 155),(R (R (R Z5834 u63 63) u117 117) u127 127),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2560,Z6913,Z2560,Z2560⟩,Z4514⟩,⟨⟨(R u7 Z714 7),(R Z5462 u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1694 65),(R Z6076 u99 99),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z7648 u28 28),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,Z4862⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5036,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5610,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6504,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,Z3323⟩,⟨⟨(R u71 Z320 71),(R Z5288 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1203 u20 20),Z5715,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2280,(R Z6777 u116 116),Z2280,Z2280⟩,Z3727⟩,⟨⟨Z551,Z5390,Z551,Z551⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5854,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2620,(R Z7231 u99 99),Z2620,Z2620⟩,(R (R (R Z4718 u63 63) u117 117) u127 127)⟩,⟨⟨Z772,(R Z5494 u91 91),Z772,Z772⟩,⟨Z1757,Z6220,Z1757,Z1757⟩,⟨(R u57 Z2940 57),(R (R Z7757 u28 28) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4892⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5056 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z5648 u117 117),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u104 (R Z2082 u100 100) 104),Z6580,(R u104 (R Z2082 u100 100) 104),(R u104 (R Z2082 u100 100) 104)⟩,Z3384⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1225 84),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2346 u110 110),(R Z6811 u99 99),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z4026⟩,⟨⟨Z606,Z5409,Z606,Z606⟩,⟨(R Z1577 u63 63),(R (R (R Z5870 u63 63) u117 117) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2671,(R Z7375 u116 116),Z2671,Z2671⟩,(R Z4795 u117 117)⟩,⟨⟨(R u65 Z843 65),(R (R Z5520 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1827,(R Z6288 u116 116),Z1827,Z1827⟩,⟨(R u121 Z2959 121),(R Z7827 u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4933 u117 117)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z5218 u91 91) u117 117),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1121,(R Z5670 u100 100),Z1121,Z1121⟩,⟨(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170),(R (R Z6646 u99 99) u116 116),(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170)⟩,Z3472⟩,⟨⟨(R u65 Z431 65),Z5334,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1282 u91 91),Z5780,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R Z6849 u99 99),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,(R Z4338 u91 91)⟩,⟨⟨(R Z647 u69 69),(R (R (R Z5442 u63 63) u91 91) u127 127),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6008,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u126 Z2813 126),(R (R Z7488 u80 80) u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z4837 u63 63) u127 127)⟩,⟨⟨(R u84 Z901 84),Z5549,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1897,Z6356,Z1897,Z1897⟩,(R u121 (R u107 Z3058 107) 121),(R Z4960 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5000 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1001 84),(R Z5593 u100 100),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u104 Z1962 104),Z6452,(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u126 Z3302 126)⟩,⟨⟨Z293,(R Z5264 u117 117),Z293,Z293⟩,⟨(R u71 Z1165 71),(R Z5700 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2259,Z6753,Z2259,Z2259⟩,Z3550⟩,⟨⟨(R u74 Z491 74),Z5367,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1433,Z5838,Z1433,Z1433⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6988,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4582⟩,⟨⟨(R u7 Z722 7),(R Z5468 u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1706 u99 99),Z6100,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2885,(R Z7693 u28 28),Z2885,Z2885⟩,Z4866⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5041 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1032,(R (R Z5616 u63 63) u127 127),Z1032,Z1032⟩,⟨(R u71 Z2023 71),Z6524,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3328⟩,⟨⟨(R u71 Z328 71),Z5293,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1208 u20 20),Z5733,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R Z2294 u100 100),(R (R Z6786 u80 80) u99 99),(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3823⟩,⟨⟨(R u74 Z574 74),(R (R Z5396 u63 63) u127 127),(R u74 Z574 74),(R u74 Z574 74)⟩,⟨Z1487,(R Z5858 u117 117),Z1487,Z1487⟩,⟨Z2632,(R Z7248 u28 28),Z2632,Z2632⟩,Z4741⟩,⟨⟨Z777,(R Z5500 u91 91),Z777,Z777⟩,⟨(R Z1761 u100 100),(R Z6236 u80 80),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u57 Z2947 57),(R Z7769 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4898 u117 117)⟩⟩,⟨⟨⟨Z88,Z5198,Z88,Z88⟩,⟨Z1082,(R (R Z5652 u63 63) u127 127),Z1082,Z1082⟩,⟨(R u121 Z2115 121),Z6600,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3390⟩,⟨⟨(R u71 Z366 71),(R (R Z5315 u91 91) u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1232,(R (R Z5767 u63 63) u127 127),Z1232,Z1232⟩,⟨Z2429,Z6825,Z2429,Z2429⟩,Z4069⟩,⟨⟨Z620,(R (R (R Z5414 u63 63) u117 117) u127 127),Z620,Z620⟩,⟨Z1582,Z5964,Z1582,Z1582⟩,⟨Z2678,(R Z7407 u80 80),Z2678,Z2678⟩,(R Z4806 u91 91)⟩,⟨⟨(R u65 Z854 65),(R Z5526 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1834,(R Z6304 u80 80),Z1834,Z1834⟩,⟨(R u121 Z2963 121),(R Z7849 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4940 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5223 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1127 u94 94),(R Z5684 u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2183 u110 110),Z6664,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3491⟩,⟨⟨(R u74 Z472 74),Z5341,(R u74 Z472 74),(R u74 Z472 74)⟩,⟨(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z5786,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154)⟩,⟨(R (R Z2503 u80 80) u110 110),Z6860,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,Z4450⟩,⟨⟨Z652,(R (R Z5447 u91 91) u100 100),Z652,Z652⟩,⟨Z1650,(R Z6024 u116 116),Z1650,Z1650⟩,⟨(R Z2821 u117 117),Z7531,(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R Z4844 u100 100)⟩,⟨⟨(R u84 Z905 84),Z5566,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1919 u69 69),(R Z6376 u99 99),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R Z4965 u63 63) u91 91) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5011 u63 63) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1008 84),(R (R (R Z5597 u63 63) u100 100) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1977,(R Z6468 u99 99),Z1977,Z1977⟩,(R u126 Z3306 126)⟩,⟨⟨(R Z298 u69 69),Z5271,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u71 Z1172 71),(R (R (R (R Z5704 u63 63) u100 100) u117 117) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2264 u43 43),Z6758,(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3642⟩,⟨⟨(R Z515 u43 43),(R (R Z5372 u63 63) u127 127),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u84 Z1438 84),(R Z5843 u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2607 u116 116),(R (R Z7020 u99 99) u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,(R Z4658 u117 117)⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5472 u63 63) u91 91) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1724,Z6184,Z1724,Z1724⟩,⟨(R u104 Z2907 104),(R Z7737 u28 28),(R u104 Z2907 104),(R u104 Z2907 104)⟩,Z4883⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5046 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1050,Z5636,Z1050,Z1050⟩,⟨(R u104 Z2070 104),(R (R Z6544 u28 28) u99 99),(R u104 Z2070 104),(R u104 Z2070 104)⟩,Z3355⟩,⟨⟨(R u71 Z332 71),Z5298,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1215 84),Z5738,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6799 u99 99),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3866⟩,⟨⟨Z581,Z5400,Z581,Z581⟩,⟨(R Z1497 u94 94),(R (R Z5862 u63 63) u127 127),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2661 u116 116),Z7261,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4749⟩,⟨⟨Z783,(R (R (R (R Z5505 u63 63) u91 91) u117 117) u127 127),Z783,Z783⟩,⟨(R Z1787 u43 43),Z6252,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 Z2951 121),(R Z7792 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4903 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5203,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5661 u100 100),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6616,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3428⟩,⟨⟨(R u1 Z398 1),(R Z5322 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1245 57),Z5771,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u107 Z2438 107),Z6835,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z4114⟩,⟨⟨Z628,(R (R Z5419 u91 91) u100 100),Z628,Z628⟩,⟨(R (R Z1604 u91 91) u127 127),Z5980,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2732,(R (R Z7445 u28 28) u80 80),Z2732,Z2732⟩,(R Z4814 u100 100)⟩,⟨⟨Z882,(R Z5530 u100 100),Z882,Z882⟩,⟨Z1874,(R Z6320 u80 80),Z1874,Z1874⟩,(R u126 (R u121 Z2997 121) 126),Z4946⟩⟩,⟨⟨⟨Z259,Z5241,Z259,Z259⟩,⟨(R u7 Z1135 7),(R Z5688 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 (R Z2237 u99 99) 107),Z6700,(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,Z3503⟩,⟨⟨(R u74 Z479 74),(R (R Z5351 u63 63) u127 127),(R u74 Z479 74),(R u74 Z479 74)⟩,⟨(R u74 Z1328 74),Z5823,(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨(R u57 Z2515 57),(R Z6865 u99 99),(R u57 Z2515 57),(R u57 Z2515 57)⟩,(R Z4470 u100 100)⟩,⟨⟨(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142),(R (R Z5451 u91 91) u100 100),(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142)⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z6044 u80 80),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2829,(R Z7566 u116 116),Z2829,Z2829⟩,(R (R (R Z4848 u63 63) u100 100) u127 127)⟩,⟨⟨Z910,Z5575,Z910,Z910⟩,⟨(R (R Z1923 u69 69) u117 117),Z6400,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,(R Z3119 u116 116),(R Z4975 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5018,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5605,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u7 Z1995 7),(R Z6488 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3319⟩,⟨⟨(R u7 Z314 7),Z5275,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1182,Z5711,Z1182,Z1182⟩,⟨(R u107 Z2272 107),Z6768,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3651⟩,⟨⟨(R u107 Z526 107),(R Z5378 u117 117),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1447,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1447,Z1447⟩,⟨(R Z2612 u116 116),(R Z7186 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,(R (R Z4690 u63 63) u127 127)⟩,⟨⟨(R u71 Z751 71),(R Z5489 u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1744,Z6200,Z1744,Z1744⟩,⟨(R u104 Z2920 104),(R (R Z7750 u28 28) u99 99),(R u104 Z2920 104),(R u104 Z2920 104)⟩,(R (R Z4888 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5051 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1070 u69 69),(R (R Z5642 u63 63) u127 127),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u104 (R Z2077 u100 100) 104),(R (R Z6564 u28 28) u116 116),(R u104 (R Z2077 u100 100) 104),(R u104 (R Z2077 u100 100) 104)⟩,Z3375⟩,⟨⟨(R u7 Z336 7),Z5304,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1221 84),(R Z5743 u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2339,Z6805,Z2339,Z2339⟩,Z3967⟩,⟨⟨(R Z597 u80 80),(R Z5404 u117 117),(R Z597 u80 80),(R Z597 u80 80)⟩,⟨Z1554,Z5866,Z1554,Z1554⟩,⟨(R Z2665 u99 99),(R Z7275 u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩,(R Z4780 u117 117)⟩,⟨⟨(R u1 Z817 1),Z5510,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1820,(R Z6268 u99 99),Z1820,Z1820⟩,⟨(R u121 Z2955 121),(R (R Z7801 u99 99) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4926⟩⟩,⟨⟨⟨Z141,(R Z5211 u91 91),Z141,Z141⟩,⟨Z1108,(R Z5666 u100 100),Z1108,Z1108⟩,⟨Z2136,(R Z6632 u99 99),Z2136,Z2136⟩,Z3446⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z5327,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u121 Z1270 121),(R Z5775 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2461,(R Z6844 u28 28),Z2461,Z2461⟩,Z4306⟩,⟨⟨Z635,(R (R Z5427 u91 91) u117 117),Z635,Z635⟩,⟨(R (R (R Z1627 u28 28) u30 30) u160 160),Z5996,(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z1627 u28 28) u30 30) u160 160)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R Z7461 u80 80) u99 99),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,Z4832⟩,⟨⟨(R u84 Z892 84),(R (R Z5541 u63 63) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1888,(R Z6340 u80 80),Z1888,Z1888⟩,(R u57 Z3022 57),(R (R Z4951 u63 63) u127 127)⟩⟩,⟨⟨⟨Z269,(R Z5248 u100 100),Z269,Z269⟩,⟨(R u7 Z1143 7),(R (R (R Z5692 u63 63) u100 100) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 (R Z2241 u99 99) 107),(R Z6716 u80 80),(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,Z3519⟩,⟨⟨(R u74 Z483 74),(R Z5356 u100 100),(R u74 Z483 74),(R u74 Z483 74)⟩,⟨Z1355,Z5829,Z1355,Z1355⟩,⟨(R u121 Z2542 121),Z6870,(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4490 u100 100)⟩,⟨⟨Z705,(R Z5457 u91 91),Z705,Z705⟩,⟨(R u1 Z1666 1),Z6060,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2857,(R Z7628 u116 116),Z2857,Z2857⟩,(R Z4855 u117 117)⟩,⟨⟨(R Z941 u20 20),(R (R Z5580 u63 63) u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6416,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u126 (R u121 Z3156 121) 126),Z4985⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30440 ok30440)
