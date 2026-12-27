import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s31373 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008900883859898412) (lf 57349) (lf 57349)) (node (lf 90068884532267570048622602) (lf 1144024264971190330) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449731147) (lf 1103492970520854566) (lf 7449731147) (lf 7449731147)) (node (lf 8523817079) (lf 738672805482364950) (lf 8523817079) (lf 8523817079))) (node (node (lf 221195) (lf 1117002667811340360) (lf 221195) (lf 221195)) (node (lf 34638307680279) (lf 9371864833728054919240) (lf 34638307680279) (lf 34638307680279)) (node (lf 6510288921) (lf 134703462678598) (lf 6510288921) (lf 6510288921)) (node (lf 17249067201) (lf 891813892295540772) (lf 17249067201) (lf 17249067201))) (node (node (lf 7748434236364146507923) (lf 8265060162915189489688) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1144019871287591070) (lf 9150621013826612281444) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 17248821471) (lf 855785093397463048) (lf 17248821471) (lf 17248821471)) (node (lf 3391797) (lf 909831590682116158) (lf 3391797) (lf 3391797))) (node (node (lf 15101075615) (lf 900819985864540214) (lf 15101075615) (lf 15101075615)) (node (lf 48933166948361) (lf 138001461182526) (lf 48933166948361) (lf 48933166948361)) (node (lf 109412288176133265261412394) (lf 747682210471264282) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3514795))) (node (node (node (lf 1204359) (lf 100064618692662) (lf 1204359) (lf 1204359)) (node (lf 11068532857727317475340) (lf 1117015860944044090) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 53331750395977) (lf 134701583630378) (lf 53331750395977) (lf 53331750395977)) (node (lf 206716307161176) (lf 909809594007109654) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 918828891648401546) (lf 1117012563415990362) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 105015642841239) (lf 9150620998433449492552) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245066955) (lf 1130534363252768862) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211529) (lf 999889283538681892) (lf 3211529) (lf 3211529))) (node (node (lf 1253401) (lf 9371981900930087698456) (lf 1253401) (lf 1253401)) (node (lf 5570617411) (lf 1103472077786349576) (lf 5570617411) (lf 5570617411)) (node (lf 1603340847750594628) (lf 936823495189987336) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3244351) (lf 7674737351848366751806) (lf 3244351) (lf 3244351))) (node (node (lf 11208532131) (lf 7527172402059630149686) (lf 11208532131) (lf 11208532131)) (node (lf 58829979639883) (lf 138001058545686) (lf 58829979639883) (lf 58829979639883)) (node (lf 1957999) (lf 765703206050545702) (lf 1957999) (lf 1957999)) (lf 3539307))) (node (node (node (lf 4630814725) (lf 125351036928011) (lf 4630814725) (lf 4630814725)) (node (lf 7449485359) (lf 900825485704495168) (lf 7449485359) (lf 7449485359)) (node (lf 15101206729) (lf 16845045808) (lf 15101206729) (lf 15101206729)) (node (lf 2105595) (lf 7674611231267590848538) (lf 2105595) (lf 2105595))) (node (node (lf 1433735) (lf 1117019160485757030) (lf 1433735) (lf 1433735)) (node (lf 136351858475160) (lf 9371972922318135263308) (lf 136351858475160) (lf 136351858475160)) (node (lf 69825364451359) (lf 999880490264281096) (lf 69825364451359) (lf 69825364451359)) (node (lf 3227927) (lf 7453340380972290916390) (lf 3227927) (lf 3227927))) (node (node (lf 3959676955) (lf 1144008871808286764) (lf 3959676955) (lf 3959676955)) (node (lf 97926681079912863791333380) (lf 1130514566271811592) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504007367) (lf 81373256417292) (lf 15504007367) (lf 15504007367)) (node (lf 3162443) (lf 1071978764487606360) (lf 3162443) (lf 3162443))) (node (node (lf 125905692565667) (lf 981884781439172662) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388921869) (lf 1130525562596212762) (lf 44535388921869) (lf 44535388921869)) (node (lf 2105553) (lf 107762072191024) (lf 2105553) (lf 2105553)) (lf 3506553))) (node (node (node (lf 1122439) (lf 1008911876090232843) (lf 1122439) (lf 1122439)) (node (lf 4362477613) (lf 1008911876761583680) (lf 4362477613) (lf 4362477613)) (node (lf 22817734724) (lf 134702925807678) (lf 22817734724) (lf 22817734724)) (node (lf 69826975227967) (lf 7305658340891777351716) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1187977) (lf 864774695634288664) (lf 1187977) (lf 1187977)) (node (lf 69823350956079) (lf 1035947768177016922) (lf 69823350956079) (lf 69823350956079)) (node (lf 140202699612367) (lf 828753600028393480) (lf 140202699612367) (lf 140202699612367)) (node (lf 3522845) (lf 101166478983210) (lf 3522845) (lf 3522845))) (node (node (lf 6375596059) (lf 8486484153190006341676) (lf 6375596059) (lf 6375596059)) (node (lf 12027736546106338197510) (lf 1130514566540247052) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1892553) (lf 76971719917580) (lf 1892553) (lf 1892553)) (lf 3178841)) (node (node (lf 819750800901554310) (lf 900825483422728250) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912724033677) (lf 1103496268921569316) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007251) (lf 909834886801080388) (lf 2007251) (lf 2007251)) (lf 3539327)))) (node (node (node (node (lf 155659) (lf 1116987274916986924) (lf 155659) (lf 155659)) (node (lf 94569476931722) (lf 112157300195386) (lf 94569476931722) (lf 94569476931722)) (node (lf 14027448523) (lf 134701315194918) (lf 14027448523) (lf 14027448523)) (node (lf 8523800631) (lf 828753600967917590) (lf 8523800631) (lf 8523800631))) (node (node (lf 1269899) (lf 1026932874555457612) (lf 1269899) (lf 1269899)) (node (lf 11437512784544503578646) (lf 981894677043822664) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769417) (lf 1130517869235929162) (lf 66526963769417) (lf 66526963769417)) (node (lf 2105569) (lf 999900283352629284) (lf 2105569) (lf 2105569))) (node (node (lf 83572884127876) (lf 9150503878454858579992) (lf 83572884127876) (lf 83572884127876)) (node (lf 175926223028272) (lf 9372063007504822370404) (lf 175926223028272) (lf 175926223028272)) (node (lf 6913040483) (lf 936849886690279432) (lf 6913040483) (lf 6913040483)) (node (lf 3522869) (lf 936856486981271620) (lf 3522869) (lf 3522869))) (node (node (lf 15101075601) (lf 1026920777309962294) (lf 15101075601) (lf 15101075601)) (node (lf 110514274869385) (lf 138002266488906) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315742821) (lf 84672328171546) (lf 7315742821) (lf 7315742821)) (lf 3457381))) (node (node (node (lf 1335435) (lf 1144014370239397942) (lf 1335435) (lf 1335435)) (node (lf 103915460010125) (lf 1144039658134208570) (lf 103915460010125) (lf 103915460010125)) (node (lf 12396644407632502292496) (lf 16443179056) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16712130745) (lf 6272631660065350516762) (lf 16712130745) (lf 16712130745))) (node (node (lf 647179) (lf 1026943869403299936) (lf 647179) (lf 647179)) (node (lf 9076653869361651925158) (lf 9372062992111659581512) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029609626) (lf 693635715602530312) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178765) (lf 101166210220070) (lf 3178765) (lf 3178765))) (node (node (lf 153937533673480) (lf 7379517379178834346028) (lf 153937533673480) (lf 153937533673480)) (node (lf 15235326147) (lf 1130496974085505032) (lf 15235326147) (lf 15235326147)) (node (lf 1603340847750348836) (lf 675621317361451020) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3375425) (lf 999903577189843006) (lf 3375425) (lf 3375425))) (node (node (lf 11476983971) (lf 8486403093894271664182) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385855918090) (lf 134700241453078) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13503516619794991923246) (lf 882796796362391590) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3309935))) (node (node (node (lf 13221568645) (lf 126453166161978) (lf 13221568645) (lf 13221568645)) (node (lf 4228243495) (lf 8412634137495366893632) (lf 4228243495) (lf 4228243495)) (node (lf 8265082710607389065360) (lf 134703329247300) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2105589) (lf 855785094605422618) (lf 2105589) (lf 2105589))) (node (node (lf 1695919) (lf 139646433312779) (lf 1695919) (lf 1695919)) (node (lf 34638576050203) (lf 1117004865827848268) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913288357932668928030) (lf 675614716802023432) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3408153) (lf 882796792335859750) (lf 3408153) (lf 3408153))) (node (node (lf 85232590957989897410068490) (lf 8265042159511796252716) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 112713432342661) (lf 1130525561388253192) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040911015) (lf 6272586616372495335436) (lf 16040911015) (lf 16040911015)) (lf 3457357)) (node (node (lf 1026915284114751620) (lf 8486511180285328752694) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388872717) (lf 1103475378200330276) (lf 44535388872717) (lf 44535388872717)) (node (lf 974931) (lf 9932832816) (lf 974931) (lf 974931)) (lf 3375485))) (node (node (node (lf 1122313) (lf 1035933476740448320) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 1026926275271098432) (lf 1466419) (lf 1466419)) (node (lf 16577716423) (lf 1103490773510832196) (lf 16577716423) (lf 16577716423)) (node (lf 14093884496544902529086) (lf 7010528450110397169700) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1812127763) (lf 1035911484024504344) (lf 1812127763) (lf 1812127763)) (node (lf 96114251527134608856825886) (lf 1144034160576118874) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 9371954918371161129118) (lf 7453232278088559411208) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3326247) (lf 999892582073565226) (lf 3326247) (lf 3326247))) (node (node (lf 1302683) (lf 9150593961442522431532) (lf 1302683) (lf 1302683)) (node (lf 15503777987) (lf 1130534357749841932) (lf 15503777987) (lf 15503777987)) (node (lf 16711983305) (lf 101164465717260) (lf 16711983305) (lf 16711983305)) (lf 3391835)) (node (node (lf 8486322024707295297670) (lf 1026926274868150330) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8117504253868195217548) (lf 1130534359360454692) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023635) (lf 108861583982662) (lf 2023635) (lf 2023635)) (lf 83572212318232)))) (node (node (node (node (lf 548883) (lf 100064886734902) (lf 548883) (lf 548883)) (node (lf 26941055131661) (lf 1026940568519524410) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893198023) (lf 138000118186026) (lf 13893198023) (lf 13893198023)) (node (lf 16712130743) (lf 909809593067372566) (lf 16712130743) (lf 16712130743))) (node (node (lf 3020005381) (lf 1117004867103031372) (lf 3020005381) (lf 3020005381)) (node (lf 101717107957911) (lf 8486511190180933402696) (lf 101717107957911) (lf 101717107957911)) (node (lf 1794139) (lf 1130534361910591562) (lf 1794139) (lf 1794139)) (node (lf 3252619) (lf 882795692824231972) (lf 3252619) (lf 3252619))) (node (node (lf 84022336846697872777953286) (lf 9371927857734559154200) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953575609) (lf 1144050653250650218) (lf 12953575609) (lf 12953575609)) (node (lf 15504023779) (lf 855758701897170952) (lf 15504023779) (lf 15504023779)) (node (lf 3522871) (lf 936859785516154954) (lf 3522871) (lf 3522871))) (node (node (lf 123158188507280) (lf 1144014369366425654) (lf 123158188507280) (lf 123158188507280)) (node (lf 14027399365) (lf 138004682408046) (lf 14027399365) (lf 14027399365)) (node (lf 7315693613) (lf 101166076821540) (lf 7315693613) (lf 7315693613)) (lf 3408231))) (node (node (node (lf 1597603) (lf 109955995090951) (lf 1597603) (lf 1597603)) (node (lf 1062944631225090188) (lf 136347495776314) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123709085573321) (lf 134703328297008) (lf 123709085573321) (lf 123709085573321)) (node (lf 1040507) (lf 6272640667264605274138) (lf 1040507) (lf 1040507))) (node (node (lf 1187975) (lf 1117015861950873696) (lf 1187975) (lf 1187975)) (node (lf 9076653868811560468630) (lf 9150566957436944203852) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853197) (lf 81372987654152) (lf 14832853197) (lf 14832853197)) (node (lf 3162383) (lf 855785095410728998) (lf 3162383) (lf 3162383))) (node (node (lf 10268893321) (lf 819749697295401004) (lf 10268893321) (lf 10268893321)) (node (lf 14161633475) (lf 138001058430984) (lf 14161633475) (lf 14161633475)) (node (lf 15369543845) (lf 765693309909024780) (lf 15369543845) (lf 15369543845)) (node (lf 3522881) (lf 8191291225207982391364) (lf 3522881) (lf 3522881))) (node (node (lf 15235113123) (lf 8043699250522946633782) (lf 15235113123) (lf 15235113123)) (node (lf 120410282221763) (lf 1130493676758532122) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040911023) (lf 91269397938214) (lf 16040911023) (lf 16040911023)) (lf 3391859))) (node (node (node (lf 11074183301) (lf 136347495383051) (lf 11074183301) (lf 11074183301)) (node (lf 12819226795) (lf 8265123235300205346880) (lf 12819226795) (lf 12819226795)) (node (lf 1728707) (lf 134704134553680) (lf 1728707) (lf 1728707)) (node (lf 2007277) (lf 101165405241370) (lf 2007277) (lf 2007277))) (node (node (lf 3288473613) (lf 774702702684110872) (lf 3288473613) (lf 3288473613)) (node (lf 11585104751532957843482) (lf 8486511200076538052698) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101321423) (lf 693629115311538184) (lf 15101321423) (lf 15101321423)) (node (lf 3244315) (lf 909818390100131878) (lf 3244315) (lf 3244315))) (node (node (lf 981871590588432522) (lf 9371846803936382615596) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 8412634141899923931268) (lf 1130485979237498892) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 127008828350631) (lf 828752500785184780) (lf 127008828350631) (lf 127008828350631)) (lf 3244369)) (node (node (lf 3691307043) (lf 1026920777712959542) (lf 3691307043) (lf 3691307043)) (node (lf 12249124496039062568972) (lf 134702523777060) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1007667) (lf 111063023648842) (lf 1007667) (lf 1007667)) (lf 3473789))) (node (node (node (lf 110511187370117) (lf 1144019867797536832) (lf 110511187370117) (lf 110511187370117)) (node (lf 12282388643) (lf 1116998268758081600) (lf 12282388643) (lf 12282388643)) (node (lf 135254830104774) (lf 134703328460868) (lf 135254830104774) (lf 135254830104774)) (node (lf 140203773386943) (lf 101166076002340) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10403094675) (lf 8412580072309605793816) (lf 10403094675) (lf 10403094675)) (node (lf 140200686117047) (lf 9150612004428334268512) (lf 140200686117047) (lf 140200686117047)) (node (lf 193520556818520) (lf 828755799051681800) (lf 193520556818520) (lf 193520556818520)) (node (lf 3244331) (lf 909831583300042800) (lf 3244331) (lf 3244331))) (node (node (lf 10671579287) (lf 9150611975841031946284) (lf 10671579287) (lf 10671579287)) (node (lf 44535120453701) (lf 134701315686438) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030211084331) (lf 738672812193251350) (lf 61030211084331) (lf 61030211084331)) (lf 3244383)) (node (node (lf 3288637449) (lf 1144019866924613690) (lf 3288637449) (lf 3288637449)) (node (lf 8707854109071898083468) (lf 134702523793446) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056371) (lf 122055723565144) (lf 2056371) (lf 2056371)) (lf 1035911486239457304)))) (node (node (node (node (lf 1138821) (lf 981884783653765174) (lf 1138821) (lf 1138821)) (node (lf 59926672416805) (lf 1144034160575987770) (lf 59926672416805) (lf 59926672416805)) (node (lf 16040714439) (lf 1130512369530224682) (lf 16040714439) (lf 16040714439)) (node (lf 2023655) (lf 7453340372176197894166) (lf 2023655) (lf 2023655))) (node (node (lf 112711552835717) (lf 1035947770123173978) (lf 112711552835717) (lf 112711552835717)) (node (lf 101717107859607) (lf 8486529204579442917448) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765696389844703002698) (lf 1130534362313244752) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3514795) (lf 909817290588504100) (lf 3514795) (lf 3514795))) (node (node (lf 12282175639) (lf 1026904285038542872) (lf 12282175639) (lf 12282175639)) (node (lf 1597507) (lf 137998642511880) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 8191237149027105013768) (lf 15504007331) (lf 15504007331)) (node (lf 3473723) (lf 130854232637528) (lf 3473723) (lf 3473723))) (node (node (lf 2885984291) (lf 8412580088802280210486) (lf 2885984291) (lf 2885984291)) (node (lf 936859236700815496) (lf 1130496975025029142) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1941677) (lf 909817294615035940) (lf 1941677) (lf 1941677)) (lf 3359083))) (node (node (node (lf 2483101701) (lf 119852807700491) (lf 2483101701) (lf 2483101701)) (node (lf 1433647) (lf 8043681241621995257920) (lf 1433647) (lf 1433647)) (node (lf 14027432137) (lf 138002265882672) (lf 14027432137) (lf 14027432137)) (node (lf 2089211) (lf 828755800259641370) (lf 2089211) (lf 2089211))) (node (node (lf 1302667) (lf 125353654567012) (lf 1302667) (lf 1302667)) (node (lf 136902151184537) (lf 9371954907919625748556) (lf 136902151184537) (lf 136902151184537)) (node (lf 53332690034767) (lf 891794099207192584) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293455) (lf 936849888703545382) (lf 3293455) (lf 3293455))) (node (node (lf 12416393365) (lf 981879282807029804) (lf 12416393365) (lf 12416393365)) (node (lf 5167980613) (lf 1130511267736879112) (lf 5167980613) (lf 5167980613)) (node (lf 13208400242012121219142) (lf 882786900220870668) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3211591) (lf 936857580050448454) (lf 3211591) (lf 3211591))) (node (node (lf 6778363941) (lf 9371864823832450269238) (lf 6778363941) (lf 6778363941)) (node (lf 981896882577490058) (lf 137999044444186) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 140203773452463) (lf 101166479474730) (lf 140203773452463) (lf 140203773452463)) (lf 3408249))) (node (node (node (lf 73735) (lf 139646432919563) (lf 73735) (lf 73735)) (node (lf 16040583343) (lf 9150566950839874437184) (lf 16040583343) (lf 16040583343)) (node (lf 186922882973764) (lf 138004682702958) (lf 186922882973764) (lf 186922882973764)) (node (lf 1941693) (lf 6272640672762163413028) (lf 1941693) (lf 1941693))) (node (node (lf 5436219409) (lf 774702705905336344) (lf 5436219409) (lf 5436219409)) (node (lf 1564735) (lf 8486529214475047567450) (lf 1564735) (lf 1564735)) (node (lf 140202833862815) (lf 7453223270889304653832) (lf 140202833862815) (lf 140202833862815)) (node (lf 3391773) (lf 101166478655530) (lf 3391773) (lf 3391773))) (node (node (lf 2326540) (lf 918828889097732140) (lf 2326540) (lf 2326540)) (node (lf 1630279) (lf 137998104920076) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 7453232280287582666764) (lf 1892581) (lf 1892581)) (lf 3424597)) (node (node (lf 100617059360931) (lf 9371981917422762115126) (lf 100617059360931) (lf 100617059360931)) (node (lf 130305886871749) (lf 1103489671851704356) (lf 130305886871749) (lf 130305886871749)) (node (lf 13651140118577370775602) (lf 909831588266197054) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 3383707))) (node (node (node (lf 900803497552822404) (lf 1008916276754251848) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 2523186) (lf 8412634141893413404744) (lf 2523186) (lf 2523186)) (node (lf 135254830006422) (lf 1130534361507938372) (lf 135254830006422) (lf 135254830006422)) (node (lf 9445881521099197104318) (lf 936838887815643172) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 12013723795) (lf 8265042148516679974936) (lf 12013723795) (lf 12013723795)) (node (lf 140200551833759) (lf 9371981940512506298464) (lf 140200551833759) (lf 140200551833759)) (node (lf 123710025212113) (lf 891787497708060680) (lf 123710025212113) (lf 123710025212113)) (node (lf 3457325) (lf 111056580591664) (lf 3457325) (lf 3457325))) (node (node (lf 14966579351) (lf 1116987273641803820) (lf 14966579351) (lf 14966579351)) (node (lf 44535120453641) (lf 16845537328) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030076604459) (lf 101165137297430) (lf 61030076604459) (lf 61030076604459)) (lf 3375457)) (node (node (lf 1400875) (lf 1026930672914726970) (lf 1400875) (lf 1400875)) (node (lf 6376005711) (lf 1130507971215212582) (lf 6376005711) (lf 6376005711)) (node (lf 9224480056518695862450) (lf 7010456384819777716246) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 94561892663303))))) (node (node (node (node (node (lf 90117) (lf 1026915282100977708) (lf 90117) (lf 90117)) (node (lf 90068884532267569981440010) (lf 981896874993221690) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989319) (lf 1130514568285077542) (lf 6375989319) (lf 6375989319)) (node (lf 8121147495) (lf 828752501456273430) (lf 8121147495) (lf 8121147495))) (node (node (lf 352267) (lf 1117002668079775816) (lf 352267) (lf 352267)) (node (lf 34638307581975) (lf 8265123239698251857992) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120901705) (lf 1103503967784779846) (lf 8120901705) (lf 8120901705)) (node (lf 2105593) (lf 909828290805055524) (lf 2105593) (lf 2105593))) (node (node (lf 83572884127876) (lf 8412634115505134338072) (lf 83572884127876) (lf 83572884127876)) (node (lf 9371810785588483047582) (lf 9371981942711529554020) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101305041) (lf 882806691161735176) (lf 15101305041) (lf 15101305041)) (node (lf 3424565) (lf 104465953390654) (lf 3424565) (lf 3424565))) (node (node (lf 12953264273) (lf 918834384642457654) (lf 12953264273) (lf 12953264273)) (node (lf 48933703852041) (lf 134703328952388) (lf 48933703852041) (lf 48933703852041)) (node (lf 109412288167125515646877738) (lf 84672327843866) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3375461))) (node (node (node (lf 1335431) (lf 100064887128118) (lf 1335431) (lf 1335431)) (node (lf 11068532859376786243596) (lf 1144037459110920250) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 53331750363153) (lf 138000118513706) (lf 53331750363153) (lf 53331750363153)) (node (lf 25233924214) (lf 936831191771381782) (lf 25233924214) (lf 25233924214))) (node (node (lf 139275) (lf 1117012563684425818) (lf 139275) (lf 139275)) (node (lf 100617327796375) (lf 9371981927318366765128) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245001371) (lf 666609719791681544) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227913) (lf 1071946878650351652) (lf 3227913) (lf 3227913))) (node (node (lf 48929945346057) (lf 1116976278525526040) (lf 48929945346057) (lf 48929945346057)) (node (lf 13356277955) (lf 1130493675550572552) (lf 13356277955) (lf 13356277955)) (node (lf 1603340847750594596) (lf 8191291192222633558024) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3277119) (lf 891817185730150462) (lf 3277119) (lf 3277119))) (node (node (lf 11476967587) (lf 8043681236124437119030) (lf 11476967587) (lf 11476967587)) (node (lf 58829979607107) (lf 1130507970141470742) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826438324327) (lf 91269397610534) (lf 69826438324327) (lf 69826438324327)) (lf 3162479))) (node (node (node (lf 9463472261) (lf 125353654517818) (lf 9463472261) (lf 9463472261)) (node (lf 3154468903) (lf 9150485886046581620800) (lf 3154468903) (lf 3154468903)) (node (lf 123709085524113) (lf 138003608223792) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056429) (lf 8191120065332397817882) (lf 2056429) (lf 2056429))) (node (node (lf 1695879) (lf 1117019160754192486) (lf 1695879) (lf 1695879)) (node (lf 1116998273120780440) (lf 1035940071595622476) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 12913153249393756454942) (lf 1071938084302340104) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3277079) (lf 855775194571587622) (lf 3277079) (lf 3277079))) (node (node (lf 6107160603) (lf 8043645201829859950636) (lf 6107160603) (lf 6107160603)) (node (lf 112713432342723) (lf 1103496267042521096) (lf 112713432342723) (lf 112713432342723)) (node (lf 15504007335) (lf 999880490532716556) (lf 15504007335) (lf 15504007335)) (lf 3195211)) (node (node (lf 125905692565637) (lf 9150566945342316298294) (lf 125905692565637) (lf 125905692565637)) (node (lf 59928551710789) (lf 1130534358689366042) (lf 59928551710789) (lf 59928551710789)) (node (lf 140753462198480) (lf 108861583835184) (lf 140753462198480) (lf 140753462198480)) (lf 3539321))) (node (node (node (lf 1237127) (lf 1026926277217255488) (lf 1237127) (lf 1237127)) (node (lf 3288702993) (lf 9150593972437638709312) (lf 3288702993) (lf 3288702993)) (node (lf 14967005383) (lf 138001460691006) (lf 14967005383) (lf 14967005383)) (node (lf 69826975096895) (lf 7453232293481722200100) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 14026940553) (lf 900803493190123544) (lf 14026940553) (lf 14026940553)) (node (lf 69823350956063) (lf 9150621008329054142554) (lf 69823350956063) (lf 69823350956063)) (node (lf 140202699612319) (lf 7010510420318724866056) (lf 140202699612319) (lf 140202699612319)) (node (lf 3227943) (lf 7453340383171314171946) (lf 3227943) (lf 3227943))) (node (node (lf 4228112407) (lf 9150566939844758159404) (lf 4228112407) (lf 4228112407)) (node (lf 13490512067) (lf 1130517865075179532) (lf 13490512067) (lf 13490512067)) (node (lf 16711999689) (lf 882806691430170636) (lf 16711999689) (lf 16711999689)) (lf 3277145)) (node (node (lf 1035923583015338118) (lf 918839882200645690) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121510062301325) (lf 1130517866685792292) (lf 121510062301325) (lf 121510062301325)) (node (lf 2007219) (lf 936856484565352516) (lf 2007219) (lf 2007219)) (lf 9328607239)))) (node (node (node (node (lf 286731) (lf 1144008872681259052) (lf 286731) (lf 286731)) (node (lf 95668988559498) (lf 1117004865827602490) (lf 95668988559498) (lf 95668988559498)) (node (lf 14027448519) (lf 137999850078246) (lf 14027448519) (lf 14027448519)) (node (lf 7986798647) (lf 7453232285785140805654) (lf 7986798647) (lf 7986798647))) (node (node (lf 1400971) (lf 112159515033676) (lf 1400971) (lf 1400971)) (node (lf 11437512780695877238806) (lf 9150566955237920948296) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332287234073) (lf 134703731114058) (lf 53332287234073) (lf 53332287234073)) (node (lf 2105537) (lf 1071957877390688292) (lf 2105537) (lf 2105537))) (node (node (lf 10000416900) (lf 8412697165899917639704) (lf 10000416900) (lf 10000416900)) (node (lf 21475369022) (lf 1117019159479009382) (lf 21475369022) (lf 21475369022)) (node (lf 7181475939) (lf 101164197281800) (lf 7181475939) (lf 7181475939)) (node (lf 3359031) (lf 107764488273988) (lf 3359031) (lf 3359031))) (node (node (lf 105563720712336) (lf 1035927976698921014) (lf 105563720712336) (lf 105563720712336)) (node (lf 14027399367) (lf 138002669142096) (lf 14027399367) (lf 14027399367)) (node (lf 7315742797) (lf 747687708029403172) (lf 7315742797) (lf 7315742797)) (lf 3506533))) (node (node (node (lf 1597579) (lf 105562176487482) (lf 1597579) (lf 1597579)) (node (lf 130303739076749) (lf 126450951569466) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396644407632502259728) (lf 16845832240) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17249018041) (lf 738675004505620506) (lf 17249018041) (lf 17249018041))) (node (node (lf 647199) (lf 1035951068658057312) (lf 647199) (lf 647199)) (node (lf 9076653869361651925142) (lf 8265123241897275113548) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224362949183415074970) (lf 738671711876317192) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195149) (lf 891803990382477350) (lf 3195149) (lf 3195149))) (node (node (lf 10268893333) (lf 7527091331768779194412) (lf 10268893333) (lf 10268893333)) (node (lf 13624729795) (lf 134699301601288) (lf 13624729795) (lf 13624729795)) (node (lf 15369789637) (lf 693635715870965772) (lf 15369789637) (lf 15369789637)) (node (lf 3408193) (lf 7674737355146901635140) (lf 3408193) (lf 3408193))) (node (node (lf 12013854883) (lf 900819988146356278) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385788735498) (lf 1130525562327777302) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13503584176538181550126) (lf 891803995617148966) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3342703))) (node (node (node (lf 10000375941) (lf 7114014731) (lf 10000375941) (lf 10000375941)) (node (lf 7449468967) (lf 918839884214009920) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 134703463465030) (lf 1728595) (lf 1728595)) (node (lf 2105581) (lf 882806692369694746) (lf 2105581) (lf 2105581))) (node (node (lf 7600842271574581133446) (lf 139647305891946) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 32439015923739) (lf 1144026463994724428) (lf 32439015923739) (lf 32439015923739)) (node (lf 12913288357382577569822) (lf 693629112627183624) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3424537) (lf 7674737338654227218470) (lf 3424537) (lf 3424537))) (node (node (lf 86871821664394) (lf 8412616112101741101100) (lf 86871821664394) (lf 86871821664394)) (node (lf 125907840311429) (lf 1130534357481406472) (lf 125907840311429) (lf 125907840311429)) (node (lf 16577781959) (lf 693631311650439180) (lf 16577781959) (lf 16577781959)) (lf 3490125)) (node (node (lf 125355399856260) (lf 1008906379203444790) (lf 125355399856260) (lf 125355399856260)) (node (lf 59928820162573) (lf 1130496975964553252) (lf 59928820162573) (lf 59928820162573)) (node (lf 974899) (lf 104465953882174) (lf 974899) (lf 974899)) (lf 3391869))) (node (node (node (lf 4899086345) (lf 105560230330379) (lf 4899086345) (lf 4899086345)) (node (lf 450611) (lf 9150611986836148224064) (lf 450611) (lf 450611)) (node (lf 14966907031) (lf 1130512371275055172) (lf 14966907031) (lf 14966907031)) (node (lf 14093884496544902398014) (lf 7231889378995314442276) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3422773267) (lf 83569997725720) (lf 3422773267) (lf 3422773267)) (node (lf 96114251522628260181950494) (lf 9372063002007264231514) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1843297) (lf 7674593206973476683784) (lf 1843297) (lf 1843297)) (node (lf 3408169) (lf 111063023042608) (lf 3408169) (lf 3408169))) (node (node (lf 1302679) (lf 9371954890327439704108) (lf 1302679) (lf 1302679)) (node (lf 15503843527) (lf 134700241944598) (lf 15503843527) (lf 15503843527)) (node (lf 2040009) (lf 7453340366678639755276) (lf 2040009) (lf 2040009)) (lf 3440987)) (node (node (lf 3288653861) (lf 1035933474257109050) (lf 3288653861) (lf 3288653861)) (node (lf 8707800064226900869260) (lf 1130496976098770982) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023603) (lf 936859783100235850) (lf 2023603) (lf 2023603)) (lf 900803497418096664)))) (node (node (node (node (lf 548899) (lf 864791193341919286) (lf 548899) (lf 548899)) (node (lf 24741897609229) (lf 1035947767908483130) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972619) (lf 138001058709546) (lf 14966972619) (lf 14966972619)) (node (lf 17114783975) (lf 82469278056470) (lf 17114783975) (lf 17114783975))) (node (node (lf 5167751181) (lf 1144026464867303500) (lf 5167751181) (lf 5167751181)) (node (lf 105015777091751) (lf 1008916274808094792) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909905947) (lf 134704133767248) (lf 52232909905947) (lf 52232909905947)) (node (lf 3318163) (lf 7674737337554715590692) (lf 3318163) (lf 3318163))) (node (node (lf 10256524826167014998022) (lf 8412724187497681911832) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 17248559295) (lf 1103458883646619656) (lf 17248559295) (lf 17248559295)) (node (lf 15369789635) (lf 7305793433487435923464) (lf 15369789635) (lf 15369789635)) (node (lf 3359035) (lf 111063023157322) (lf 3359035) (lf 3359035))) (node (node (lf 1008911880251703440) (lf 7379562420672666271798) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 114912455598217) (lf 1130488178931875862) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315497005) (lf 855774099086491684) (lf 7315497005) (lf 7315497005)) (lf 3424615))) (node (node (node (lf 7158066364012550996100) (lf 109960223064122) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062952877763674252) (lf 139646433312826) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14027448521) (lf 134703462531120) (lf 14027448521) (lf 14027448521)) (node (lf 1007723) (lf 828753601236353050) (lf 1007723) (lf 1007723))) (node (node (lf 1302673) (lf 1117015862219309152) (lf 1302673) (lf 1302673)) (node (lf 106115288719513) (lf 9371927886321861476428) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101305037) (lf 101165002981384) (lf 15101305037) (lf 15101305037)) (node (lf 3211535) (lf 882806693175001126) (lf 3211535) (lf 3211535))) (node (node (lf 12416393367) (lf 9150404810258172526636) (lf 12416393367) (lf 12416393367)) (node (lf 15235375299) (lf 1103486371437723656) (lf 15235375299) (lf 15235375299)) (node (lf 9003074083391570215076) (lf 81373256089612) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3547567) (lf 999906875724726340) (lf 3547567) (lf 3547567))) (node (node (lf 8338730055520019054755) (lf 8412634131997808754742) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8043708269824413548682) (lf 1130494776270176282) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17114718415) (lf 999890386674237478) (lf 17114718415) (lf 17114718415)) (lf 3424627))) (node (node (node (lf 13221666949) (lf 136348770959418) (lf 13221666949) (lf 13221666949)) (node (lf 16040452267) (lf 8412697187890150195264) (lf 16040452267) (lf 16040452267)) (node (lf 1728659) (lf 138002669437008) (lf 1728659) (lf 1728659)) (node (lf 2007261) (lf 7453340374375221149722) (lf 2007261) (lf 2007261))) (node (node (lf 5435957261) (lf 7379472332187444281368) (lf 5435957261) (lf 5435957261)) (node (lf 11585104749883086422042) (lf 1008926170412744794) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 17114603743) (lf 738665108900970504) (lf 17114603743) (lf 17114603743)) (node (lf 3277083) (lf 936839987864404006) (lf 3277083) (lf 3277083))) (node (node (lf 2326554) (lf 8043699245025388494892) (lf 2326554) (lf 2326554)) (node (lf 1026930679425286276) (lf 1130493675819008012) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407143297191) (lf 7453223273088327909388) (lf 131407143297191) (lf 131407143297191)) (lf 3342673)) (node (node (lf 3691372583) (lf 9150611981338590085174) (lf 3691372583) (lf 3691372583)) (node (lf 114912724082885) (lf 138001058660388) (lf 114912724082885) (lf 114912724082885)) (node (lf 811091) (lf 114361558532176) (lf 811091) (lf 811091)) (lf 3506557))) (node (node (node (lf 684626317392527492) (lf 918844284206678088) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12282388627) (lf 1144019866924957760) (lf 12282388627) (lf 12282388627)) (node (lf 122059885166742) (lf 138001863344196) (lf 122059885166742) (lf 122059885166742)) (node (lf 9445881521099734106334) (lf 882795691481890852) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12013707411) (lf 864774698452910104) (lf 12013707411) (lf 12013707411)) (node (lf 140200686117039) (lf 9371972933313251541088) (lf 140200686117039) (lf 140200686117039)) (node (lf 193520556818512) (lf 7453250292487068925960) (lf 193520556818512) (lf 193520556818512)) (node (lf 3260715) (lf 104459510726704) (lf 3260715) (lf 3260715))) (node (node (lf 12819095707) (lf 9371972904725949218860) (lf 12819095707) (lf 12819095707)) (node (lf 48933166964805) (lf 137999850569766) (lf 48933166964805) (lf 48933166964805)) (node (lf 59930564976683) (lf 747680011448008726) (lf 59930564976683) (lf 59930564976683)) (lf 3277151)) (node (node (lf 162730942447652) (lf 918844280247222330) (lf 162730942447652) (lf 162730942447652)) (node (lf 1695823) (lf 101166210834470) (lf 1695823) (lf 1695823)) (node (lf 1859795) (lf 130851816718424) (lf 1859795) (lf 1859795)) (lf 1116976279532273688)))) (node (node (node (node (lf 1204357) (lf 1008906381149601846) (lf 1204357) (lf 1204357)) (node (lf 59926672416781) (lf 1026943867054456890) (lf 59926672416781) (lf 59926672416781)) (node (lf 16040845519) (lf 1103492970789290026) (lf 16040845519) (lf 16040845519)) (node (lf 16577781943) (lf 855766398478565398) (lf 16577781943) (lf 16577781943))) (node (node (lf 774698310208405636) (lf 1035947770391609434) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 135802102669479) (lf 1026930673317609544) (lf 135802102669479) (lf 135802102669479)) (node (lf 12765696389844703002650) (lf 134705073340504) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3547567) (lf 8191264186018032074788) (lf 3547567) (lf 3547567))) (node (node (lf 12282159251) (lf 9150611964845915668504) (lf 12282159251) (lf 12282159251)) (node (lf 4765294659) (lf 1103464381204840456) (lf 4765294659) (lf 4765294659)) (node (lf 1035953273856082082) (lf 7674737322161552801800) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3506491) (lf 7305793463174249873470) (lf 3506491) (lf 3506491))) (node (node (lf 2886000675) (lf 864791191127326774) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 134700241125398) (lf 1663051) (lf 1663051)) (node (lf 15906676941) (lf 936838892379308068) (lf 15906676941) (lf 15906676941)) (lf 3391851))) (node (node (node (lf 4630585349) (lf 119856096297018) (lf 4630585349) (lf 4630585349)) (node (lf 3288719403) (lf 8265042170506912530496) (lf 3288719403) (lf 3288719403)) (node (lf 15101206733) (lf 134704133701680) (lf 15101206733) (lf 15101206733)) (node (lf 2056411) (lf 7231889373497756303386) (lf 2056411) (lf 2056411))) (node (node (lf 1433739) (lf 1117018060974129252) (lf 1433739) (lf 1433739)) (node (lf 105565532897432) (lf 8486529206778466173004) (lf 105565532897432) (lf 105565532897432)) (node (lf 69825498701915) (lf 909808497716707336) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326223) (lf 101166210547750) (lf 3326223) (lf 3326223))) (node (node (lf 12416393353) (lf 1026915279751823404) (lf 12416393353) (lf 12416393353)) (node (lf 55530505183301) (lf 1103490769484300296) (lf 55530505183301) (lf 55530505183301)) (node (lf 13208400242012121219110) (lf 891794099475628044) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3227975) (lf 8191291228506517274698) (lf 3227975) (lf 3227975))) (node (node (lf 303109) (lf 8265123229802647207990) (lf 303109) (lf 303109)) (node (lf 981897982089117834) (lf 138001058578458) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1144045712428351662) (lf 891806194640404522) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3424633))) (node (node (node (lf 188423) (lf 139647305891898) (lf 188423) (lf 188423)) (node (lf 1071961176664260774) (lf 9371927879724791709760) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 22817734738) (lf 1130512370872401982) (lf 22817734738) (lf 22817734738)) (node (lf 1810621) (lf 747687701318516772) (lf 1810621) (lf 1810621))) (node (node (lf 9731940489) (lf 9150359763266782461976) (lf 9731940489) (lf 9731940489)) (node (lf 35738356244535) (lf 1026940568922259546) (lf 35738356244535) (lf 35738356244535)) (node (lf 14967070927) (lf 7674584199774221926408) (lf 14967070927) (lf 14967070927)) (node (lf 3440925) (lf 909820588183650346) (lf 3440925) (lf 3440925))) (node (node (lf 1302559) (lf 9150503889449974857772) (lf 1302559) (lf 1302559)) (node (lf 12027628456416746422278) (lf 138001058463756) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16711999717) (lf 828755799320117260) (lf 16711999717) (lf 16711999717)) (lf 3473749)) (node (node (lf 127005338427555) (lf 1116992771199942710) (lf 127005338427555) (lf 127005338427555)) (node (lf 112713566560397) (lf 1103490771363348516) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023669) (lf 936853186030469182) (lf 2023669) (lf 2023669)) (lf 3408255))) (node (node (node (lf 900803498022609030) (lf 1026930675263766600) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 20669939748) (lf 8486421118188385828936) (lf 20669939748) (lf 20669939748)) (node (lf 1108007568218308758) (lf 1130514570432561222) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 17249067257) (lf 90165859450916) (lf 17249067257) (lf 17249067257))) (node (node (lf 14161207443) (lf 900803495471939608) (lf 14161207443) (lf 14161207443)) (node (lf 864796144030826654) (lf 1117015860944126048) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101321437) (lf 909801896485978120) (lf 15101321437) (lf 15101321437)) (node (lf 3211569) (lf 114355115524144) (lf 3211569) (lf 3211569))) (node (node (lf 14966841503) (lf 1144008871808679980) (lf 14966841503) (lf 14966841503)) (node (lf 48933166964745) (lf 16443179156) (lf 48933166964745) (lf 48933166964745)) (node (lf 58830516477995) (lf 855766402505097238) (lf 58830516477995) (lf 58830516477995)) (lf 3408225)) (node (node (lf 58827831877675) (lf 1035937872303685690) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449747535) (lf 1103489671985922086) (lf 7449747535) (lf 7449747535)) (node (lf 2040053) (lf 7453178242589612261398) (lf 2040053) (lf 2040053)) (lf 94567328596012))))) (node (node (node (node (node (lf 155653) (lf 94567060553772) (lf 155653) (lf 155653)) (node (lf 783720904639398026) (lf 1008918473160097850) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449731143) (lf 1103496269055787046) (lf 7449731143) (lf 7449731143)) (node (lf 8121147447) (lf 7453223278585886048278) (lf 8121147447) (lf 8121147447))) (node (node (lf 614411) (lf 1144024265575612488) (lf 614411) (lf 614411)) (node (lf 65425170161687) (lf 8412697192288196706376) (lf 65425170161687) (lf 65425170161687)) (node (lf 5973286937) (lf 1130525565549002822) (lf 5973286937) (lf 5973286937)) (node (lf 17249018081) (lf 936849888569327652) (lf 17249018081) (lf 17249018081))) (node (node (lf 83572884127876) (lf 8486421091800106762264) (lf 83572884127876) (lf 83572884127876)) (node (lf 1144019320927797406) (lf 1117018059967381604) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 17248821457) (lf 891813890416492552) (lf 17248821457) (lf 17248821457)) (node (lf 3473717) (lf 891820490707484740) (lf 3473717) (lf 3473717))) (node (node (lf 15100747921) (lf 981884780365168694) (lf 15100747921) (lf 15100747921)) (node (lf 114912455614661) (lf 134703463170118) (lf 114912455614661) (lf 114912455614661)) (node (lf 109412288176132714901618730) (lf 101165405732890) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3391845))) (node (node (node (lf 1597575) (lf 1116992772206690358) (lf 1597575) (lf 1597575)) (node (lf 95119232770189) (lf 125351439925306) (lf 95119232770189) (lf 95119232770189)) (node (lf 101553310987325458780586000) (lf 1130525563669954602) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 206716307161176) (lf 999881586957287446) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 253963) (lf 1144034160575987719) (lf 253963) (lf 253963)) (node (lf 105015642742935) (lf 1117002666804592712) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224371956933029675210) (lf 7453115184498247565320) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260681) (lf 828755801064947750) (lf 3260681) (lf 3260681))) (node (node (lf 153933305790472) (lf 9372062965723380514840) (lf 153933305790472) (lf 153933305790472)) (node (lf 13624713411) (lf 1103473177297993736) (lf 13624713411) (lf 13624713411)) (node (lf 1603336999258325028) (lf 999873890375893000) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3309887) (lf 909831584239665214) (lf 3309887) (lf 3309887))) (node (node (lf 12013838499) (lf 8265042165009354391606) (lf 12013838499) (lf 12013838499)) (node (lf 99739700883462732043010058) (lf 1130514567211335702) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076833871) (lf 101166211039270) (lf 61030076833871) (lf 61030076833871)) (lf 3244399))) (node (node (node (lf 10000343173) (lf 126452897726522) (lf 10000343173) (lf 10000343173)) (node (lf 4228243499) (lf 9371846814931498893376) (lf 4228243499) (lf 4228243499)) (node (lf 14027399313) (lf 138004682096688) (lf 14027399313) (lf 14027399313)) (node (lf 2056413) (lf 909811792090628122) (lf 2056413) (lf 2056413))) (node (node (lf 1433759) (lf 1144040758250029158) (lf 1433759) (lf 1433759)) (node (lf 136352328261784) (lf 9150621000632472748108) (lf 136352328261784) (lf 136352328261784)) (node (lf 12913288357932669026334) (lf 675614714117668872) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 3293463) (lf 7305793449980110340134) (lf 3293463) (lf 3293463))) (node (node (lf 3959644179) (lf 9150449846254446313516) (lf 3959644179) (lf 3959644179)) (node (lf 125907840311491) (lf 1130517864806744072) (lf 125907840311491) (lf 125907840311491)) (node (lf 16577847527) (lf 1071938084570775564) (lf 16577847527) (lf 16577847527)) (lf 3244363)) (node (node (lf 94569074278532) (lf 9371927874227233570870) (lf 94569074278532) (lf 94569074278532)) (node (lf 42336231399437) (lf 1103473179177041956) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007735) (lf 111060607123504) (lf 1007735) (lf 1007735)) (lf 3187075))) (node (node (node (lf 1368199) (lf 1026926274868150283) (lf 1368199) (lf 1368199)) (node (lf 4362477585) (lf 9371954901322555981888) (lf 4362477585) (lf 4362477585)) (node (lf 14967005335) (lf 1130525565012131902) (lf 14967005335) (lf 14967005335)) (node (lf 69826438225983) (lf 747687704002871332) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1712273) (lf 918817891968040984) (lf 1712273) (lf 1712273)) (node (lf 69823216705591) (lf 9371981937213971415130) (lf 69823216705591) (lf 69823216705591)) (node (lf 17114587343) (lf 7231871349203642138632) (lf 17114587343) (lf 17114587343)) (node (lf 3260711) (lf 855777393594843178) (lf 3260711) (lf 3260711))) (node (node (lf 6375596055) (lf 8412724198492798189612) (lf 6375596055) (lf 6375596055)) (node (lf 13893181639) (lf 137998105247756) (lf 13893181639) (lf 13893181639)) (node (lf 2040037) (lf 909828289194442764) (lf 2040037) (lf 2040037)) (lf 3342681)) (node (node (lf 1035927981061849222) (lf 981890277923356730) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121509793800333) (lf 134701180977188) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056439) (lf 107762072354884) (lf 2056439) (lf 2056439)) (lf 774702708119928856)))) (node (node (node (node (lf 548875) (lf 100059450884103) (lf 548875) (lf 548875)) (node (lf 1417261) (lf 1144026463994478650) (lf 1417261) (lf 1417261)) (node (lf 14966989007) (lf 1130525563401519142) (lf 14966989007) (lf 14966989007)) (node (lf 17114800375) (lf 7453250300183650320406) (lf 17114800375) (lf 17114800375))) (node (node (lf 1663115) (lf 1117004865827602439) (lf 1663115) (lf 1663115)) (node (lf 105015777091763) (lf 9371927884122838220872) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526963769369) (lf 138002265997386) (lf 66526963769369) (lf 66526963769369)) (node (lf 17248821441) (lf 7453340379872779288612) (lf 17248821441) (lf 17248821441))) (node (node (lf 10201768068) (lf 981868288764755992) (lf 10201768068) (lf 10201768068)) (node (lf 21475369008) (lf 1144040757645885542) (lf 21475369008) (lf 21475369008)) (node (lf 7181492323) (lf 1071957875511640072) (lf 7181492323) (lf 7181492323)) (node (lf 3408183) (lf 936857586492899398) (lf 3408183) (lf 3408183))) (node (node (lf 123155906756752) (lf 100062672142390) (lf 123155906756752) (lf 123155906756752)) (node (lf 114912455614601) (lf 16442884184) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315742765) (lf 765702106538917924) (lf 7315742765) (lf 7315742765)) (lf 3539301))) (node (node (node (lf 1335443) (lf 105557411708939) (lf 1335443) (lf 1335443)) (node (lf 846771849111306380) (lf 1117019159478976570) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 123709085573325) (lf 134702925594672) (lf 123709085573325) (lf 123709085573325)) (node (lf 1153058410315284664) (lf 828752501724708890) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 81605370723245044590002182) (lf 123152416636939) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 9076626847213796245654) (lf 8412697194487219961932) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224371956382669815962) (lf 747678911131074568) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244301) (lf 909818389160394790) (lf 3244301) (lf 3244301))) (node (node (lf 84122774184073) (lf 8043600165833586163756) (lf 84122774184073) (lf 84122774184073)) (node (lf 14161600707) (lf 137997836484616) (lf 14161600707) (lf 14161600707)) (node (lf 15369789605) (lf 738671712144752652) (lf 15369789605) (lf 15369789605)) (node (lf 3440961) (lf 891820484265033796) (lf 3440961) (lf 3440961))) (node (node (lf 15235080355) (lf 9150485880549023481910) (lf 15235080355) (lf 15235080355)) (node (lf 113813212455107) (lf 1130534358420930582) (lf 113813212455107) (lf 113813212455107)) (node (lf 17114718439) (lf 909818394126663718) (lf 17114718439) (lf 17114718439)) (lf 3482023))) (node (node (node (lf 11074117765) (lf 9329000506) (lf 11074117765) (lf 11074117765)) (node (lf 7449600047) (lf 9150503900445091135552) (lf 7449600047) (lf 7449600047)) (node (lf 745555) (lf 138001998348358) (lf 745555) (lf 745555)) (node (lf 2105565) (lf 909828290133966874) (lf 2105565) (lf 2105565))) (node (node (lf 1187857) (lf 1144050653854679160) (lf 1187857) (lf 1187857)) (node (lf 11585104751532957909034) (lf 9372062994310682837068) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101321435) (lf 828747002958528520) (lf 15101321435) (lf 15101321435)) (node (lf 3490073) (lf 891803991590617126) (lf 3490073) (lf 3490073))) (node (node (lf 119857371897994) (lf 900814490588217388) (lf 119857371897994) (lf 119857371897994)) (node (lf 1026932878649893058) (lf 134700107661324) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16577781927) (lf 828747003226963980) (lf 16577781927) (lf 16577781927)) (lf 3178833)) (node (node (lf 125355869642884) (lf 9150593966940080570422) (lf 125355869642884) (lf 125355869642884)) (node (lf 59928551661581) (lf 134701180649508) (lf 59928551661581) (lf 59928551661581)) (node (lf 1007715) (lf 107764488765508) (lf 1007715) (lf 1007715)) (lf 3416479))) (node (node (node (lf 4899151881) (lf 1116998269764829248) (lf 4899151881) (lf 4899151881)) (node (lf 483379) (lf 9371972915721065496640) (lf 483379) (lf 483379)) (node (lf 16577716375) (lf 1130514570298343492) (lf 16577716375) (lf 16577716375)) (node (lf 14093884496544365527102) (lf 7453250307880231714852) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 5570256915) (lf 1116976278525132824) (lf 5570256915) (lf 5570256915)) (node (lf 106115691372719) (lf 8486529217773582450784) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332690018385) (lf 747672310840082440) (lf 53332690018385) (lf 53332690018385)) (node (lf 3457321) (lf 12348751920) (lf 3457321) (lf 3457321))) (node (node (lf 1564831) (lf 8486529189186280128556) (lf 1564831) (lf 1564831)) (node (lf 8486430125394151096454) (lf 137999045263386) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136354878750920) (lf 999876089399148556) (lf 136354878750920) (lf 136354878750920)) (lf 3490139)) (node (node (lf 2617548809) (lf 105560230330426) (lf 2617548809) (lf 2617548809)) (node (lf 8707854109071898132620) (lf 134701314867238) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056419) (lf 111060607238218) (lf 2056419) (lf 2056419)) (lf 981868290979348504)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900819990092513334) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403964941) (lf 119853881704506) (lf 59926403964941) (lf 59926403964941)) (node (lf 16040714443) (lf 1130507971483648042) (lf 16040714443) (lf 16040714443)) (node (lf 2089207) (lf 909828289865531414) (lf 2089207) (lf 2089207))) (node (node (lf 81000834017446539126980612) (lf 1008926172627337306) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015777091735) (lf 9150593976835685220424) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909840411) (lf 138002668650576) (lf 52232909840411) (lf 52232909840411)) (node (lf 3350935) (lf 891802892078989348) (lf 3350935) (lf 3350935))) (node (node (lf 10256632915856673923078) (lf 9150593950447406153752) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12953559225) (lf 1130480481410842632) (lf 12953559225) (lf 12953559225)) (node (lf 15369789603) (lf 7674728314962298044424) (lf 15369789603) (lf 15369789603)) (node (lf 3391803) (lf 114361558040656) (lf 3391803) (lf 3391803))) (node (node (lf 123158188458128) (lf 7527136373262611120182) (lf 123158188458128) (lf 123158188458128)) (node (lf 13490495625) (lf 1103472078725873686) (lf 13490495625) (lf 13490495625)) (node (lf 1941733) (lf 882795696850763812) (lf 1941733) (lf 1941733)) (lf 3457383))) (node (node (node (lf 1089541) (lf 112159246352442) (lf 1089541) (lf 1089541)) (node (lf 8707709974640019669132) (lf 1144050653250650170) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15101206735) (lf 138001997414448) (lf 15101206735) (lf 15101206735)) (node (lf 1007707) (lf 7453232287984164061210) (lf 1007707) (lf 1007707))) (node (node (lf 1433745) (lf 1144037459983581280) (lf 1433745) (lf 1433745)) (node (lf 136902151184567) (lf 8412724216084984234060) (lf 136902151184567) (lf 136902151184567)) (node (lf 123160135155916) (lf 855765302188163080) (lf 123160135155916) (lf 123160135155916)) (node (lf 3244303) (lf 891813892429758502) (lf 3244303) (lf 3244303))) (node (node (lf 101715094462601) (lf 900814488306401324) (lf 101715094462601) (lf 101715094462601)) (node (lf 8338874188302428700867) (lf 1130507969201946632) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 101165003014156) (lf 1892455) (lf 1892455)) (node (lf 3227973) (lf 7674755370644922777670) (lf 3227973) (lf 3227973))) (node (node (lf 1351717) (lf 918834386655871030) (lf 1351717) (lf 1351717)) (node (lf 927853687049044106) (lf 1103475377529241626) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 17114718383) (lf 1071947980712296486) (lf 17114718383) (lf 17114718383)) (lf 3252619))) (node (node (node (lf 13221798021) (lf 139646432919559) (lf 13221798021) (lf 13221798021)) (node (lf 12819226791) (lf 8486484164185122619456) (lf 12819226791) (lf 12819226791)) (node (lf 14698569923) (lf 16443179096) (lf 14698569923) (lf 14698569923)) (node (lf 2007229) (lf 855768597501820954) (lf 2007229) (lf 2007229))) (node (node (lf 3288473609) (lf 8043555118842196099096) (lf 3288473609) (lf 3288473609)) (node (lf 12953559213) (lf 9150593986731289870426) (lf 12953559213) (lf 12953559213)) (node (lf 15101321375) (lf 828752500516749320) (lf 15101321375) (lf 15101321375)) (node (lf 3293467) (lf 999890383050309670) (lf 3293467) (lf 3293467))) (node (node (lf 19059130380) (lf 8265060173910305767468) (lf 19059130380) (lf 19059130380)) (node (lf 1026932878448541828) (lf 1130494775330652172) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 135805189808295) (lf 738667310608580620) (lf 135805189808295) (lf 135805189808295)) (lf 3375445)) (node (node (lf 6912663591) (lf 9371972910223507357750) (lf 6912663591) (lf 6912663591)) (node (lf 121510062301387) (lf 1103486373316771876) (lf 121510062301387) (lf 121510062301387)) (node (lf 811059) (lf 12349243480) (lf 811059) (lf 811059)) (lf 3539325))) (node (node (node (lf 7379382255801213173892) (lf 918844284475113544) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 100067571941522) (lf 9372062987713613070400) (lf 100067571941522) (lf 100067571941522)) (node (lf 135254830104726) (lf 1103503967650562116) (lf 135254830104726) (lf 135254830104726)) (node (lf 9445881521099734106302) (lf 891802890870849572) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14161191059) (lf 9150449835259330035736) (lf 14161191059) (lf 14161191059)) (node (lf 140200686117023) (lf 1035951066711900256) (lf 140200686117023) (lf 140200686117023)) (node (lf 1585320401457315920) (lf 101164196954120) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3309867) (lf 936856480001851440) (lf 3309867) (lf 3309867))) (node (node (lf 14966579355) (lf 9150620983040286703660) (lf 14966579355) (lf 14966579355)) (node (lf 40136939708425) (lf 138000119005226) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076801099) (lf 765694409957523478) (lf 61030076801099) (lf 61030076801099)) (lf 3318163)) (node (node (lf 162730271342600) (lf 981894675969933370) (lf 162730271342600) (lf 162730271342600)) (node (lf 5436465227) (lf 138001058676774) (lf 5436465227) (lf 5436465227)) (node (lf 1859763) (lf 6051225692985136201750) (lf 1859763) (lf 1859763)) (lf 1143997877296545816)))) (node (node (node (node (lf 1335429) (lf 1008906381418037302) (lf 1335429) (lf 1335429)) (node (lf 59926403915789) (lf 1035951066443415610) (lf 59926403915789) (lf 59926403915789)) (node (lf 1712209) (lf 1130514568553513002) (lf 1712209) (lf 1712209)) (node (lf 2023607) (lf 8191210135125922136086) (lf 2023607) (lf 2023607))) (node (node (lf 918813498284261508) (lf 119856096428122) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 135802102669463) (lf 9150611991234194735176) (lf 135802102669463) (lf 135802102669463)) (node (lf 12765696389844702937114) (lf 134706147213400) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3383707) (lf 936838888352776228) (lf 3383707) (lf 3383707))) (node (node (lf 12282224791) (lf 9371972893730832941080) (lf 12282224791) (lf 12282224791)) (node (lf 5033730115) (lf 1130485978969063432) (lf 5033730115) (lf 5033730115)) (node (lf 1876069) (lf 891787498916200456) (lf 1876069) (lf 1876069)) (node (lf 3522875) (lf 7674728344649111994430) (lf 3522875) (lf 3522875))) (node (node (lf 3422904355) (lf 9150449851752004452406) (lf 3422904355) (lf 3422904355)) (node (lf 50033081294923) (lf 137998776008726) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906676909) (lf 90169886310436) (lf 15906676909) (lf 15906676909)) (lf 3441003))) (node (node (node (lf 2483134469) (lf 123154362794042) (lf 2483134469) (lf 2483134469)) (node (lf 3288719399) (lf 8412616123096857378880) (lf 3288719399) (lf 3288719399)) (node (lf 123709085556881) (lf 138002668585008) (lf 123709085556881) (lf 123709085556881)) (node (lf 1007725) (lf 7305676349792728727578) (lf 1007725) (lf 1007725))) (node (node (lf 1695883) (lf 1117018061242564708) (lf 1695883) (lf 1695883)) (node (lf 136352328261814) (lf 1026932872340865100) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825498701903) (lf 936830095480979464) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162391) (lf 999900283486847014) (lf 3162391) (lf 3162391))) (node (node (lf 828746454143238280) (lf 94565114003500) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 6778593349) (lf 1130512367248523272) (lf 6778593349) (lf 6778593349)) (node (lf 13208400238163494748198) (lf 909808497985142796) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3260743) (lf 999910174259609674) (lf 3260743) (lf 3260743))) (node (node (lf 827429) (lf 8412697182392592056374) (lf 827429) (lf 827429)) (node (lf 1679437) (lf 1130512368456482842) (lf 1679437) (lf 1679437)) (node (lf 1958097) (lf 93468421193770) (lf 1958097) (lf 1958097)) (lf 3449251))) (node (node (node (lf 319495) (lf 900825487650652224) (lf 319495) (lf 319495)) (node (lf 3288719405) (lf 8412724209487914467392) (lf 3288719405) (lf 3288719405)) (node (lf 186922882973764) (lf 1130514569895690302) (lf 186922882973764) (lf 186922882973764)) (node (lf 9445858999802391134396) (lf 828753601907441700) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 1187981) (lf 7527091320773662916632) (lf 1187981) (lf 1187981)) (node (lf 69823350956091) (lf 9150612001129799385178) (lf 69823350956091) (lf 69823350956091)) (node (lf 17114587355) (lf 738665111585325064) (lf 17114587355) (lf 17114587355)) (node (lf 3473693) (lf 93464394334250) (lf 3473693) (lf 3473693))) (node (node (lf 2080595991) (lf 8265123224305089069100) (lf 2080595991) (lf 2080595991)) (node (lf 98531217785703672605851654) (lf 1130507969470382092) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504023753) (lf 765688908372852748) (lf 15504023753) (lf 15504023753)) (lf 3490133)) (node (node (lf 127005875298467) (lf 1144014369366818870) (lf 127005875298467) (lf 127005875298467)) (node (lf 121509793849485) (lf 1103492970386636836) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056437) (lf 104463537471550) (lf 2056437) (lf 2056437)) (lf 3441023))) (node (node (node (lf 1138699) (lf 1035937874518523976) (lf 1138699) (lf 1138699)) (node (lf 2523172) (lf 918844282260521032) (lf 2523172) (lf 2523172)) (node (lf 6510288969) (lf 1103496271203270726) (lf 6510288969) (lf 6510288969)) (node (lf 2105599) (lf 855785095276511268) (lf 2105599) (lf 2105599))) (node (node (lf 12013756563) (lf 9150485864056349065240) (lf 12013756563) (lf 12013756563)) (node (lf 1144019871287656622) (lf 1144037459111002208) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 141302345490641) (lf 936823494652854280) (lf 141302345490641) (lf 141302345490641)) (node (lf 3309873) (lf 122052099637296) (lf 3309873) (lf 3309873))) (node (node (lf 12953313433) (lf 9372062976718496792620) (lf 12953313433) (lf 12953313433)) (node (lf 48933703852101) (lf 12349243515) (lf 48933703852101) (lf 48933703852101)) (node (lf 109412288176133265261609034) (lf 82473304915990) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3440993)) (node (node (lf 90067113590792198824411146) (lf 109958276907066) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5302214727) (lf 1130511269750145062) (lf 5302214727) (lf 5302214727)) (node (lf 2007269) (lf 8191048005539336503318) (lf 2007269) (lf 2007269)) (lf 900814492534374444))))) (node (node (node (node (node (lf 548869) (lf 94567328989228) (lf 548869) (lf 548869)) (node (lf 95669055742090) (lf 1026932871938015290) (lf 95669055742090) (lf 95669055742090)) (node (lf 7449862223) (lf 1130517866820010022) (lf 7449862223) (lf 7449862223)) (node (lf 8523800679) (lf 738672808166719510) (lf 8523800679) (lf 8523800679))) (node (node (lf 1155211) (lf 1008918476045942860) (lf 1155211) (lf 1155211)) (node (lf 11437512784544503578662) (lf 8486484168583169130568) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8120901657) (lf 1130534361642156102) (lf 8120901657) (lf 8120901657)) (node (lf 17249018049) (lf 101166076330020) (lf 17249018049) (lf 17249018049))) (node (node (lf 10201768082) (lf 918817893981454360) (lf 10201768082) (lf 10201768082)) (node (lf 1581121) (lf 1144039658134257764) (lf 1581121) (lf 1581121)) (node (lf 1153045214564942032) (lf 909828288926007304) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3506485) (lf 909834889216999492) (lf 3506485) (lf 3506485))) (node (node (lf 15101075609) (lf 1008906378532044854) (lf 15101075609) (lf 15101075609)) (node (lf 13490512069) (lf 134703731605578) (lf 13490512069) (lf 13490512069)) (node (lf 1941613) (lf 855768601528352794) (lf 1941613) (lf 1941613)) (lf 3424613))) (node (node (node (lf 1204363) (lf 1116992772475125814) (lf 1204363) (lf 1204363)) (node (lf 103915460059277) (lf 1117018059967332410) (lf 103915460059277) (lf 103915460059277)) (node (lf 12396576851988690042896) (lf 1130534359763107882) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 25233924184) (lf 6125057707475405668378) (lf 25233924184) (lf 25233924184))) (node (node (lf 385035) (lf 1144034161448697946) (lf 385035) (lf 385035)) (node (lf 7010591510958326464662) (lf 1144024264971468872) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675162) (lf 675621317093015560) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326217) (lf 7453250308979743342630) (lf 3326217) (lf 3326217))) (node (node (lf 153937533673494) (lf 819749694074175532) (lf 153937533673494) (lf 153937533673494)) (node (lf 14161584323) (lf 1130494775062216712) (lf 14161584323) (lf 14161584323)) (node (lf 13134568224772871192612) (lf 1071931485487562760) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3350935) (lf 936853182003937342) (lf 3350935) (lf 3350935))) (node (node (lf 15235063971) (lf 8412616117599299239990) (lf 15235063971) (lf 15235063971)) (node (lf 99740291179273090748661770) (lf 1130517865746268182) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438324303) (lf 855775198598119462) (lf 69826438324303) (lf 69826438324303)) (lf 3285391))) (node (node (node (lf 11074084997) (lf 126450682773515) (lf 11074084997) (lf 11074084997)) (node (lf 7449468971) (lf 8265060184905422045248) (lf 7449468971) (lf 7449468971)) (node (lf 15101206673) (lf 138001461477438) (lf 15101206673) (lf 15101206673)) (node (lf 2056381) (lf 84668301312026) (lf 2056381) (lf 2056381))) (node (node (lf 1695903) (lf 136348770959466) (lf 1695903) (lf 1695903)) (node (lf 34638576115755) (lf 9371981929517390020684) (lf 34638576115755) (lf 34638576115755)) (node (lf 105785658228184424664121374) (lf 7453160220494521352200) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326231) (lf 7674728331454972461094) (lf 3326231) (lf 3326231))) (node (node (lf 6107389979) (lf 7527172396562072010796) (lf 6107389979) (lf 6107389979)) (node (lf 125907840344261) (lf 134699301928968) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040911047) (lf 6051225687487578062860) (lf 16040911047) (lf 16040911047)) (lf 3293515)) (node (node (lf 125355869642914) (lf 8412724203990356328502) (lf 125355869642914) (lf 125355869642914)) (node (lf 59928551710733) (lf 1130494776941264932) (lf 59928551710733) (lf 59928551710733)) (node (lf 974947) (lf 114359142055984) (lf 974947) (lf 974947)) (lf 3219847))) (node (node (node (lf 1630343) (lf 1035933476472012864) (lf 1630343) (lf 1630343)) (node (lf 11215908654132681342992) (lf 8486529200181396406336) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14161600663) (lf 1130534361105285182) (lf 14161600663) (lf 14161600663)) (node (lf 14093884496544902529118) (lf 828755800930730020) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1204243) (lf 1026904284635545624) (lf 1204243) (lf 1204243)) (node (lf 96111964126363120197550110) (lf 1117012562409242714) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 17114587295) (lf 7305658325498614562824) (lf 17114587295) (lf 17114587295)) (node (lf 3309863) (lf 909820589123387434) (lf 3309863) (lf 3309863))) (node (node (lf 6375858207) (lf 1008900881645305900) (lf 6375858207) (lf 6375858207)) (node (lf 15503794375) (lf 1130525561656688652) (lf 15503794375) (lf 15503794375)) (node (lf 1876169) (lf 936849886958714892) (lf 1876169) (lf 1876169)) (lf 3359067)) (node (node (lf 1035927981531652230) (lf 1008911876090232890) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8707854109071898132676) (lf 1130525563267301412) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023651) (lf 936857584076980294) (lf 2023651) (lf 2023651)) (lf 83566776221707)))) (node (node (node (node (lf 286739) (lf 100059450884107) (lf 286739) (lf 286739)) (node (lf 26941055131685) (lf 1008926169741606970) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040730831) (lf 1130534359494672422) (lf 16040730831) (lf 16040730831)) (node (lf 2040055) (lf 765694405930991638) (lf 2040055) (lf 2040055))) (node (node (lf 1155085) (lf 1117004866834595916) (lf 1155085) (lf 1155085)) (node (lf 101717107957927) (lf 8412724213885960978504) (lf 101717107957927) (lf 101717107957927)) (node (lf 12691900407449987383320) (lf 1130525565817438282) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3195139) (lf 7674728330355460833316) (lf 3195139) (lf 3195139))) (node (node (lf 1237015) (lf 9150566928849641881624) (lf 1237015) (lf 1237015)) (node (lf 12953575613) (lf 9372063008604333998182) (lf 12953575613) (lf 12953575613)) (node (lf 7181459491) (lf 7453340364479616499720) (lf 7181459491) (lf 7181459491)) (node (lf 3424567) (lf 108863999901766) (lf 3424567) (lf 3424567))) (node (node (lf 123158188507288) (lf 1116992771199549494) (lf 123158188507288) (lf 123158188507288)) (node (lf 13490512009) (lf 138003608666206) (lf 13490512009) (lf 13490512009)) (node (lf 7315693645) (lf 90169885982756) (lf 7315693645) (lf 7315693645)) (lf 3359079))) (node (node (node (lf 1597587) (lf 105562444922938) (lf 1597587) (lf 1597587)) (node (lf 1062952877763674276) (lf 1144040757645852730) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14027448525) (lf 138001460478000) (lf 14027448525) (lf 14027448525)) (node (lf 2056315) (lf 7453223280784909303834) (lf 2056315) (lf 2056315))) (node (node (lf 1187979) (lf 123154631311456) (lf 1187979) (lf 1187979)) (node (lf 9076653869361651826838) (lf 8486484170782192386124) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305051) (lf 765693309640589320) (lf 15101305051) (lf 15101305051)) (node (lf 3326221) (lf 91265371078694) (lf 3326221) (lf 3326221))) (node (node (lf 101715094462613) (lf 8412535047308448284716) (lf 101715094462613) (lf 101715094462613)) (node (lf 15235342531) (lf 134702523547656) (lf 15235342531) (lf 15235342531)) (node (lf 15906676901) (lf 747678911399510028) (lf 15906676901) (lf 15906676901)) (node (lf 3506497) (lf 936856480538820676) (lf 3506497) (lf 3506497))) (node (node (lf 12013887651) (lf 9371846809433940754486) (lf 12013887651) (lf 12013887651)) (node (lf 120410416455883) (lf 1103472078994309146) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911055) (lf 936839991890935846) (lf 16040911055) (lf 16040911055)) (lf 3359091))) (node (node (node (lf 13221601413) (lf 136348502523962) (lf 13221601413) (lf 13221601413)) (node (lf 11745452199) (lf 9371864829330008408128) (lf 11745452199) (lf 11745452199)) (node (lf 1794259) (lf 138002266783818) (lf 1794259) (lf 1794259)) (node (lf 2105533) (lf 936849887898239002) (lf 2105533) (lf 2105533))) (node (node (lf 1140957193) (lf 1144050654123114616) (lf 1140957193) (lf 1140957193)) (node (lf 11585104751532957909018) (lf 8412724223781565628506) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140202833862875) (lf 7453178234893030866952) (lf 140202833862875) (lf 140202833862875)) (node (lf 3195163) (lf 7674755353052736733222) (lf 3195163) (lf 3195163))) (node (node (lf 119857170497674) (lf 9150485875051465343020) (lf 119857170497674) (lf 119857170497674)) (node (lf 918844288368394372) (lf 137998642544652) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15503777959) (lf 7453178237092054122508) (lf 15503777959) (lf 15503777959)) (lf 3211601)) (node (node (lf 1368103) (lf 8486529194683838267446) (lf 1368103) (lf 1368103)) (node (lf 12249124497688531386436) (lf 137999715532836) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1007699) (lf 108864000393286) (lf 1007699) (lf 1007699)) (lf 3441021))) (node (node (node (lf 79791760533807327459983364) (lf 1116998270033264704) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3959873587) (lf 9150620994035402981440) (lf 3959873587) (lf 3959873587)) (node (lf 16577519767) (lf 1103496271069052996) (lf 16577519767) (lf 16577519767)) (node (lf 141304358887615) (lf 765702102512386084) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10134659219) (lf 8043645190834743672856) (lf 10134659219) (lf 10134659219)) (node (lf 106115691372703) (lf 1026943867457142880) (lf 106115691372703) (lf 106115691372703)) (node (lf 1585320401457315920) (lf 765686706665242632) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195179) (lf 130854232637488) (lf 3195179) (lf 3195179))) (node (node (lf 1826975) (lf 1026915280154820652) (lf 1826975) (lf 1826975)) (node (lf 1646665) (lf 134701181468708) (lf 1646665) (lf 1646665)) (node (lf 61030211084363) (lf 693636815919464470) (lf 61030211084363) (lf 61030211084363)) (lf 3539291)) (node (node (lf 3288653833) (lf 1116998268757737530) (lf 3288653833) (lf 3288653833)) (node (lf 8707854107422429315212) (lf 137999849750566) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056403) (lf 114359142121552) (lf 2056403) (lf 2056403)) (lf 1008889888475185176)))) (node (node (node (node (lf 1106053) (lf 918834388870463542) (lf 1106053) (lf 1106053)) (node (lf 26941055082509) (lf 1117012562409111610) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972615) (lf 1130511270018580522) (lf 14966972615) (lf 14966972615)) (node (lf 17114783927) (lf 101165136805910) (lf 17114783927) (lf 17114783927))) (node (node (lf 112711552868493) (lf 1026940570868416602) (lf 112711552868493) (lf 112711552868493)) (node (lf 135802505339063) (lf 9371954905720602493000) (lf 135802505339063) (lf 135802505339063)) (node (lf 50033349713947) (lf 1130525566220091472) (lf 50033349713947) (lf 50033349713947)) (node (lf 3449251) (lf 8191246171619522560036) (lf 3449251) (lf 3449251))) (node (node (lf 10256632915856606773254) (lf 8486529178191163850776) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1153027620231151800) (lf 134700107628552) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15504007363) (lf 882780299661443080) (lf 15504007363) (lf 15504007363)) (node (lf 3440955) (lf 122058139484248) (lf 3440955) (lf 3440955))) (node (node (lf 1335331) (lf 8043645207327418089526) (lf 1335331) (lf 1335331)) (node (lf 14027399305) (lf 1130494776001740822) (lf 14027399305) (lf 14027399305)) (node (lf 1941709) (lf 891802896105521188) (lf 1941709) (lf 1941709)) (lf 3539303))) (node (node (node (lf 872488965) (lf 112159514787898) (lf 872488965) (lf 872488965)) (node (lf 1062952877763625100) (lf 7527172407557188288576) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 123709085556937) (lf 134703730999344) (lf 123709085556937) (lf 123709085556937)) (node (lf 1007675) (lf 747682206444732442) (lf 1007675) (lf 1007675))) (node (node (lf 1695889) (lf 1035953267681312868) (lf 1695889) (lf 1695889)) (node (lf 136901614297241) (lf 1008918473831350348) (lf 136901614297241) (lf 136901614297241)) (node (lf 1826911) (lf 882786899952435208) (lf 1826911) (lf 1826911)) (node (lf 3260687) (lf 909828290939273254) (lf 3260687) (lf 3260687))) (node (node (lf 10268876937) (lf 918828887084318764) (lf 10268876937) (lf 10268876937)) (node (lf 1613893) (lf 1103489669972656136) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 855765302456598540) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162439) (lf 8191264204709729747014) (lf 3162439) (lf 3162439))) (node (node (lf 368677) (lf 9150503894947532996662) (lf 368677) (lf 368677)) (node (lf 981897982156300426) (lf 1130496975293464602) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 140203773452495) (lf 93468420866090) (lf 140203773452495) (lf 140203773452495)) (lf 3375481))) (node (node (node (lf 7231862348606289805445) (lf 139647037456442) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16040452263) (lf 981890278997311552) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 138003608961118) (lf 14698569875) (lf 14698569875)) (node (lf 1941725) (lf 8191210137324945391642) (lf 1941725) (lf 1941725))) (node (node (lf 5435957257) (lf 8264916047727113371672) (lf 5435957257) (lf 5435957257)) (node (lf 12886450348) (lf 9371954915616207143002) (lf 12886450348) (lf 12886450348)) (node (lf 140202833862863) (lf 7305649318299359805448) (lf 140202833862863) (lf 140202833862863)) (node (lf 3375389) (lf 1071947978161979430) (lf 3375389) (lf 3375389))) (node (node (lf 19059130380) (lf 8412634126500250615852) (lf 19059130380) (lf 19059130380)) (node (lf 1026932878649892996) (lf 1130496974353940492) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9076870067985174806694) (lf 828753600296828940) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391829)) (node (node (lf 88859811120685952352403462) (lf 9150620988537844842550) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724082829) (lf 1130507971080994852) (lf 114912724082829) (lf 114912724082829)) (node (lf 679987) (lf 891817189756682302) (lf 679987) (lf 679987)) (lf 3359103))) (node (node (node (lf 900799099506311300) (lf 981894678989979720) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 20669939748) (lf 8043699260418551283784) (lf 20669939748) (lf 20669939748)) (node (lf 135254024700054) (lf 1130525565414785092) (lf 135254024700054) (lf 135254024700054)) (node (lf 9445881521099733975230) (lf 909817289648767012) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10403111059) (lf 7527172385566955733016) (lf 10403111059) (lf 10403111059)) (node (lf 140200551833775) (lf 9150621011627589025888) (lf 140200551833775) (lf 140200551833775)) (node (lf 193520556769360) (lf 882780298319101960) (lf 193520556769360) (lf 193520556769360)) (node (lf 3326251) (lf 107758045659184) (lf 3326251) (lf 3326251))) (node (node (lf 12819095703) (lf 9371981911925203976236) (lf 12819095703) (lf 12819095703)) (node (lf 48933703852103) (lf 16442884144) (lf 48933703852103) (lf 48933703852103)) (node (lf 61030076801067) (lf 82473304588310) (lf 61030076801067) (lf 61030076801067)) (lf 3342687)) (node (node (lf 162730942431240) (lf 1008916274136809530) (lf 162730942431240) (lf 162730942431240)) (node (lf 5436465223) (lf 1103486373450989606) (lf 5436465223) (lf 5436465223)) (node (lf 1728691) (lf 6272586621870053474326) (lf 1728691) (lf 1728691)) (lf 819749699509993516)))) (node (node (node (node (lf 1597573) (lf 1026920777309929483) (lf 1597573) (lf 1597573)) (node (lf 11068532859376786292772) (lf 123152416636986) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 44535523156041) (lf 1130517867088445482) (lf 44535523156041) (lf 44535523156041)) (node (lf 2039929) (lf 882787996242837526) (lf 2039929) (lf 2039929))) (node (node (lf 7527046280383705464964) (lf 1117012562409111559) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015642841255) (lf 9371972920119112007752) (lf 105015642841255) (lf 105015642841255)) (node (lf 12765696388194831515674) (lf 138004682096728) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3178761) (lf 8191291207615796346916) (lf 3178761) (lf 3178761))) (node (node (lf 6715326495144419672198) (lf 9150620972045170425880) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 5033746499) (lf 1130488177992351752) (lf 5033746499) (lf 5033746499)) (node (lf 59930162274341) (lf 909801897425715208) (lf 59930162274341) (lf 59930162274341)) (node (lf 3211583) (lf 882809986475393086) (lf 3211583) (lf 3211583))) (node (node (lf 6644129827) (lf 9371810780636921724982) (lf 6644129827) (lf 6644129827)) (node (lf 58829979623499) (lf 134702523662358) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906480301) (lf 999889287162609700) (lf 15906480301) (lf 15906480301)) (lf 3457387))) (node (node (node (lf 4630618117) (lf 123154631229498) (lf 4630618117) (lf 4630618117)) (node (lf 4228259887) (lf 8486403099391829803072) (lf 4228259887) (lf 4228259887)) (node (lf 14027432081) (lf 16442392624) (lf 14027432081) (lf 14027432081)) (node (lf 25502367852) (lf 7453250302382673575962) (lf 25502367852) (lf 25502367852))) (node (node (lf 1302663) (lf 1144039658134208523) (lf 1302663) (lf 1302663)) (node (lf 1116998273120780440) (lf 9150611993433217990732) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 69825364451407) (lf 81372987981832) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211543) (lf 1071957877524906022) (lf 3211543) (lf 3211543))) (node (node (lf 1269787) (lf 1116987273641410604) (lf 1269787) (lf 1269787)) (node (lf 6778626117) (lf 1103492968507588616) (lf 6778626117) (lf 6778626117)) (node (lf 13208400242012120989734) (lf 936830095749414924) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3342663) (lf 1071967769371279434) (lf 3342663) (lf 3342663))) (node (node (lf 6778363941) (lf 8486484158687564480566) (lf 6778363941) (lf 6778363941)) (node (lf 44535388921925) (lf 1130514567479771162) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941713) (lf 12349243440) (lf 1941713) (lf 1941713)) (lf 3473785))) (node (node (node (lf 581639) (lf 981890281211904064) (lf 581639) (lf 581639)) (node (lf 4362477615) (lf 8486511185782886891584) (lf 4362477615) (lf 4362477615)) (node (lf 22817685572) (lf 1130517868430622782) (lf 22817685572) (lf 22817685572)) (node (lf 2089087) (lf 7231871364596804927524) (lf 2089087) (lf 2089087))) (node (node (lf 14026940557) (lf 819738702179123224) (lf 14026940557) (lf 14026940557)) (node (lf 69823350956087) (lf 9371972930014716657754) (lf 69823350956087) (lf 69823350956087)) (node (lf 14967070879) (lf 8191093033839028895752) (lf 14967070879) (lf 14967070879)) (node (lf 3490077) (lf 909828291207708714) (lf 3490077) (lf 3490077))) (node (node (lf 4228112411) (lf 8412697176895033917484) (lf 4228112411) (lf 4228112411)) (node (lf 12027736546106405347334) (lf 1130512367516958732) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 2040039) (lf 101164465389580) (lf 2040039) (lf 2040039)) (lf 3539285)) (node (node (lf 127005875364007) (lf 9372062982216054931510) (lf 127005875364007) (lf 127005875364007)) (node (lf 121510062301381) (lf 1130514568150859812) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007267) (lf 891820488291565636) (lf 2007267) (lf 2007267)) (lf 3473791))) (node (node (node (lf 106507) (lf 109960223342664) (lf 106507) (lf 106507)) (node (lf 1499191) (lf 9150503904843137646664) (lf 1499191) (lf 1499191)) (node (lf 8120967257) (lf 1130517868967493702) (lf 8120967257) (lf 8120967257)) (node (lf 17249067233) (lf 882806693040783396) (lf 17249067233) (lf 17249067233))) (node (node (lf 14161240211) (lf 9371846792941266337816) (lf 14161240211) (lf 14161240211)) (node (lf 1144019871287656606) (lf 9372063005305799114848) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15101321425) (lf 74772696662024) (lf 15101321425) (lf 15101321425)) (node (lf 3375413) (lf 130849266401328) (lf 3375413) (lf 3375413))) (node (node (lf 15100797081) (lf 864791188308705334) (lf 15100797081) (lf 15100797081)) (node (lf 44535120437257) (lf 16845832340) (lf 44535120437257) (lf 44535120437257)) (node (lf 109412288176133265261609002) (lf 738675011216506906) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3490145)) (node (node (lf 90068884478223274941366282) (lf 1117002666804314170) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989323) (lf 1130512369261789222) (lf 6375989323) (lf 6375989323)) (node (lf 2023543) (lf 6272631657866327261206) (lf 2023543) (lf 2023543)) (lf 918828891312324652))))))
set_option maxRecDepth 524288 in
private def p31373 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd7435a905b8f6a1cea82bc05d00be2ffa809c0870c76404a7f8cff104a200b410550558c761004202904198723e8461a41518112054281bcfa119092d6e81b9035201a410460990550d2e40dc820903504aa18e40b6830504fe0a9482b8b5a9ee7011c7b950579742019482b815d01d2016c0688211048e020c82d905d01960fcc82c505d8c86190407285c2a0b702344038579189d415e8048bbaa0ab41046155047811a1024065504184aa408a81bc25500ca41040d0904702da40da81dd03b015941163da86c0a0771adc7c88110a06f095406e904103420134043903700ca1a5c31c8301060a032c18382a520124114106905103c6415461581a100ca153c81d90571741416605686b50d231a443608116a0af016c1f985ef0bca415c206847aa0af090482786fd815a1ae413386938d261bf282acba102ba2eea5e0cf5f0b852e4e8298bc102ca2e4a829c15d02c22eaa81dd03b00ed41460408083176d413e06c80d5168941160d0804d038941060b69040a007021c80146bd8f8a1af2820c63904aa0c14149904500864102826c0430135408602d9020a09704840395005815a401434f504984aa0194823c29303c14116323864304aa021c81b822f2087037404d504197a630ac0f88b30a06f06a41054351870a0d427f6c13508ed1a5e7f686970c8e190c1178251204631627f6d037188a01347f68c0f03de2d2c7bc8c589fdb019412a81a11fda078281fc15d022140f612a82aca07715740e5503980c201ca81bc697206b191c3219033846608dc818c08b04a240b2817c237205b068c105502b8f8a1cda814c3f700be058405686b50d22409e39d835aa04b1f1c35946978d2e31627fec5f10bca018c03282ad1ff91a5e34b90238c7205b41888300a04303a480fc0ad0d6a407634886c10225406e0b98ff08d2f1a5c8068c27016a02ec622820f04222fa45b49019809a026a80bc0ef023d1a5e62c8c4502da1a5c31c81c717d207ac607901705260c1280bc69704aa303c62281eb038e2fa280ac075071a11c2806c08b2019404e1eb83b69f0b02347c250118d261b9a807c13b008601ca3cdc7db0f9a1e6a0a8c63b02a140361288206839b3d7c65041c7838e00740e6500b8c720a5418882fca01318ec0a6c0890299401e044815181ee0542802c7c50d61400e025809aa00318ec20183ff1fff321c7d08c909ffb18e405f80c1060914162f785049ff7019412a81a103c11a5e34b863905fa0c4462c4ff980c201e24bbc6011fb219a234bc9770aca1a5c4bc4c79803e00c40e2469792ee159c64f8639129e25f42ac89750c0e14347fc87dd0d2e1e4c29c837b06ee0dcc5a58c9918f20e4e02483929ff318e44be862f05b219a27fbc6691fd71f5c34e87c98f9218fa4bbcfeb12ed3fd607080729fe318ec4bdc08902a125de16c86390c5e17bc2f28f4d12f63fc44a8855d12ee143430186230f6e1a743c785391fe70d6423b4ff18906327a7a6c6011e993fbe20b85069fdb0a4c62c4feb852a31627f4c6010c450bfe2f785e508ed0bf617f80c505f93efe33e85ad0ce91c4630e82b3023209c4155469b8d361c4234ccfbf0e2506b60d581ad0bf1189622d875d0c4a1a643e04fd99fb21f5a7f3c11905593f9630186209fc7051c0a94fe18c023f127efc7b91fbb1f343804fdb8f761a5c39683089fb31a743db86249faf10742e14fc78c7e13cc7e387ca9fab18442fd8687056a18b27e9c6010c493f460d380329f9f068c02681c89f9b182433547298e520c2a7e5c30b05123f26394870b8fb21c2a7e3c7cd0ef53f16318866a9f87181431147038e060c2c34b872c9f831f5c7dfc7d90dfd3ef613c8f878c7e3e1c3814fbb84d609e27dcc44d08b53ede2cb865c9f6b09ac0ea82868f671ecc2ec4fb3887e170a7d8c6db0eb31ef43ac4d018c72183433a4ccd9a0233c41648ccc8d9b1a6436647558eaa1d9e3ec87668e1f1a5c38782889f573eac2fc4faf8db63eb63de87029f5700b4017851a89df13bc7d4c7bb0f7a1df27d3c60905be0a1a7d2c01b005e0d3a7d1c0f302053d9e1958f669f430234208832b07753e7e081802d03953e7631c86811f370b5432e4f99816e031c0c64f9780ce18641b64f9580c2038409b80748003001c002800107ee0ddc1ad81131f271cf47c8c7a70d853e3e03384111f1b0db42a5c5410a9617e27c5c5291f1318fc3c38f878f7a1f3a0d3c1a5034e17e2239c61908e6019c208836c9f0b104c1dd4f838272040a7c0c0e102d604c40c54f7f8836032a7bec4b307d93dee2f385f308e910a61fa84289ef30384030813b00e53dde09c810c9eeb04ac0778104832b12cc1f8418f832a02cc0c74f7380c20e5c03b4f718bf618343164f6f818a06427b6c63914653dae030839500ed3da639b87c50e993d9e0468411076514162f2847488f311e42f4847289fb1414281865c89f313f427c865c9ecb2d0424a8b489ec705bc0c5818d0d1a13ec32e4f618816019c1c2832306d90e4e03080e3072601da7afc16f09fe3d7620684e89eb718d41cf858b1eb3126431f87671eaf1f643e44f5584a6081a7a9c6230a461ee43c2c7cd0f093d4631f86f90f5a1f427a7c5ef0bc2167c221c4b30cb910c6218844301953d3631186690f6e3d2e3ec87d69e9312243134f478c0a18927a2c5cb04ed3d0e0d4824f03d1) (ReplayFast.packedGroup 6 0x35c1fc80ad0d6a1ed439d91350b7614d489b854718f544de1fc805906f20d7a89ac081092a322406b816100b20fe405686b50f6a1cec35987c70dde1ac43e2874d00c602f40cbc0b7083231ec1bc8197226a07f287cc01106b5065e02c81970026066c1ae90f9180544d63228643041a44d404d80a1009e0f9a89acc8907f2191431c864307da2d840498a0d09761092892c495226644a48929088a2673074891c08b218a448a898c0250195426684c8c56a25b317412c912ca25f10fc065512da132313a895c0df046d44a60458253041600c431d84150775449624a85050c8a18ec3219127011a10541db83bb00620c6419283f1224a037481480cb04a6307a893cc1d011643141299122a053020406b83792051449611c823f04163042891c20b1806068c0f68bdea2432d9c8098c96a23f2eb463380e90592052288ecba3174a19861d183aa892f0b240cfc62f0c7215e424b83a31466080410183a70cc2067a5d5cbab092a2e927ffc63b1ffd132e33284caa2370ef41db51198ab2072a1d5c579075543ee12290fa833f067c0ce85931ead43f631c90fc874709141648011002605241d18202850b083c4a04281850a0a047ab5061a0c2321c1fe8c90a22f1ac40565115a1fe08fc60a450582d61412889c54718694446888824b049a2fe2888cc0f0492319a81bd037191d443e33284950995443631d8639182a3074332849515c9442e2bc8a148a0b05bc28251098af23052883c7cd0f631ec42ec46e78dce1dd43628116a1eb18ec31c90f505b60b7c50c51058c7618e44cb8a5b05ca2792881c2c905cd440629a85baa1ff091411d8c2ea1fb154c2dd50fb849a309a87cc53503c543de2a485baa003101c80050f58c7618e44e282dd1309439e3d38722a04b30bc1418b9c96e72dcc0f790e718551a3e7b689ec802b005405690250d1d43ce35c81fd21e31dd437a50ef979e3044816c08b2059439e5b9861f21cd43b68768bc2a1cf07b40f790e6a1db0b2461350e782422f3c8738c2f21d70c4416250e782422de416c85f10bca014416090e39eea0ac239ac7b50e692dce30f8bf516e6439c87180ef17de07c45e38f8380a23e0a874c1a30465439e81182591fe1439607790908e7f1c9c39f50e3824217c42f282b10581418e83180aca1c3013411281a30389437e60882c9185d437604590c4a1b7431c18650498342412286cc1390589435e35186ac822303a408850d5859207f2869c08303f941be3e6906ea19f09841864b6d9eca2db27fac6470c8608da38ac7cd0e292db68678b6d1fea2ee45b681f117762ec47bbc0511eed43463dc87018f9a1c0485350cf96da04e45dd50cd826e01ca865c7530e4e1aba864c0510205431e3dd872c8d2b1a543a950c58352093c10550c38f723fa2860cf6516d905460a88504a17f188c85ec63f0f721f343e550bb8e0a1bb63d686eca173179485bc5ef08e12f4e0448bd2a16b09b48588278a16741cc13c4ff5963e01840228ff4a1631c2439990af8f863fa2312c44d090e1892856c1ff203b40743784ff19fe22fba3b4c7cd0ed142ae82286f08f771ef43dd50a98d7202b23abc7cd0ead429e13682789edb0c1c85490a71ed942a631c90a905b60b9453950a98c72277416e899aa14f0b7c4c650a58876170a851c26d04ed428662e840118cd406e0b983049ecb05a4804415182e205425e9c0f1029d2f2e13782e5059d2e8606e90028faf1f643eb8fe080f301e45ad8bcb17ea07ac0f78bd31662038432086431ee6170a37ec0e1026201ca03ccbcb0be2179431c825902da0c1437e82ad17ea07ac0f78bd31662011c098807897273d9458f46fd84b218e40b6830517963ff480682a50a9216ec0f183f3081e106c016901b20a22e4c31c8305054a0c041838ba100b6304c629823b01b21bf284fc40f0195427611d823d17d5426e20d84e8a13318e40bb82950609425e06d904c97972f2c7f882592045425631c82b9056e0bf203cc0610c7201cc03c80b70ac216ea848c06302ee4242849c6390b760fcc37e5091852a047a807c13b201d421e09d8ff4a0f709b483d4bcba10e07bc09d813916312d4e5e58b5316ad423e32186411fad423606d8072a1170184071839700f5422631d8c1d1f423062843c16d20460c4405a818aa10b1ed4371508381aa034458a507983d607bc5914bcb842e08445e5500f862203840c546a38f6a1a8a805c63b16823e8459e4ff1a0162d6c7f8900f0c86190431d8639172e41e40b28bc118193fc603e808101062ecc5f581731fe1403e06680d5164e0184807507996b62e5c83c869720fe090431c831105fa09fc82c508180b6044a83fc63b080210146018fa117fd416602d9058a01f03540688b27201e2d5283cc0e701d241e283ec0d9015941ee13b8699059d1c4e3ec8712a0f3406c5d95077818e0c125afc63b011a3e841db8b5f07ae31fa83ac27720e73f7c3115071886e064a5a9c20f16a53e560228f94a0df1c0413b506d8c7217c42f2816d20460ab41824feb980614dc63d46ab8f8e1aaa7abc5d90c7e3d5c3d7466b9fd619aa835cfeb1fc11a7634e87d71f8941a663f846b192d419e5af846b16cd41963e386eea0c71ac43e286a8813f013c04f504d810e4132809c40920254186200840518f51aee39f8695815a1a5435d505f8d6a02b282ec31b015a)) (q (ReplayFast.packedGroup 6 0xc8410185711eb1067e164824502be02040cf4f69813e18e47b48ff11922106c89f4ff197fa0914040815f00b202b435a87b50e761acc3e386ef0d9e0e8c895825721f53da68368bfd048a02040af8059015a1ad43da873b0d661f1c37786cf03f20b6404f83a31ed23fc412d835b06f616f464a512b97fa0914040815f00b202b435a87b50e761acc3e386ef0d9e027c1d18f691fe143ee8a1835a9fe3016431c8ff106b60d841bd85350b76327a7f8c40d083632627b4c0591fe12ff60af809f010218ec7b4808d1f422ff460b90c5225242dc20282ea982f18ec31c839b21120fdc7af8c1e97fb18ec209808d07760c9418c8fa105b2016460b90c52252444405686b50f6a1cec17590b700b20d6c1b083750a6e2ff260bc63b0c72141420984e909d602341dd832506320edc1de839b00b2422460b914906ea1cdc39d87c50f6a1d3435a8425015a307c11c912b21f53da604f863b0c7245047b483fb0802452e7af8c889ed34504126815f013e020402c80ad0d6a1ed439d86c11ed2437460e914b229b30642358b9901d2044c0918c22a297437418f914980b20d6c1bd8c229fe30de41ad4f69a2823da404f815f049a020402c80ad0d6a1ed43608ff1172f01645ff846b172e03a4089812318153fc61268059015a1ad43da86c105b23fc423581ef204b01648128c41173a048c08a514581ba032a7b4c24d02be41b40408059015a1ad43da873b063e3da48a2835aa28f022c10581a3178f07c45e3514586f6302a7b4c31f00b202b435a87b50e763da28a0c09f092e0b642f885e5184e324404590c5181e450483083a108d60ac45d68283028e26328a0cc270116431460782d92222057c0408059015a1ad43da873b2282321c23582811759450618f914122870dec64f514180b20d6a24bc6390836125c89fc25721ed125e20d9131092e44ec88d913d97d607bc608513ba27231ec1fa85bd18fd44e61fe83f7226b16f46445131847e09245f7449782be020402c80ad0d6a1ed439d8497216e448e20d815f010211ac88d8beb05022e6288dc63904a6151c2dd50b797fe3fc60f78c34892f18e420d8059224e0c7c1b0835b0a6a0dec2dd825318450a06074828320b1027e04f8281092e42dc8908c651fe2446a890d1210102057c8915121819e035c89051239942091c31d8fa1190a10140468059015a1ac43e286a91886423c64b90130812319c5b350b78502125c612808d218a44da24bc281092e03546214a2b8a6e28aa24bc09f0502323c24b8c65216e446e5ad8c0ca16f0a047f84497813e0a046508401010201640af824d015a1acc3e386cf0dde1d0c85b90dd092e309285bc281226d3fc60f78c429ed314dc1b04c678422446c17448579fe22fd2371d131077515de18282a508f5124e34b8c668503179431d82811f4242da175cc0f03de3112174c03701290a0624a88570502317412a906c850312543718c1d10ae08e405a809f1922124c80081610102141402c862f0c720b243328a330ae215dc61c80d5015a1adc3d387230ee60bac1748307189e0a045d58133032613ac26446e390ae125461c80bb218a1b8a5f3c0ad0d721dd43d485aa90af2f9c04f8495192214147b4912310ae31745ad906c90af307431c82c90cca216c42b80e50195448e5f3840b21713da624a912298ef035461c4be7813e065e32086430b85027e282863b032e027c0468fa1082a0edc1dd8c85077a0c641928c7706ea3da464b8be72257023420a863b22553da65f383f701ae18e42dd8535084e3da4899409f8b7a065c04f8be784ae44da04fc197192e141431c809f17ce309489a815f20a6319418282a5226f310c0f78c0ca26b18e42dd8535032e323c89b913521330fd402c831f213144d62a38c84a267016484cc37906b92f9e0cb808b17cd027e0cb8c8f192e02f405b8419190a44cc6328be7184a027c84c9052813f0de40cb8c8f01ae051c0408059226a0fd404f5137991e0fd406b808100b21cec3da86b5015a44d611d8c42a267065c20c8c8506f202dc05e83f501ae051c040805902be2f9c6128245013f02b435886b30f8a1f1c3a686ef084e0ef41cf83bf0782080463b8b67041a027a5f3d0c5041630340d181ed17cd065e2de8196a05303540678b58832f065c12b8239019202ec24a863b20da3e841db83bb077a0c641929029225f301c0f78c3ca0530584040805901ae0fe481480ad18d61ac41bf912d8f8a1d34213506d98721b8e0f78c02832f16f428286450c76190c8978197011a1b8a0cbc639225e16ec0cb849518ba44b42a4906ca25f065c24a85e50bde106420a912d08f5065e2de8196a2570eec012912ea24b022c10580232255065e28286450c76190c0cb808d082a1b8e1db83bb004a44e20cbd125048a44d424a8161028e020402c86391756322406b83f9015a1ac435986b50f8a1f1c3da874d0dde1cec37181970b7614d489b8c7b21fa300c141819b03ad065e64483f901ae02f40618196a24b125431d9133224a023420a8025077544d624a81470a0a191c3218063226a103c895912f183a30e407280cb010e2d8411982110ff544be31d808d225e0eda895c6470c86022c103820b0196068c895513580c6051c28286450c76190c8928245226a023420a83b7077644e6065832501ba0fc289ac49502c2020402c86391912) (ReplayFast.packedGroup 6 0x28248a440eb800a027c04080590c7618bc31c857701d6437464f91150836105420c912718f6321462d8663183103ae00280eb02be05748938c5b08d62e8a075c0050aee2dcc00285770b42027c04080590c7618bc31c823f015a1acc3e386cf0f620b2450a8a19029203b40759113142614343038539220e1e423d8c0050aee15ec8a6911b216d15ee20c8bfe8aef168404f808100b218ec3178639185e30d40af8fa10832446c61c8a091822437c5f79131142a286487d80ad0af6284c35986070f8e14e4367879102921f3407680eb0f61001620e86410c8600142e1432186b217942f685570c7618e46178bef188a310c332853715c900162bb8379013e18ec31786390b42001416c82590b7615842af8a8d1e9a2a2a002c577193e141431d8639000a057c89384e909d63faa002c3790102016419090ff015a1ac435987c50f8e1a7c3678bc7000a318e1648b7383de2fe2002c09f0102016431d89f502920014037856b16e6285a5e3c08100b243fc05686b50f6a1cec35987c70d9e07e404f90df20c10c865e38321226208f45fc4321978e15dc04080590c7202b48a6912904a644041904bc7985e30448948c868aef107432086430b862f1c06485050c72106c2bb91271fe2414a2bbc41b178e03241ac85050bca18e42f78577082a020402c906d21fe02b435a87b50e760de402c8c63192a3172836c415178e43741bc914a978f10743208643178e170a7b4cc2f229e31125e3c41b178e058489b4bc7978e07e47b4909d04862fba7b4c41520da020402c8f68978f032489f80bd010244f410581a32126454411e8bc6a127032405e85050c720c04183913d040e083420a8059015a1ad43da873b22a2424c29a81ef2132300a8a8c0c917de07b4877514d83de2faa89fc415227e321e1bc808100b244c4643514b810201646088c15047e321e63180ac975b2eb48a5914d190e45448a7910aa2a3317c2058c5aa29f18ec31c82c90cca2862643d14b1932102c643514d983e102c60c514b881e106463f5143815a423c35946638592198a899c0592299442e31d8c85184a32847d082c92216323a890c09f010232846129121225e323a626c419189944be18f83aa9eaf014c0824663942a286405685730af6198c35987c70d9e3d5c0a4512782be058463243218d6a1ed439d86b30f8e1b3c84c913306423172884c63b0116442444e50f9943205242b9857b0cc63d5e07680eb1ead1ce639c908f8f8e1d0a1dbc08d076d418687c814898d718ec1fc83f5206d318e02c86b30d6a1f1c3da86cf0e760d6c190c15f013e0204008831f02920b24893409f813e31ac31c906118c60c8412a90f716b5318e631863b013e18e47af912e8643027c190914118c74184190908f193e124c1fd8b5b185e0904631508f883a190432191430b85318e847809f0642020402c8c5b08d62e8c63180e902ba048c80f5143a0c2423c8a191498c7209642dd91138a8e444c5ffc1ef17fd450e190913f97f207bc617508f813e4184190908f227e327c5ad9140a27f027c31d8639227e3d7c0cb51418c7618e48a0513fa11e027c89f839ca2833d7c62f513f8b7a43f60f78c06a11f18ec04f86390a0a418427484eb0642423c7f5c37907ee01647f582590e6e0d6c18c831f226a31727f8c2a506093fae1fb86390b7614d487e4c0b880a0d6402c8c0b06320c7c89a8feb1fe20d7a89ac63b077702341dd4ffd9ffa032a605c40500b20d6c1b0837b0a6e302a87ec35f0e6f1cdc3e2874d0855418604f86410c86103420d85c29ed302b435a87b50e760de464ac31f06b50c8604f832118d7035406b839c975b103420b8c7e873b18ec31c8f5f1879067e36786ef0e86067a190c09f0c760c841cd8fa108260e745d68c6b191a31ce31c83fb227e3ffa635c63b1f4242da5d6c39d013e18e41908413080a0fdc5d6913f17fb023431d84130c72141427483b7087644ba5d6c63b013e18e47af8c98873b18ec04f86390a0a0c8420984e909d602341dd832506320edc1de8fa117fa09140af808100b202b435886b50f8a1ed4354874d0e760e74635803b186a10a45af8211012910a61bf8424873b01641ad837b06ea31ca190c09f0c7618e419083f308520e7463d906d141232441fd914a9413095c87e439d813e2ff419084290c7618e428283f309d20b2420083f5073a0e845048c95175a10ec64c4bad84ae2eb264ac63b0c7214141f984e905b212dc31d85f10bca18e4646846b05623db44f681871ebe23ac89581231929323631d86391ebe31fa5d6c6390b7610ec2a38c7e88530d641fe83f7226a4182190cbfd048a057c04f808100b202b435986b50f8e1ed436786ef0e861b041908429033e31ec2358ba501d2044c0918c8c88530c845fe82450102057c02c80ad0d6a1ed4360809f1ed22eb464f8b9708520a0463d846b1749327e31c913e975b01645d680e90226048c64f44298c76027c31c85051ed213a42758bfd048a02040af8059015a1ad43da86c10d661f1c37786b10f8a1d3416484b7172e066c101839f05022eb421485bd225741a45d350fb83de444a5d6cc8708d62eb2140c15f01020a027b4c4170836321a190cbfd048a02040af8059015a1ad43da873b0d661f1c3a186ef0d9e0b2404f84b70c5e3da40cf8ff106420d6a7f8c37b19190c8637780810026))) (q (q (ReplayFast.packedGroup 6 0x8cc31d8b5916ce125449c8b5312a628260238f7892a7191c2f885e50c820aa418b82ea921b18ec1e089371406084424a8c4290af191c32182330c7617c42f2863918222d5c6128c1f092a0f044a98a0315662d4c17280471ef20aa44d847b18d661f1c37781fd0e870834826473ba262057c0408005164e2d145948b2d00ba03641fa82c9033602b435987c70dde07f41068211041e2c545918087009a410a347c5790d1d169e002863b0c722c9c58e8b4b17262d2414185a68cc30a0c074824900ba066c33040eb81d63092373d0630129198637381d68c5f12545d582831819169e33289c48af717c42f282b1000a18ec5938b1d166a2e4c2bd4505800a18ec2f685e5164e2cd45a08b4b059215e450a8b9308d6155c5158b3c892f047c00d86fc873b1bbc3678495000a18ec3178639164e2cd40cd82c921f2080a190cc1d184e10045f5805d0d6a1adc3da87a70e761dcc190839d18490c8660e8c2708020c845db40eb984e17b42f28c190aae03ac8864493825a01ca1cec46b18320c7c07583608643443c60a42cb892a315a0e6c1fd001e066c0a48c03092a30320cbc415193d03b687f9115182100160028b6c81d7309c29b8bea813f02b489686b08027016404286bb21310016282863b013e001406680d501ae004c8148c3d010e404c63b80eb0d2e198461a840b0f6230442bc80ec81d7096420790231ff9004e00280d701aa027c00980eb073a3da462140ed80d60e2c54440eb813e001406a80d7002630f4814839d185e31146088087188643143328321186a001404f863b0c7201ac1c58a8c8027001406b80d50a0a004c20780eb185e0b240768c35000a027c31d806b071627d2076c359000a035406b839d2171004e00280d701aa30f2002c01301da001434b8b5b032e07bc83f40058b7a001400983f3187a327c87e40ed8026027c31d863901da125c80082cb09260b2450a8a190b4e0732249c013092e4004002863b2142124c6328fa1080a323224bc5bd092d198e1088938892f03b400983f3000a027c31d85f10bca317c64f82c9180e125c63f8fa119120ffc895906905060ac44c2449780260fcc64f800507fa100c6448bfd192d0bae87a910481db004c31d863901da400416582eb080a10047af863b206d0bae31d863903990b2e0099001000a18ec64c8c97080a10046468fa11911065e82a8c4481db004c0768c15032e42241cd83ff092e30920cbc4032272305c61240ed87e644a488d913a81d730f460882532249004e0758013032e2d6c0764197802603ac00285050c72096418281970476198c2de827f0102301c1528ba701d2057482c419781d600142de8c1f0116431487e401381d6001404f808100b218ec2bb82cb21ba445405686b30f8e1b3c377874305d6215c504819718be124c62d8fa118ba44242bc83ab0752004c1de81ff041a08445ae80df0141065e5d691150aee020431d82c9142a20ec0a48197001e03a40fe820d0422083c5af890d223a453c2bc910b08d631ea504c85705d600142bb808100b203ac16590dd222a02b435987c70e861ac43e286a9013e18ec5048c5f092644bc62e808d202610246338b5c9413215c17580050aee020402c80eb0596437488a80ad0d6a1ed439d86b30f8e1bbc367809f0c7618e41648a15143220ec0a48011001e07f41068211041e065c48685a306c124365c88b6917d20144504485785d600142bb808100b203ac16590dd222a02b435b87a70ee61ad43da86c1182a215c613809f2266132c8854857859643740028c1f182a0bac6138577010201640759115015a1adc3d387730d661f1c3a1809f0c7618e47af84cb22410bae00285770102016407582cb21ba445405686b30f8e1bbc367863904ae215c48682eb18bd2436002809f010218ec164883b0292003c0fe820d0422083c2de8b8b16c62f8c64f8051016e026a42bc25721ba18e460f82eb881e43da165c0eb16e60bac0028577010201641659111015a1adc3d387730d6a1ed4360809f0cc6303c5cb890c85d70b2c075835910ae318c2f285ed0aae027c31d8639142a286450985a305d5282606f809a90af001416585770102016488880ad0d6a1ed439d80eb0cc6303c5f58857181524362658c0c90af03248a3466383de03aa2bbc15f2282449a165c5bd01d6001487e40eb800a027c282863b0c7230f40758663188a2d6c5f78661186a15dc20587b1182215e450a8ae9059607b4615838b151201b4486909515ce42c413b47b184a24492330cb5b17de3114323863b0bda179432183590a6e155c5708a1303da19840fc857903f630e44b0901304651986608825121dd03ae04f808100b230bc0af8663188a093405686b30d6a1adc3e387b50f4e1b3c37787430d821dcc3d88c350aee03ac86e8661182103ae6178c4502be027c5f780eb0996310a3d8cc2f02be020402c8663188a093405686b50f6a1cec002809f0f6243746088bc706f631023d8cc45187a0c842068c0a8cc700142de8c3c800b027c31d85f10bca00141f983f707f60fd46358fff18e645242bb87b11f4211ac62e8c030cc6125a3d8c3f717fd198e1588ba50af70b2414189848aef18ec8204005883a190432180050b8503b60f7885681d711ac8124005800a141431c80eb04b20c140768c9f05263132076c0ed0af64522076cc350832) (ReplayFast.packedGroup 6 0x2dd2265c1a10395131e1fa840119310c861b38476815b02b435b87a70ee6130a075c0eb17662eec5dc8005163e28240f58bb08597022c7aa40eb81d62fe46238c2f000a2cd450481eb17ad0a1612985ba84b70184023807681d70b2c32086430c7618e45e080ea839b0b2434740eb859600140758b411922323c33281cd05d6313a0e6c00516820a145048c4e81d7096c16580050642132c07581cd1692315c175c0e100c2022c09d8a090b4e01ca0e6c4012262057c2f885e5092a19944a982eb056205ac0998f810102073406e818a839b18ec31c88a50af6420c05a80ad03261adc27587a70ee6131a075c2cb0996096c190863b0be2179428280eb181a30943d882c90af21fe43308a151eda1ac40e640eb8596096c19085f10bca12548a7895305d62fac07586b182d60ac2282c00516522e4c8a78b488997310c36984950a0a254a190c005169631146078ca1092a254c50486b284b700143238641062e096c5a08c03187228240f58bde850b2f7c61c86470c72190c60e822f05920a1212dc6410c8e0c5c16580050c7618e419086b10d722c9c6068061092a1994452825b09951ae6358850500ba132c5a890e120f1132e2008505011644c40af80810c8e190c2bd80c1016a132c09d8a09046e082400e8072899700145c98b49210602b435b87a70ee6132a358c505000a2d2c50486ce8a0b022c0028b2d01c204ec50485050b4f00740218ff504111416002903916590c863208647062e0b2c00286d30e860c840758b2717d6303435c87f9039a453a190c6410c8e0c5c16585f10bca190c059816b05621ac42d38a09045e4132075c2cb0da61d0c20085f10bca0c8407582b116a2169a12dc043121903ae200832101ba021c165825b0c76018c06580eb0a0a0b242bc87b1039a2852075c005165203ac20587b08643017436982cb2262057c04086b10ff22d5c068832101591d0e00286470c76190c5a58c2721da32845048495045e2fa410789388da700145968bef18222d543d846cf981e1ace0f58be88cc318ec4f289ed092a15e4650457b8116191c321902f040d0e3620685c283fb0b2404086ef033e07f41088b68859700143238643071a022c12982070416007401181a3046e15ec1658b41121a313a2bdc6430c8e0e340458253040e082c0d1823701ba008c31c80c70b7615ec31786b28597190c323838d0116094c103820b034608dc06e8023003a032c20d86610d9e243416589528d9f094c045820b03461ace0029079164d19860028b2d163a310a2bdc023003a00141ce8b2c871b057c31c838d018a031c2dd85350af6300c60e816b0cc22e922bdc639071a031c06285bb016602fc0b5816f0d621acc317857a8d6702cc05f80050c5e2ca2358c6b10ff215ec5aa88568d63191c32182330be2179415880050c762ca46088beb184a2e6424a828312a624b45048b528c5f010c1cec56100ed0e36898815f010200141c68b411806307402e819b05920e740218f79189d0e7660e8c39000a2d0432386450c7618e4321823316c20844068893903fa250437787c70d6602b425f8c8f1ebe32241f683f7126e31ec20f83c9126a0e24636438d8c7618e43588f5f16462d543fc839d00862d740e6c04316aa0b24072863b0c723d7c898815f01021254606805d039a1f1c359871f071a02b4367826500c20b24072863b0c723d7c0af89ed22060e7c31789e3026241c403a46cf80c2039431d86391ebe191c2f286410bde0c5c09d9014871b18ec31c8f5f07fa32141c68f95171d073604086cf0dde1d0c0e6439d859218ec31c8f5f2262057c0408005164e15ec5c98b4900ba066c4a983ff073a04cc3e386b30e3e02b4369826513c91b4e03182c902be0204183910304fe047c07381490da61e9c379826303f91fe6164913102be0204323863b0c8608cc3318a2b0422034449c87f9127a12541d08c0d015a066c8794663800a18ec5c9866316292d56164863b0c723d7c00286470c862cb4621849512a628241178bcf1272084c5ac8ba116f12c8e31d86391ebe44c40af8005165230445f58c2500ba0ffc24a895316462d460218f7896470014594813b0c7618e47af8c2501ca02045ab80d1015a1adc3d38773031a13ac261473b88d60ac237ac6b7015904d609a908c8d631cec3588beb05921bd40218f7917e91bd65f78beb180e191c322864304660fb45aa83c1042224da35ccb5f18191ac639d913102be020402e87b10d62010c59182c90336425c1068b5103fa3de437a87750d72314c1fa907c96a33de46154b23a262057c0408c11183e308c06c8b668d63106c31d863909d213ac25b805d2262191c322864304660fb45b982c90d6230f45b18211127a24e435ac39f126d1ac602e815f01020fd43588b5916ca036405682810d6a2d443da8b2320cd1ac61fa82c901c20174030815f0102034c1e080ad050224dc358821104261f145ce8bcf0e9a04c4023842506de01d25b9d13102be02046088b57183e308c0688b6787ea02b489186b518321ed4591c31f06ee409a3d8c05d2262057c42b8b230592066c5af8c9707ea1ec25afc857008612545aecf7912a51ec60708081188603643d880ac9647010c0308c25163b12544a9890d8276423242bc6470c8a18ec321823307da215c1648a2b121a30f464b8211092a24e2515c6470c86)) (q (ReplayFast.packedGroup 6 0x18c44bb47a98c623f32037c05900dd161631985848b0318cc2c045838c66160a2bfc6330afd15f6319857c893b18d424e44998c6a126204ac07f012907fe04181fe829302040a4435d80be0d721d3c085074d0d6e02f835a86c3017c1b0435f80be0d7a0ebc05d03ad045e02d8116822b016c08a43a5810a0e921d4c0850751080e04182028ccf18c433342cd8c6e0b3224fc635093d126e31a849a85a718dc16942d18c6e0b42167c637059d19a631886688cdb18c43364201810608020a8c06302a11e9e3de87b28f271ef43c946cb8f7a1b2a3c3c7bd0f0d1e8e3e687ca8db31f3436c47818f8a445a3a0c7c50f451cce3e287408e631ccc398471d8e661c72384c7330e111b8639986e08eff1e043bf476d8f021db23aec7810eb91d2e3c0874a8dbf1e0436f479f8f5a1e7a3cac7ad0f291d263d687488f131eb43c445d98fb217623ccc7d90f311e3e3ec878e8e4f1c9c3d547778e4e1dda3b2c7270ec91d4e39387528eeb1dd43d447738f4e1dca3b1c7a70ec518fe3ea863e8fa31f4c31f47cb8f9618fa3e7c7d10c7d1ebe3e7863e8bb31ebc2ec4b398592057c12282e6966b09441054b3181d2016c81f4b2d81b6010c81c46fd80c21bf2594c16d201d2c9e31c8fbe964701447d143b3811a0eca0f0c06503c10ed604683b4877302341dc41e980ca07a20f2c06503c9078e03281e283cf01940f3420b8116082a102c08b0409081e04582068413022c10446798c7219e233ac6390ce919ce31c86728cef18e433b44a78c76129a254c63b095112ae31d84aa894b18ec252436d80ce0db208fc063023d01d6030807480f7018403d409d810e027204dc0870135028604380a08a6717f4299407780c201da316c5fb0c59052e044814a829f02240a744ad8c7612b258fc00520152c7609790e49633038c7b94b1580ca3d0a515c0051695254e0028b48928300145a2493d800a2d0249bc005167924360028b38914b00145964857800a2ca23fcc005164d1f1e0028b188f6b001458a47b1800a2c7a3a1c00516691c8e33f865c8d87096484f44978b361972089c113092e1c8c3618eeb0e4b018c0b58133023d1c8e3908dad03de32ea390c16b00c604ac80b471f8e0a1be63d686f88d9f0374043809d0136062c367859f0ddf0b5411746d581ba021c04e809b031a062c2cf868d09660b545c3865c8da704cc75b46cf81ba021c04e809b031a062c2cf82290d1a110a361c0ef1b89125e24b81128d83167c117449780c605ac09884968d2308441078d52826b3adc02180630269044e08986911d823bc435bc1eb1d1a011c7bc8f008d231a447228ead1db63844040815f059203a402e824903360a0c35b46918d6a1b040f58e6d008e1a42360c4c71c2a28240f58e04898f1ae40f584c7008e38ba35cc28302c6066c041805d047e0b2435c46b580c236b4070804521991a467bc8ede898f01848438e4c8223057c02e828302210e8e71a804301b601848258e0b01d2016c0af8ea70592036c11f901d0cc5044e26381131d823bc47298ee31a1e38641d181231e490e8e074815d0336020411e805d1bb20374801820d2159044e26383a31d5a3a9c6748e351c160b240af80e900b208fc06e86630de21ed436081128cc7020c04382030402066410690191cc5124e348815f00b20b24041823f02221b0c36087a70f6a1bcc390820104c2440a1d1c3a3092515ee02581028927124c124805d0102057c2bd82c90336080c37886ef0f6a1f1c360871f2206073418386631c22044409082ba8cc7057c02e86628af7198476d44c78af6131c1d18ead1d4e33a471a8e0b1ab208fc04182c902be03a410882010de21ed436080590227044c348c1231da1131e263857b0102057c35a8ead1d4e33a47058d59047e0b2402c80e904221a4410046b582be020402e82490d6a3b6c70882c903361ae607486b784061a4634886f08d6b092402e815f01021984164819b04061bc43da86c10cc707bc66380e9022d19860f78cf28af73b04778850583de343a263ce350927333c0f78e44875713a422784aa87470a0c70881ef198d07f6326865b062d073677581ef1a0d0546022849280e701cc0e6817502a107368048072833f00bc1aa40ed800a2cc2075c56b057901ce5b680ed188e03b40758005166a0384032813b00e601145c040ed8af603ac03285f10bca1414076819f1f020aac0fe81cd18b107f612b80650be21794155854903cd067e07086450c8204ec03d818f031605bc1cb850681db1414070857b01d64374076815f20a201943238641060e0c5c09d8a0900f601cc00e801b008a010c33086630d6e09fc88187250e461c7c3ba87a70f8e1b543a386f31712057c31d86390d6a0e8c7af84c7033e0eac88f419f833e31145f4819903f91ade03282c10ac6079235ac15f171e12548a7911e8cc701940b58299023d198628280eb00ca03843208647062e04ec039801d04ae198a282c57b059203ac86e86610a091ace0d086b08cc303ac358801d0cc11416002863b0c7219043218b4b17821412330d0dd0cc2037404386470c861ac40d0822f01351ac612b868f80ca198e2a481e28cc300145968b410c8e191431d86390c8608cc58a866304223d7c49e893907da1ad22bdc0eb21ba019460980051652038409d857b00e507360e68c4e8b4f05ac065457b808a) (q (ReplayFast.packedGroup 6 0x183c0b68c94992f35040918d28992b064c3428c91857618b2647c06708f1323620c86729913039406e8d3e990f12541d24c8587060dfc70f4c7f889a3d6a63dc77f0fa131de0458251019531ce05a82fa98db016c80f4c6b80aa14c40e54c6780aa00ca632c4d305f9318e16a859f012e08ca62cc41118b1317e7d6872c98bb3d2c3334c5b83aa3ac25f5c5090a450436343865c820f043400d8106908f2fac38d884698b30cac1b64c578dc2055a629c7870f39313e13d85d50a4d31362ca865c86af18c43e7434d869a007c1ab4c478d061972622c75d0fa1310e25d84f0978316245e04c418eae1e1429085d308b10b4616e82d0987b046461cc61d08f530d630e82aa985f1a342834c2b84d60b7c1444c278f9e1e7c2c14c258e2e308e7d690a6983f187408c82aa983b175c13c4c198c3a046423a4c179f52188260ac4bb0939304e3b58c118eb2116a607c251060130363dc862098171eec22d85c90c41301e28a85130065300e22784a6908f0204041884697ff16d40654bfda18e0c2a5fcc6150ced2fbe3cf87ce97d701fc36f808102a92fa638986d697c718dc3e4826d0e260b4a5efc4dd0ced211e4238bd784da0b4a5e7c1a304092f06042808317812f2e85e8620978f020403f81549783142c2c14bbb889a127a5dcc25120352ec60439144975b196432d83e6975712c42554ba7809e02725d2c3b707760c940ca4ba3974a05745d14ba5974a37e40b28e56974b058c0af81671bf92d560728b54974705840af8e1c8d531af43544ba18bfa072a5cec04301392e6626d844f09492e5e0b880f702952e4e2cf83ee9723185433a4b8f80923daa5c5c44f095e13342524b8981e22e1e0b4814a9703034c01f83c901292de60a5814d01fe12925bacb7507f2100c79a4b759e760fdc79b4b73818a062a5b6c4d30a0d0a76148829d065b0cbc19685f896d312cc1f34b678ee613225b2c40b06d92d8e2d9867296c30e1c1b64b5f8c2a19fc269867696bb0e0c03786a70ea610aa5acc179023d169e03185a682231bc4822811096af03242244b5589fe06425a9c6810ce9107e0bd841e839b0c6c1ad41138226073477546c382ee018c36141cd8226073476f4b29864e0d4a20fc2591efd073608981cd1c990a5e79f84071e79044e089841f1d5a2ca467d8dc5027230dc61c81ed1cee014414b46b985ae13f2330c26d0599107e20f81130cc22ca435c4661883e044c0e68b290cc12d2e34f8b3d8d7a08c220fce35083e3a9a58ec2771fba1cac18445c1881611222dfc5c10b7e1972115c22b0452197236ac7130f911a4659e82fa839b107c08986d503de066c11d8b4b0d6e0734188869102722c7415d81ff198e09fc378866382ba03a43314b4b9ba22ca465d469184221a445048ca48dab1b540e686b71ba11b5606e816d06221b5409c818a8dab07bc36a813b19752d2620c832306d92d162ec86fe9683011c81c4b3f85fa0bec30a8b3d84b219ca59cc31b06b92cc630a8672846305740749080845b08c432c822c8cdf0964337830096470c8c1c3835292ef013406e822901351f6629883528d9f1d9c24c42978f7a2c8c081852d01ea17e414b862905811ad61918352883f08ec08986cf1ab2084406886b519d23adc20f81391b59107e1888d59006e01640b680831b5a2c7470582bb02ba09fc768812316621afc7c886ab0d4a1bd404a806f083e062c0728ece8dfb18fc194c73106150c9e19483270bf11bce0b087808d9f1b3c75b46e58cf63dc2367c11302da300c6008dad02721b3a36ac31101ba05b40c542e784b20abe33f861509a619ca101c287026b1c2c37f4113822604d41578e451db63bc40cd8dc5048a0b2413f815f04061bcc87382e7060e1adc0e68cfb027207b473b90d90c22014459190e28d6f0384282c137008a40e2157c135055e07ac0f78e6d1dbe282467944c781ca112208bc6e51f22045a157c135055e044c13f84c70a0a07ac0f78e2f1c9a28246674505833608f428286f321ce07ac0f786b71a1e3a3402386fc8d6f07bc0f58b39060e3e0466c81cd197603bc7c144c7826a0abc089827f054e1adc7298dfb098e1ae60f78cce8d6f066c11e85050de241140f786b90d6e343a35cc1ef03d6057c35c8493198d1ae650486b91c09141610181ff059208446b542af826a044c157850519f609fc7788e4503da39dc0268eeb186e01cc3ec816b02661b3c36a47d982be3b6c16482450336080c378904509263842282c2af026a141433046cf80961b3a369c61d0561141609a82af0226141413f80730da605ac0f581ef19b2073459f804d02661b3a369c19b047a07bc6678cc70592057c07482030de2198e8228116855f010c0898f790dfa0a9e15385eb055d04d6089827f1c6a3b047538ead059209140af81351ab236b410882010de2411475b86b519d2124c70580ef1f0607c4731449381d2045a09acec11d4e3ab4089827f026a33a471a84931c161b4c71a84931c1605ac0af82c901ba09140c58663060e0e8e37990e705cd04d67608ead026a0e8a373c07f0dcd19ae318866a8fab019c7c6401387fa004a239c47308e91f4e1958f8e8f9b020c86a442981ae10a2140c24905011f2e318906a8f8b18c47a647bd80a23e7a317c0610c5d0e76030839c85d301fc17447b38c6e41ea3d6c637179500160028b928f57) (ReplayFast.packedGroup 6 0x382c6a648178eba1162409c5931031055640b809302a91f2e25b87ca8fef1f94092847f0fee1d7431b8087004e0064085845b0b92188469a821d0f711fde31b87c10fa23d1c73647ed811a021c01580190112353472683c50782392c7278441069d049609288130fda394c71587e58fca1fda6bac5971ae93cee30290be8fcb09bc30287e490031ee431147e59e6e121c23f87e5030e200279bc2791e031c243e18620900f162c4034edb9f5a09e2756c5a10ce93a360438019011600a40e582349cd3148c72cc7890e09394e3f687fb1c570b54714c08701163da23f6c12510261fb44088e291f861ee43d1863310990c8630c83209c5316344264be788022f9a62bcc570c7d382e0fd863710463bc430284af0962382c445859317951fb6144812510261fb470ec187058133be0f681eb19dd1fb618880bb005207847148e1d0fd938a631b8e6d036e389e7c390a28fdb083400c8029038a022c0db87ec9c3b07ec0db88230c0a382c3108e159d5a1ee26ffc1fb0da935d6046808708760fb26a5c08d0112133c254483f810e022c0448147012620fc6a5820f1a9135be23f8c0b8fa21ebc3ae8c0a9033163444547ed9cd237fc1418e588fd312047dc412585720494408826d04f21c1c36f80b9015e02340c68153028e1b365c58818824b009c15c8019020602ec01481e1015e40e414487ed0fd209ac13c87070d9a0c440928d6f1ae607bc6bb4d6f9c3a048c1418db0824b049465a828319591fb601382b90032040c05780b91c2a063414480bb0052078415c87ed015e006481c8d6f06222d7a6b7c289017602e40458089060a35d46b78d7a9aeb022470e82831aea3c0270eccb5024637726bac1471b0135be6ba82c91add1fb613780890fda09e40a386ff1ade36043898283059d385615c8e53017202bc6fec4af0319204e1448853104e204c0a388a304de023404482790dfe3d2c771844f119e12b41728e1c8b070e7c2c14df588b6351e13c88718e121d7a41fc087011602246a38e29042238aa409c83f102606dc3d9483f9026209c05d8029011221c40f081b7107d21c6106801900520712409c82701760064014880905aa204c17288cf03c221c40e5859d1c2a3daa438c0870116022411a859d117a06f441fce27050637d2409c2d5010e022c3d981b5037a08d42ce88bc851302ec05c8087004e022c08f883f0512204c4388edb060a3b8c6fe82b91146051c3d981b5036e08b44044dfd90e202ec05c883f0512204c76d83050d023b8c30a8dfb104e228c1378147059e1c6c3b68dfd0b92182c24d88c3096e16b43394dfd907e204c14480b910e237ec413826f01763b6c1828ee31bfa228a724c6810ced21c64098289107e009c05c811f01760bec43881331b8a09bc05c80af011a392438e82cf028e3a344514e4981121f8479b88a3028e392279bc08d0112113c77184ad119e387625b87a89b8b1a0c6b54871804e02e408f80af104e04cc6e24813907e02e405782d910e20a2441f88130d0e1a0479d4813907e02e4013811f0512204c70e814705b23cdc41382e5119e18547aa86748dab18dc36a82d29ed70b540438019011600a47ce8ba104693d562d0882704de021c0458b271186231c2868f5510120b547b4c59904653d562c681fb05a615fc7a6c79f0e313d0e0fd88c69027009c05c811f1ca63b8c32688131e6e3cee41382e5119d3cde15c8d6a9c3b228c40c8e1d05b635ac15c885e9bb31f3c3c48520851302e40138dd905120b6408f8f37026607f279bc83f01720a2416c80af10e3204c5af819090531e7c2bf481390e220a416e881290e30b6c17288709e6b208c17288ca9e03229c172881897df2fbc2bf4e158cb6195c043808b04650a2605c80bb107e3b6c1828e1505113bc60a3889c851309b4771810f0c6e1e8c31f870d0e3a0b3c0a3828910313b8e04680891dbf113c26e84ac9d8318dc3d14e15907e37640878e151d813b6e39080270e4a372a144c6050511354e31b8d529d83196c32b8087011639b411987f69d5b3f748514e8d971606426fec10f1d19376605c80271ca620fc08f810f0e423b0440c826f1bb237f416c81871c2218147564dfd8172009c7298819023e3b6c17288a716be37f444a4edb830e38446ee4dd9907e20640878dd910bd3b3e05c80af03211c3e38787dc9d831c8441f80270e4a3b026fec0270e4a37f234dc69b05113b0604481471b093ab614486210d371a6c3e14e8d828e0b3c38787169cdb16344114e6384da3ef272bc4bb0935387616d8e1c9ca702340448e1f889e12aa70ec85f05ca1a044534e19806e01bc86b82e89c2b18141378279026a0a22708c47f1129382e23f88ae9bb3181413782db1f9535ae307862c982330443d7483f9bb235ac05c8027023e37ec42981870e4220fc6fec47f1ba937ee30786870c5937e62c790be9bb3009c05c8133023d3716307862d0d0a06426b5c82f102202e405d82fb015e1c840c88b5f10b60b7c6e54d59849e06a40f1421d9fba1e8c10e827c9aa716340fd87c90e260b320d8c1af036217e2687c083047642a267dc1a103c52d861918b6099e70ed41dd8ce98962300a66cc0d501ae39e2667c1730295331e3038668994b05b40654ca19e160dfc78a47d78fae1eda647c063191d327e2858526965301545944c9987820efc69c4c958586))))) (q (q (q (ReplayFast.packedGroup 6 0x1a3418a865c9b8716440df8dc184fa14a672c85289b431f5c7f442ff80ce018c17f4cc1a0e63eea27acf01214d0816805820487bf172c13c424b9fba3eea102c20500c2019c65c80651b410816125837b06ea0dbc27a8cc107be01843e3820499830dd41bc8de3198239f46cd4cc180ca07b46d744f584960dec1bc8df109fe37ba125c24b00c233046e084f500c20194656806700c616f46618537115618642ab85f308ed370603084ff09eb32fc1bb8cbc84970184275824b08fa13d465f477d8e7a416c7c8905f0012420227ac4eb09e91b2e28585890a4513d61258ff5103611f403084f50efa1eec36581291b8204e46854dc19e921fca62ec5f30bce11da3ecc4a312f5092e3ec824b027231726dacfdd04f91f663ec806500ce36866d581ef1b851f667fa837b1fe20dbc1ba83df040a378c0328daf0fb207b46cd43df804a005c2fe83531705081606180b1089216f410280651b5207bc6e0420587a60f841ef85bf040a20160f78dc8840b02fc05880651b4634bc10282d5032108160328db51b5a030401182051b4208442bc880484973fd41b780c3018202c40338065004611f475d8f0f1e2a0dd422485bd1e160ef478c83d3080a092c29b8f13063e38b42bc820b1dc1403e1ba8f088fb3009400b87d8a017008400b810a9feb019c0308ff5201634141c18f0e9cfb14c473e500ba016048462e4c4d8bfa3132805d00b1fea403c1c180671bd140563008666a01f402c1c1881b02723ff43f9500b88fa3fd403080671a391aee35d8360a0130b747f04ff586e20de41bb80611fea345a800c31f07493ffe0ae90209feb009400b836f06a614c41bc837700ca01846768ff519b93ff631387c10efe13c27fac1eb19fd3fc606180bf00c218e431d84e912a53fae83787b89f9b06f48514fcba1a2189a7e1cf8f1a093efe38190a69bbf0de41bf8dde9f5332e41b88cb69f1f0de41bf8f049f071a7c815835a9eff072c7b9c59d0cb93aae0f68e6183de39ea58ec26b1639397e2af887c90c706f443148779cc207c4755481b9ee6323c7bf82b71f1e183c033806308ee183c7b88f830aca157c72f881b10ee22aa72fc60f1ee215ac2af8f830aca11f440a887d10ef137422580170046072c2b58065004a005c1a9887708fa22a40de833d1cbd21de305887b10ee09ac0de85090c6a3e8e5a282769f073e8c2af847d1f053e8e2af856b1de13e7e0f581ed19fd3e6e72c82769f1f01940308017004615940e58f8f1d5f33b473281f11d5d3e3e00b80230aca072c7c781ed1f353e3e0308cdd03de3e3a7b8c0c3017e019c0318f7109d13e6e032806119da005c011856519fe072c0f58cdc9f1f005c0118565039639ea7bfcf7f017e02c40c94f8d80ca018c6b9806500c2048c6564f83903607544554f7f9ee60ae462e4f73991e030c05f806700c635ac33d84e90c1e3dc62278476822f045c0eb4f6d8042005c0844c5d817e02c40c6477998ba1de27b5c7310fc13da67ee82789eab06dc0de88029e8721c48534f3583de07b47384ef1902a075443e4e7d802e008c0e54e6d8d4a1cf41bc835b000e01ba735c31b06e60d6a3a2c04301b601d239ac7350e89394e20c836c9c9f153c67d4b638cfa2d8a726c3250765392e30b86749c9303d40854e2d874e16a43ba8746892705742494e0b81ba026a701c451066617e26ffc4a31ecd37d612181d6973312c41d78b988e4f036c03b46f783fe1bdc39385a89b732ff43134d758616116c3ac872c8863141c64784309ab7105419983b49a9b04fc1cd84a89a972e947be4c7b8f321bfa627c06503c600a40654be78b5a184c3394b278c3a17e2465c68d1f35221e0228ff88a4f174c2eb85271cb209e2421c75b0ebe1e243848c4e90230cf4404c50b0a411fee30e84748fef17242e58df48fdb185c1788e488fcb05b463b47e38c3a11c20cfc01b033d1b3616f830a873b3a9475b85791d7d074e715812482ab12dc2794125824a05543fd8811051202ec0578087003200a40f086cd03a60754424839d0ab2210c0e481b919aa35440678e03011238b40468e8310921f8c40880bb017201f41418e7d060a057432f85ad17ce3a2a366c7fb010e022c7528d5704223aa20aac1250d9a1a346b586cd02aa049440487cb1122024c7a180870116356a366c1550fda1b3440487f7024a023404385970fca0fb425888a3028e221c46347e588721f9245ac2d9115f184c593481d85b219d23f2c809017600a446381fb03c2022c3f285591186075475247e5910620240158019011600a445e83530fc9206610b8d5a8d9b04940aa87ed0d9a159c44888090056006401488bd06aa072419f81b91cfd1b3644888b3017a02bc01580190d9a220a00ac31f00291fde0aa88270fdb04946fd47e583920cf40dc8e6a8dab31ec27846cd88920d3c21083391e11055604687e50fee1b5440e86cd1cda18dc0a3863f0dc205543e5c4b31ae91b563f287f7024a1f2c0fd80270032022c36a8db9030e041236ac26f0b1a07ec36a81471aa60b9445a8ee311291f2e3fb88af0fca04943f6808d010e02246ba888b0b26024c6a68ef11a9612a44658f350f951fb609287e50fda09bc6a982d903f91fb63f287f7024a206425984af11163bc43f64819903212c444a8147115e221e137858d1bfd206609288870126021c04580891ab6) (ReplayFast.packedGroup 6 0x12042428a94a3d3273423e89ac8613098418451e78906269248ac91508fa23f23f5c2050fd5276630086050c0627628f2c2d90ced478e31a863315cd45368a683eea05317f42ca9028a3c30c941da51df9f8209e28eec5c9093d307660e849aa3b7476c2c5858d12b5476e4bc8593159147660db8276a3af18c431a8ae8a3ab06dc8cc51d38e560c328e8d1c702b1473e10b827ca39b0c941dc51cb981617142e88f36a3933d4c7f44f9b8b963e6a8e3c6db0dc23eb431f85d104f1471630d85190bf1470e0368128a38317cc2f481dd0aad3b6e3d785cb1db52b1e3008603158d46fe3028cc0a06f165481b50f98b2a0edc20490f8a37b16648304fdb9fb6188a3cdd1950f3646d28ddc5910f45205e40b878aa3733e244044f458e123d128d9c40923651e1e3c3872ca36f01541a951b58b46181c33351b388760eda8d8c47f138d469625991a4a35f351c23051ad8e0a1e245f551ab84d6182c2ec4f538f723f7413b85d51ea546a622787e2a2b7456c7a351a7836e09f28d2c43b0a0d468e30c836708e14686135919fa33e1c1413b519f8a161e24291519d883a466e2d085c2a33309ac13b51978f9e1e7c8ca49578b12255a55ec589157940de018801f206d465628685a30af9464e19f8520957b0cfc28586330f5e1e1c2904959957a16442c78958957b25bc2c98abc92af16342c58956a06f0ccc1929036a32314cc2b3834ea31f081440a518d809a02728c5c4410a0d46263c5878d0e121d748c1827aa30f11fc8924c39889e30e28c2c2df223d45a619f9168a307175c22f51818b16162455a517f8b16162455f517d8c06188a8bdc7f7229d45e60da8276a2ef45cc1da5175827e300a8b9c409082a170a8b8c1bd17d537e631886011bf145be20483b4a2db023c11b45cf8e0e1c243ae863f0b9e117a8b5c6170ced45a631f87d10e121d7488551258fee44928b3c421079d4596195841107690ca619487e0900311344005163837a4586319915f8a1616248aecf890a45456e1358feaa2b309642e151578b7a19ca8aad09d22a72fa45e3508da11a11e28a5c63922954546853827904d626228a7d1150c4145361dd842f07e1305e60b84f0a29718542fc410d85aa04328a4c79d0f0e20225fcc67d17f1451e33d90b6a28b08144425141840a220242ec20510b944fe16f90eca27b081443f504d805e413289dc451006544e608c8478a26f182416f8668a2670ccc1dd51318d0219ca883c6190aad2006319850d0c06441c400512f8c1e11c2896c6371cc5439e20a8253041600c41dd47dda1ce1f72895c47f09062a4a5a2c26b168a3eea894c5f30bce11c2893cfc10cd1401e0b89006a24b18843dc90939fba1d5c84951238bae116a890c77f09ed447e3818fbaa23b18c486f43df8f461ebc3dc8fad07be188a622cc4508bd446e37f8276a22f06f488acdb50f71436e86d8fe8a22718545b1510f88a617e2886d0c508bd442e60e845ea21317cc08d8100a203440457d51059f76440e62f830ca20312ec5734ca19942342a87fc58914b9311e2fd8c46a1fb007c0e550fb885e43e620a9060a1ef0d9c838410d8bf6043287ac051046d1a665eb869921451f5e3eb8620a1e714342d18584a1df03040194f0184d63c047a350ed97fa3d1a873c7bb1fd143963d790e39f5a3eea86fc7a32185436623e847f1539435e23e847f154943563008f52a19b1184862c87104f942e605a80b3041600b40a550b78c1a19da858c0f1021542b60b48190a12b28742d18a22984f18cc2c48c26a127307422d4c278a16309a83fc79f2125415631886011795414e15e8c549c5b10047164e6d81ae39b280bc44f1831004e06b8012973b16245ce4dfd82d237f264fc03d202d20462c488108f9b09143e641ab835641fa5e1c3f520a92efe0ba90528fb305d43ec4bbd8b12327a5dbc2df0f512d560b78b548c5f036c31742e9819e0ba25d9c0810c7602145df8fa1177a020c5db90dd176644a45e185ed0bca4252844c681211142a63428d6a900f164c4034be78cfa2f9a393c0430e4d428615c8dfa9a0319ec680509d8102020c5eb50998836094c06550958a6e155c42350938c6e1f3a848c1a103c142363f18720a1130bc472541b9837216445f55087805a006c0e54b538c2a2d4a841c01b005e0d4a83fc28f03c941f60d081e4a0f717dc1564c958622325283cc0df014137d60cd8df4a0e3185422784dd08e141b626e8c02a0d719fc33b506980a2042a5cec33f193d04b606d8b9c820b0114077812d0209072629881a3039124960368924a0cf034c1fd86e6a0c714640194fd98c023f62830c68b0b85415618e83bf074940762a38e5290ef21dc0f7901ca0a7104c25184e8a0a303dc8484dfd9bfa25ea826c01f0205412e0bb8302a087013c04d504186fa0f2406983f71cd6416c3a8848108492e0618d83f717021ab482d835a80eb01241ca8074a07f0634465818a8a43163c29047ef8fde11fc40d87f29fb33f643335037838a14ca817d0d321e2343a814c67d0cb9409e2f485f7056140960909023817e02c40c5502182ca420280fc2dd1b4116fe1f185bea03b07b473a501b817e00840a550198b1a2f2a80bc21701293fd62618ff18eee1b1a7efc7c30c4d3c16384827c9a0b3f7c68283811e093f7e1bd83731a05081610284b7191d3c067ef82789cfb)) (q (ReplayFast.packedGroup 6 0x2b22967c54f16c14b362018e6aa597022c12780caa5930ff418f835aa58f03dc3ec52c582d604cc0c6431386260c3c32e52c381be10241eb809d003e0eca960c5991f39116616c8458a57f1a9403752bd8dbe054a95dcbb71ed649b295bc2bd1e05402e16d8dd784da0b3a60bc26f050d233664784b70bfe20f4466847f182d369e090818c919b402c307861d0c2a18644608825119a030405f806700ca213c18290a705ca1bfc6d38dd71e9614dc66348b18c2a019c03188ab889e137423d48798c6e09b42ec483d907a22c4102856b10f122a613782db050d20f610288790ace22a495b88ab0c06188c3dc8fdd1f9a20f295ccedb036a07e411752b7840a158443c52b58bee11da959c3b70b2e46cc5d2522f8aa6495a736c3f71cd92dd625b8b74a42316249174edb8b123b6a814c639205120262c48808993f034464f50b78cf642da887c4af221d39be3188e6e8d0b18443429210a0773e84039477d80b640ea1f5c05b0ef90fa61f5865707d1474e1bf803b00dd3ffe0408ffea39f086c8e75103a206429a10dc63d043608748e951cf8f461ebc3958fad239e0c3285bc60d0ce6096485b51138c2616e433a509f8cb2170a835c0e5213d208e7f188219f5e429a173c4d30c2a0b9c33f8823104219cc6bad06b16c609640b680cb17ff039428348df8b662ffa173c4fb16be444c959899b05ce208c410816d0196061446f8d75090e12144ed856b135535d616c84af138211346ba42e785ce2d7a959c823104206249578b5e875f0ebc25252b189ae2d8a7d8c44d08b63ec47f152af85ea0bcc065520ba41649b2956c4bb0f514aae0248ff8a553021c04683eea54f31645b283e6a54b046c23b927108e9498692d9260a547046460c92a18bee30d294fc26d05ba1c0a368c5e90bd60402331c6630da14a7651f85a3148143be05d90eea537187423b52998bea179c1555297889a117a8f4c4090891479e8f391e8a52b16c4105529384e625ea937d26f14e94a461db80729ac314546b051fd8c3a47f2947d2510b854a360998478a51707ec5f1512785ba449c851527b840a11fc43c421f83f6087a887c4cd18053b86301907298f707ec9338c7b0afd01e645280790f693b76136928a9cdf18dc3198a329ccf18648874d618b2a49ea40cced91032399a6aecee11dda08446b44d559aaa3b746b082131cf535566aa820f042e35726aacd55042239ba945c2dd059d4a2615486d305892c9e2278b26a50f0eac2545285a06e0ed2161c2c31e054806059920080f3403403c821110ad4a0e0d1820882e305c407b811ea50305cc4bd4d1f9da2347c0f78ef8a4ff11fc24189f6a4fb0ee428983250a6549ee00e803123212dd61ff8b74a26b44d40395279883211e28f3d1e7091249a2381c70304ed49de7b88c8ea4eb04647f38c3504aa078a939c2590b7549c620b836c98571824615526f946a0b6c4ef526d85ba0c2a935d173076d49a64d2847f13591a6e300869b1fa5490e30d925b0bf1425692190949e6b0b744c04cf599ea335479a8e5c83e706dc0f95267836e428a932c17b08f1498e05a80b30601498630e910ea4bf11fc4a4525b84e2496a91bc065018248da92ec94f08fa25a2928c0b5016e16ea67ad25119e9496e1398032a4b31034224525784ae078a92ac6670cda181c51682dd14dd42564f782e51339287e84a8a1ea4a728c42d18a2c879f162c1e7525183e207ac670524f8c3a114c13985f8a48b288423e89fe95ff491457f524d8232306423c845106d93f9e30e8fe6a497046415352498c3a17dc1545247a48e290c23e8a62a48f120c23f8a3a95ff2aa423e8afea48b120c23f8a9699eb3aa479a8cf4a4870b7c16e898ea483296425d8a62a47f03cc07a85f8a47b05b4180523b88a20cd24c3c26d04d6261a91cc4df094d385670a8fe8a46f018c05f8301054d48d63ee9014875b3df45d283ad1f09234e241848711a548ce241848711f52d6623b8b5908e147260df91c88ffb08143fe5231816a02cc181522f8a1615f2831c33f20c548b62698be696db19fc5b651fba3f61f22194c2df065244da915d08f0e9d418e19e8a7e887b0cfc19e8a76885b10f421680ca8d3b12dc34e4f9b9f36148a28bc51720c548a62eb849a8faf18043eb522787361262912c26b0c121e9a911c59707e148862c8858912f1487e06c8426a43b19f433b521b8cfa19d290cc67d1c9545268a48edaa05f08ec8174fb78cfa3eda90bc33d15011b3e36787829f4709ac7d146e3811a1b8a90ac5c90935448e24087af1f7a1d6489147798ef213c2909cbb71f82466276dc50b0afd19ae76d866aa34306f48d05211856e18b28dcc6332371483e905830aa41b18d43198ada90531f3c2858828a417317c13c520984fa481e7ee86c8a40b075429d4f8989ca0d9423c495981c201ea4abc95712b12e763198f891739480e23a8477082e13a2900c0c7089147fe20983b6a3fb11442fc51fb8ece126a6a3cd470fd147e63188633162147de3d187db0cd947d620983b4a3e7121c89251f18566307a3adc49b08b312dc33b43cf889a0e7c23e8339084211641e787490eb513be2778620a3df113424d46d382321b4a8ebc01d00620d3a72bc63323ad259e2268e5692ab259c2c5858d12a9259e55b859312cd47ae2e88276922b47ac48a51ed88fe120c24388f8a3d7) (ReplayFast.packedGroup 6 0x4e1c20e8d3d1bd60fd4212435d86ba47b6697905d8e8234ca1aec03b063610141b9853506ba1cfc353905b00be34cc06a81f100de34b464b9049053234dc96d91ed243e34c2124c37120b9003e124800ea70f035c735538586e20732035ce6b00d64e0e69781ef1a654dfe0d8820aa0a30354735c77519451df68258d3686bf153c0f1406b8eea328c82880c5194601ac67d938080d701ac0b58d2880d715246a2854f1a761014651806b018a07840d08d2d26fe328a035cd3b1a8a14d40ad827f022a1b1c39f835f06c201ac00680110efa09341238e6b1a6d49960bb9264a70334b49bfc1f11a6541460b58c969cd741446984d0f87ee1d4482d8e6a8eeb343c69d87751a65343e1c78d0ea10b0cb41b64d0f81c2343a08bc259203a106401580ca801f058c02d82830012417c82c9085001e075a004c0090016045a9becaa508fa2bea9bdc38b1a7d4b9e0a58d2aa43f020c122905e98cf0c9c63351f5847208ec11e82411a6234bc9738d448f4b03840f88ca28eeb1dd46978d35141207ac69647758f4a351412b854903c600743ba47a59a661e94070903901c201d469c8405003e01ec6a0836f072e39ac69f905b01b21d44213842b077a37ac27691f51a85343e03d87a5827634d23b2c765091d1dd67bc8d348813102469781a101b21e9482d8775080a017c90f85351ab233ec69882551a1e34dc0b18d2903ca4ca614c8d34a43f0de4202835e8def091c37b433188260cc2828d2db20970a4c69a474183d634b4204c1ef1946282469a43d987a6102218cd0511a690a961fb82a50f4a1d0482d874d06ba487c18c9328854b104c046806502b6090406c83f70b56197c1ec835d20b61d4490f842b077a13ac8fa8bbf005e34ac0af815d1a6e34a412a82a50196412c0c1811e87b3056c5a78b4d06320c6c8fa8f851a7212c41ec84a31a56057c0ae8d371a52095418982a5060548c60f88d2ca3db1c9409980f71a5605840af8d431a6e0c4464a923109a6063a797cc251bad19be337841f0a0d34861c3901c871b19f406588df071a2d8a68bcd211a2e0de47974d2186e20dd46904a158c66285248ad1ed12294d869b0855304ae10649b782f90b754de64f893779f62296a9bac9d514da0b6c5145373a6e2266417289e8a6e30b7c16e898888d3118c23481aca6df154c7cd526fa12a49ba532ca6508fe29d29b6c44f08e94dae1fc8b5c8fbf235c3ef4c35a4b630d29b4c11d0ff54d9e33e9300942b18d431b8a14993332646f14deba6ce37ac1e28d3ea6cf0f241df8d3ca6cb120457d53618aa6095c20c93610cfa16ea9b1c3f5013d4d8612b855308324c042dd535f803e0db29aec6bf20ca1f3270cc0cf1c314d6e18e935aa633013c2fe9318a6b70efc96a857926b31d3c84783a6a6af014c0855319864a4c625eed2d517b94d56025810aa5ab0efc96a53538242041a829c5fb20a52d7606b8b5ca6a304e458b534f8bf60af4597534d858a30d29a5cc6d07d64d26008835aa68f140c2634c13889a304c24c534581fa052a79ac2df1e694d0e2c78946a683012403b5183a3063ef27d1c6051f4522e62c7858b117120ee31a863710753dae7b58bb6a67f12c425452878c7602f405c808d01124a1a905c2130422363a85dc2f116bd224e136920a802b0ff400a485ba0b64b2241fd0bb2145202e42d88a7112620fc405533d889e12b299dc1bd222a3fa299cc031005e09d2623c599188d4cde319858b0f4546862c491a0a5bf00bc22a8bab25be1292391c6390e452cc626e8b30a66b1954328808b010e08cc092533382da30d2998d2730b854cbe2c78f52a65b035c06a8c3aa65711ac1cc5329877a47d2993c60520e64662992c2570b854c8e0de81b712c94c862ea8276a63f06f43d9531d8b46248a620c591188131be1c0838318dd4c6e04b8236a6330f6c1aa531787c22e9a6ecc5091bb14c5606b91d2a37316248dc42fb81760bea989c4e516c5491693f9244a62317ec2fe925d037e436686c8af0a61f4364547530d85ca27fa985c36b08f1186e30d82b085a709b40fd82d2a61306f470a52058c1648120f9d0bb03e54c1e135860b03aa476429d878f0dfd1f6607887d886630cc425083ba903b168440e4c41837e3d4a606cc411819336e66d837b1d254c160a387b2a60706f47a94ef786fe3bda930d26100654c0630a84e70ced305e0ea8c16a5ff016406a823b0de94726300859123914bf60be82f11c96060c46f52fb8c3a046423b52f98976405239ac6570cb608ca1a0c31d074e1cd41a052f7a26a0c9403946cf889a142c19f8521073e1b3a97ac2e504de0b32979c11902792da621d8b68a5e3094c10548a98c160754454521589763d2c3b392150ccd4bbe34092af0ced3dae7b586cca5db06f40db892ea5d700e403752e9805a040a973c1a90d1d4b962a185f88f633d943d852e3806e01ba204c40923c14b8613782cea5bf05d40a5466b8c6219aa96ec083010235227aec1791eb94b6e0d4824f03c14b660228108a5af0c948fa46ef8b321bba7cdc25703cd3d4e7a985c71f353d4e7a98622a5ab0fd421343338be6129c255833323e94b4e2fb85eb08e9235e243847f11ad1f7e4b4848111b50e8e3ca87de858f114c23b419d858e06741d190d2a573142c3c4879f2572148a968c1b5046d1c3e304870f0f5145fe8bf8b050b1e))) (q (q (ReplayFast.packedGroup 6 0x12c04e47758c2a486a3a0c4bb0ef11b8e558859312c515560de855504f91b460238ff88d7718dc5e5469582f622ba2d5c1bd04da41d22d4c5970d12110a2a1c589105110262d485430c062b4445785a90c062b4434a85ab0b0e18142d489bb0a860be417b8895107a10242ff858f155619f47d9838c8d2b16a43018ad1260616ae2ac8ace8b53150c20482ae8aab3964292455388a20da423b454d80a2011c09e44098812150e300860315ca2ba42ac860115be16242e581bd233d10262d684088943167c11682370cb6439c1f6442787e20fb419283ba8813180c568840915c1104e05b8b5f05f2134c3f68f890232062a204c6030c0a26fc26987ed14aa19fc5098b5f05f2096416c85cb0b66354c4b08409150e120c6dc44098b32226444d84310ace196c56c8bb125a245821aec64b0cb20c5a197cdd51af2048c6594319920211fc48442a99a4a349c3328d10854b345c1bf8d1c853709ac79b428f9e861182140c59d0a65093e7e087a8849b3e1c8ea42498bea179c1544247919a49da0f0c3f902ce1e020edc259194903ee1ed91cc80d703c44bd4013922a3752001c00323ea34ca001c00323da004c644806b1a761dd465183f907f6350c6a285530aa901ae00983f71911000e001905d1a5e412c3ba8ca31ff64e02001cd3300061dd465181f103de01ac69681a11a5d01ae00980b50eea328c0f781e11a5d000e69b81db1a5e03ec0408d2b000601ac0a540fb81f634a40b18013019a02d43ba8ca300b2417c82d8249048e34cc69c81f11a5a393c67d8d3b0a6a1a3a124cc890025091e00980b1015e000c5a78b4d1a6634d4147829b048e1e9469642478342319a0edc01301f634a469b80cd000601ac14092e681f734cc07d800300d6076c994811e83b704646998013016a1dd465190912461004e699801301f506ae3389272802734cc828877519460164009823904ae093c12a8d451a6234dc04181ab1a7e0fec0ed8d3b06f207c469681a10812091c29a85ab0b5219942bc8d431a7a31ac15282491a71091e3ba8ca31a664144009823904ae35141278d31035634fc0ed8d3b03e234b41fd8083084e34d20edc1db035634fc009824f1a62095c6a280c91a6641443ba8ca3259e153c69c8c590d2a34f20edcd33002608e41278d31035634fc041824d1a76091c0ed424d8eea328c2a783190aaa350a0edc77503560d641cc41ab8026095c6a28d330eea328c0d581f11a5a34d41c583911a76350469c835d049906ae6998b4f169a076c69d854f16ca0cbc209907d23fa06ac69a44138eea48c465142478eea328c0f88d2d034231aa0edc7751946076c00982571a8a34cc0f88d2d049a34d20edc01304ae351469981db0eea328c0f88d2d1a6a31ac69c835d1a81004e0328d3320a21dd4651805900d6004c69f90471a7a02141238d3b07fa0c7c0f885bd1a5a34d46a28cfb2092424414c82410a6a34dc69481630d75091e0098d3f00ca01ac20580cb0056153c1c58b64802734cc3ba8ca300d62d3c5a682471a760fdc36885350a9215342a18d45048207c46968d350812412484882990b5634dc1478d290cca17e40b18d43002634f420984a10dc51b466998775194633ec91842478a9e091c2a7806b0832313a34ac40106fe4d6a18cc3871a7235041b7877519460c6434a41ad835a078a347c3f706e22ce2123c24706bd155620b8b4f169a34cc23584691a52325c82c869f0d7a07940f1827f04aa04540b18d36849b10141209051049a34c404180fb084f35041bd904920fa34dc14c8d29192e058c9a5424d9ab203ea073c3231a4102ae23481e2800700bc0018d3b015634ac07383f308060ff46a18d3d09460eea07dc7411a5d039e8f680e7015634ac07f80fd0d1d039e0738d3320a203ec69482551a6e058c1278d3101064012073c0ab1a5603fc017801b0042009c0168b4f169a07840f18543248502ae07d813f0da20b1c001ce6b0006153c9c14003805e47141b6937b005e47141b6836f01f634a420e9387049a350c2aa8ca3192e000c055815d1a560e1c69c91d30d4e1d4c21383bd1bfe37aa001c02f01f615546518c97270e34a4073908100063e441fd86a51a8a474c6908d388aab00bc8e28554849b4e1c07d8d2902ca0fe47358003805e47141b6836f01f634a412680e7243e42046368f9100064afa90fc0fb192d471607d8d29049a039c1f984170822102c6a18d3d1a7e0594042938718da1dd464b8ca2a0b341448e992cf1a71401612680e7005a416413f81e48efb095c2a981e904fe124a07dcd330e8234bc69a80f901f600b414c868f03c915561c7836c8aa315442aa85f88d1f2d345a7861925c909368028239005a0784802868f1a8a09343be468fa00a08e4016868ea00b34bc1218d31047200b4105431982ca05840b38d291a5634dc80281210631401601d84ed26d51a5602c84ed07f24e1c3c0874d0852487c1de8f67092202b2123cb4f169a11a46a18d4109da35140d48d31048e020c1fd93870062007434a836d259e0dbc1c78d39194601648e28fa1089e06b42378d29192e059480291d2a38b0fec20e8d3d1bd6487c2bc831d26b11a566a28d31048e020c9c380b708220d9469e85790d2a01dc651469589da0fec02c838315260abc5c58aa7151210ac2608694a38309c48e091c4a7130fec126905ea43f) (ReplayFast.packedGroup 6 0x4641908ac720b2402423f8a46a013188c3db8f4b20122ae282cc47f14093e5e80f9187148e28143eb8ab88ae315c40ff4a4f89be29cc26682d50c9e196421c85c30ac2298432d9251149d137e53984110c3a113c32d82d50c9e19647cb811908ee137c70f8c590a8e2d542e144df89be136c30e844f0caa191c9a2832d0fa93e5e16a8a73099a063a7a3c2a514f930ae06886e69807187c2b64ab9a30e2ae2199c65b0cb20ccc29945518caa191c2a882b094e71044227865b18062e5c3fd4a618cb62efa527c44f215a48e40c849b99a763f4a410c82102a51f4e87f8a608e3b461c51a441185220b5432d8bbf0e3a26e42088a4f0fa646148c847d38cb62efc32784370aca159c13582790e121f4c3e18a3515fe3d1a527c65b0c9e278c21b85650ace27bc9239124882326e438e82d50cb60a4432c8a73149e0b9420884b7049f093c853447388e61292387c4b7021e1c3a527c65b177e193c52784370aca159c53a8aff224929ce4dc871d05aa196c5df82fd0cb20b6c20884b7099a4aec2b3856515fe4ada208c44f1806129409f8b970f6611d47bd8479036a0cac2088f97070e14ca4dcc2d505221c744dc8a73230e15944c74a7385aa0a4438e89b90cb62efc53991870aca277a539c2d505221c744dc84eb112615942b3899d23ce44924dcc65b177e29cc4cac9b920ba2652539c65b0c9e10dc2b289cd13d344942b391e6886f0ec45c584cd0a0e10dc239471d94e61c744f48c2b0b12224c4c64c2b91262622525c4cd1e8527a638e8a7304d61f4c13c471d94e6196c5df844f05aa1c7425384b713d209ac615858913da0b945254c2b84d64524525d1df0f511c765398a4b05aa1c744f4c9990b12266a38ec2d50e3a27a42c489ec8e3b182409f865b0762113c327865905ca1eb438e87e10f5219a425b85a1094a11cc21c85c294e7196c16a8bbf185629b42c48a729857196c5df82d5185616248a4911f13a930ae32d8bbf146645d44ee4bbf889e137482c906c9497193c32a865b05aa0a442278c2b227616245258bbf232328344dc917584d60b6c9074c2b85aa0a4432d8c2b132a278c13582e504f21bfc7a587130f521eb425b917498570a44615905d9126260a615d05d096e3daa3e9c2df0c12113c32d86550c8e193c32c86ff1e961c2c5db8669185612dc2d0810f094a170c969847907161f4a89dc44f15822efe26e8b3122762efa80fca0b149a224c5664473889e11cc6014b4d8bd611da148c2910aca0a445a6901f2322159c2669244a03f2d34148858b203e46442b384cd26f9407e16a9191096e133426e8567248e407c57f5191889e196c60184a5172e11e423a832b0822159c7cb4b4da24a2d3289dcd5b09492d362c58a312276162c5a68aa4a277159c148507b90e209ea3ebc2dd0fad2efe22784dd20da185433b914b02e64d125a6c339051d0a462c7858b077a196c32a86470c9e41ec26684db169a387c89d846d076a2efc7018d6b05224ce28a4d37326e944ee2c7907b099a196c5a68e1f0b160ef42279165177e183c23b4a8f953a461c54750fb872e170a5a6cb4d20f52efe577918716092d36227865b099a13745df8b4d005a421c16a90ad01ba424605a820b04591c6e95e871aa0f70ef482ec44f0cb6300c2528b9722ca11e282cc61520a32e5c23a504b9436461c51350498bd6178c2f885f726fd32362728c8c89572d342554d4181ca35021d8c3b125bd087e2c6821ea08f020c97f50058c624892800c3fd20013ff61fb93849f9f08947e74079a06a01e217dc0b905f52da62cb8b689ff7033c9714fe180ca4b2a7e8c5991e59135e33f84d69f9318549894fc380fe4b727e0c0df262d3e2680a925497030dc45c04f738b3208da7a8c589233d32463418c90973b163c5ce4f4d8b2a4642593c63b164d3cb616a82369e5716248a44d1b8b2e43ea68bc0dd174d34560288fd09a27094c5e745e98bd241ea152c2a51a2e0dec1bb83731a290a961528d1307020df468d4d139e560e0c68942a5854a3cb2786cfc31e193d0e34491a49e7309540f3435186460d42606c33f08fe3032246c48d1ff9305e3058c169e6f16b48444e6b89c22d8a39fc59918da08da347c73f0d1d39662d092348f0f06e43c390ce9c9f12042784dff83ba06ca6bcc4b30e4535160a391fa9a8717f47b94d41881e076a69fcb5f03b60aba69ec565069934ee863926c9a73025c1d642a5854a3ce269bc2d51a6b1a2c18b4d33869a0d4c0278f7c9a63148c72c90a29a5f051c5754d2d827601ea111cb790951024e0498f51044518b628c820a84eb03e413a4611a5e208b2239cb9708e50ab699c832c8557184415b86830c5906b615582ad04aa06b2695c25503d134a67e482869a430b9449f4ca58dd607d2644c1bd1911328e26e901699131f3c31f87890e12322264bc591037e1e147ee8c89a642148a643c73124d931ce15b8d6a98db071c0e5859921d131ae22f833f242d319e957936711bd135e30984d70b6f16dc3394bcb8c0641d25b9cfe1169f1f6c38a876924520b3a5a6c14b029e05d42524b39811e084440c4ae9816a2dca570c0dd01412aae1f884b107760fa2348c6910ced2a1e16d82e5148924061ff8c86802b021400a4111833604443e6489b82da31cc0c8489981ea44ea2bfc57f1e9a0b32414c58f0b162c1a3d2c0dd0ef3)) (q (ReplayFast.packedGroup 6 0x806327817f0262196c28384b716da053432c8201044e25fc78089ee844f089c4c8898f23363f62113cf6b1e0228d2100c201044e0b6c8768e55257634ba113c201044e2714114c1470f35089e3eb82dd1386051c72a42018402267c4ce860109e90806100813926ee0b946ee42019ca23c0c172814714b506a6085813c822703a40aa817f029a044c72881391b1104c66328b3e822703a408981330232198a089c11301d213fc09084eb02aa11e47d08efd1df206a4709411381d2193c32d84ff02fe323c5ff813f024213ac0aa82d50caa191c098822725a611e47bd820108163e8479e8e210fca05841188ee70d8a1b1c8088777167e09fc8fe82290602095412c8ed102260a5c79f8df50b461322114c2af07164072113c11905121b0c15782fc8403323c090847908161f9411382011c4a05841ff84c50ee6411c39042018242323c23c840b0fca089c11d820d02ba08c435f86c71f2241943bb84c5045208048238d2502763c5a100c3a1028e0802114c22908023d046a08019004e042c6f8422984621afc8478f9102ba08ec7ff904701a234946b6812d1f820ef4799831d0749089e7748e0f035305843be413181d213fc09084eb02aa0b5410681a92586089c114846902be04c436a87cd0de23ba43be8e0e8f9b3a84703877d892a0ffc7fa82308de304840cc87cd0de241140f882310e43332409d8e168dab3b9c74c8e2103324d741184131826604c4789823f02be342c02c80d51e2e020424a83ff015911a67948f251dca058424a83ff09861dc43b99045208e08c46888f811c3506a607484ff024213ac0aa81a91e5205842348e1b08f208c47d086c71e4a1ddc262c49507fe130a234c1331e0506a607484ff024206a406884692546131436a86631c2d1b5611f8fff07fe3c5a262c469098a198e3908dd4898b13fc0aa84791f423c4a234c0d1047e057c074864f0cb613fc0bf8bff024213ac0aa8139026604ec23c840b08d2198c2628fa11a3d198e69281ef1da911a6068823f02be3f8411681a1245e3e842348df1098b020424a83ff015a3ffc02c8cc888d3388414b8ffe835335a409c800282933e949ab41438c3a40f461a40e98286197c0aa810701d21354268814908d637a402f814d1b12018c16a865b0caa191c32c820d15d213fc81f8f8117620c046f780cd197e377400183f71b9200dc0af823f02b61b9c0d48dec829303a426a81430cbe0b540a49263031505260aa80e909aa053426881070286197c32d86550c8e19641068149207e033407080dd1bba372465f846903de36c2234c6550c8e36246be8dc91bde32fc001815f00b608fc01b815b1bda06a483386e705d237cc1fb86ad1bd24114234877c83530ef41e48e4d1bc9056e1e08830829305547af40e985aa050c1488155020e362432d864f0d5205ac969847902da056c08380e9028e37746f882dd05ca0b2433289971b7a37cc30e82b1035248ba074cddd1afa131407489e502920b7c33144c58daa37c20a1c4eb02aa0b5432d864f02860a44354815b02d605b49808479020e4de46c48ddd1afa37c42628a190dab12547d08dec898b0b6c0a384931fe213120a1c15509a6395c26a84b705aa196c32a86470cb2083457484ff207e0c0406680e101ba1b5442a8a190f36050c0838def197e37740018dc9006e08fc2268c1118260f2c418c3f50dcd1e6e0a986db0dae3eb43b38c1c8dab134c27f8e5704da041c6f7800310463ef414783cb066e065455946a997fe062a2eacd4116d90a4632d86550c8e193c32c8bff02d240fa0aac64f0cb605548878b97099a2e2c22784750a0e11e430c844118b105560aa8a6105221aa42ea8a610daa44b451146d58e3a18dc6b746a98f3620c4318865b089e129c0aa82d505221ebc7d686a9214e27ba354c2d5089e0a440aa84b70daa265431887a30fb62edc3bd864f0cb2393c23e89eb0d52263c47689ff083a0464190919b1f1127ae31882dd23ee16847eb8fc6932b18c43d78fad214e288236ac6310daa18c47314831852244723cdc291106244740aa8a610f361c74511479b827e0a443cd4831827e05545308291106228d43cdc6370f3520c609f829110611b5636a8a20906318c43cdd2bd0fa11aa62798a208bab44b451a44df981e08b20ddc6a9012905560dd8a6102a906ee307844f221e1334828415585aa0a440dd8154866715ac4f041558c9e196c896844f02aa1f3c3e88fbd0f121d742ea9183066631cc26f8a0523260ce450d856913ed137e7de85d70fa21d7422d912308fa15ac4714155a38e18c42e88a0d144609e40a987070b9e056409f877f079205542534333a38e18fc3e88fbd0e121d74135827d230626540a981b5066e0cfc09f833322a111ce5238339147506ee16a8291041a06ea21bd3451f56052a0ddc55f0375104613681bd1ea10c6622784728377193c32d84370ad62e641d8860f089e0db42388477096e2e5c70f839b1cde06ec18c8e6f0c7e1c2464484110f3615945344411a14e27aa0ddc3bd03761042171cc73031d06ee73787a30c7e1f447de91c70cd61dec3ed87090eba175c2e5826d05c20b8c333827d08b606ec50f847d09e620c48338158882339bc18cc7d11f7a1d742eb826d08b6280423e8a228523137c2b584df14e6133425b841114c20a4422782d5149e3e5c80f84870632) (q (ReplayFast.packedGroup 6 0x764275815505aa1964264866f09a62d5414b82b104d2051c44982bf1a5d132630e82d508f211dc26984d116aa13221d2c61d074a11e423b84d509a6134427f84c98bee0b543278659052e0ac4032864f0cb2170c12b8cfb1762356411643a58daa1b3c0aa861d0cde13540a684d30cce13240c283a51b02019c32786590b86360c0f78ca902760e3c08b82a6899313240838ca91b0607bc6c046d58c3a13fc33746cf8c3a19bc32786590156095c27f85c28157191c32a861d015619be32d864f0a0e11d4220845116c9199e32d864f08163fba331c61d02da0c042698b6d16c61aa4220924c8c230c2c8638fe88bb3208c4534229896e134c2ec822912211766243857590462baa021c1550c9e191c32a865b05aa03a40218c730662134c72b84b70ad615942af857511d2239c47185d58a120cf42aa4575890a27d44fd89f9089a142464481bd0aaa163c13e833713e61bfc5b48767244d0cc6198850687ff0a2423c4331a1522d5414492d308f21aa40b685d880870554021883b10a60f7c426858b0f9620da021c66309a6175416a80430162044c0c5404385aa010c198818505890e862fa910886630e840aa86630c3a175416a818b02320cc426880cb16aa134c25b865b07fe17dc134827108ee184492d86670d9e168425b901d246a159c2ba46118b42055416a865b0cb2007c191836907ce1b3c04e8f890c221f6c0da906e8743198c16a8b5507410ffe33783fe8d9f28645198c7f14191b1e32786590d8716c42e146678cb6196404c83ec8cc705542ea80430c3a076416a865b0caa191c327850717fe323c14492d31ef611e420580cb1a7e1fec8fe8e570896198c15882d908820db437e830b0e561cb43ab87bb1e8615648bf8fe918d628a2331c1df08822d922eac04305aa05fc16240438086135408e92d32665010e327865b05aa010c35484d109a605540a686550c8e196410681071b0a1324659805909fe374c81f80d724c603746e580031b7e057c11f803702b62e946e844c98cb61954323865901c240fa021c61d05aa196c0bf8119030a06a426485f725a611dc26984d1074a032c021813c8353005c0108061035115d650b8a3114161b3c51344c9983e3f9c12a83010baa0aba15fc40921650a469388c5c851304cc0b586a883b303a40ec865b0c9e141c0aa82d50caa191c14484c9020e0a44354816b02da11e496985750bb2051c9a682bf1b09176630790a9065a0e2c5b2854f0c360aea2bac8e1090a0e2c4f044c983b2196c32785070caa191c264860f215204cc23c92d307160cb42a8c55f16c9132616a815501d2076414484c90aa2208c4f745518906208c4f044c983b2196c327918a8513196c3278507051205fc2a889e50c1e42a46398691027204cc09d8131132e296c853847908ea0b94383838b089632d43ae8a390702117a144c5070d5223bc0b5848508f20e2c51c41d981d2055416a84b703b20a244778487090a29642b58a38851308a44708487090a0ccc4f7424f828e13220ecc2d501d2093c3278c7303b20554144855194b2120c2208a3889eb077c9254289889a0a24327824f18e60b5407484d303b2055472b84b7088210ec0a38d4509361dac3b787590dc213d42418a4d0672117a27aca3702ae0f3422f42898c9e093c63982d501d213d40ec424f82aa134c72b84b705aa0a24127897f13ca1314304826b089a1bfc7a587670bb21264333857513d9093e2a882e5049d13d64f784830882278226fc44d0993126c611876a8513267c4f88a5b089a051c24d90e30ed5076626984b702aa0b5414482d503b2048425b81550cb2132426f90a9027204cc09d84f513ca131422686ff0e0e1d9c36f875d0932056422f839b011e0f147be89e289eb0b540aa80e90c9e1354098814d096e13ac27a85518452265a27ac2e51b0e376c6bd8cb504620e0c3b286c689bf27bc52c899d028e054c5f487ac89930b547f487b91fba42d4262cfbb12fd080630f82bc83b3193c0aa84d309aa12dc16a865918e60804144829703b111a60a38b72851327c41148a5a840327bc1148a5883b3196c26a84d309a206141d282d50226046430e8155029a12dc32a86470cb208040658289075a026419883e708d2118c191925b0aa21b4c2fc810103b2301c28d44698232187432a864718ba11dc92785f708a21b4c0ec803286630cc47d084768513055416a828887ff095c3694289a16a27944f18c7f13d9080685a882e82873ec452c4113823218740328067018211dc18085f70da5010e021801f06c601da021c11905aa050c2a68071008649c40ef84df054d03a607482010c9e196c08981850a0e13445b6817f074a0a220a1c0bb24b6050a1d2c2d502720ffc1808c0f04aa3f9c13983a487ff04e408c86550c8e4a64925924f1fc20e969aa906904590a26074820102aa196c0898b6d02fe053416a82888743193c84f4297a2b20c02144c119024236246be8def0102057411890451f220a241808dc90472096406c8fff07f637ca144c1191afa016c0908ddd051232fc09d8dd485131a9406b8e6d262a4e246f48de501ce37ca100c0e90cb6193c089850709a205540bf814d02420b540988201215204e4099813b1b1232fc6ee8d7d1bde02040af805901ae08c48228f9127121a947368df3262a37a42a38b611bc9089e02a85311645) (ReplayFast.packedGroup 6 0xc2a171c44d05c618d419987070e123f7436f875d0c7e1cac0ac81531f72117c18680d108fa00fc1e68d6b012a386435690450462063c09c84930276329a199c18f04fa31cc0de856522a10b8e090818e829f050c0938155007a193c16782d5031e31cc6b5814f05c6429c7ee872b06160b6c2b589a285c715ac4fa414f827211f409d889b197e37740a782e3130a44140ea81f11b6241f46ce42e388fa429c147870706fe44820a7ca1305b626fa0a1c155007a193c167812705aa050c5688a0f214e1bfc38588a905c626ea0a1c823143a050c2b28a1a828714242aa833d0ad627da093c2cf05c200f40aa82d50cb6196409389e714a2298c52f8147028629742b490a7089a1bfc38387670dbe1d745dd815708be0e6c047833707de11ca0a1c509037a428c38287890ad6149419e8a3a824f055416a82cf05c2049c52c8a5513ca050c5298509037a428c38287890ad6149419e8a388287049c0aa82d505c2159452c412785aa049c23e814310460cca0a1c2e1007a055416a864f13de051c38d8dd705b2053c30e8142829f0b5417089ef028e1c6c6eb82d9007a0554327909514ca18540a1c3c309bd049e10682d502aa0b84327814f0d921dec24d827f024e31cc0a189ee824f18d47dc875f0eba1b8438487d1214e09f409388e089373ec4262849990e23ee20a7c7571f7103fe0a7814d200e03fc01780c706da11ea249c133031d109e32d8659084d0f0e25b92410cee29d2167c2d505c2157c24989ef02aa29640a3803d14c60b3c53a83c305aa27bc31b8be30fa21f243b69215182a15e453842cf85aa0b842af849313de055452c814704da18dc1e187c90e2622d416743c394e216242ac8a6a868311347dc91ef1776117c23e84b90ae60f0c28f80410681124e01e82e102aa157c24c8a21142e126c395877b0926285c38e8c4308fa15844ff449b889a18d47ee87570f4609f47dc845f08fa147c4ff855d144d126685387071fba1b7c3958153028e49b457590a71fba1cac249c8b506150ffe85392070797122c8e143c78c2a0c8c646836c85c30cc4170826d0c6e00f40aa864f214e1bfc3b38713078e42d485985c90bfe10240a38fbd059e2f5c24d849f05b212dc2b9867715f90f1e85387090f863d22198d187007a0b5419883c714760b5401e82e10aba297c301826d21650f1e198803d05c2055485387090f860f1c0a38a830aba45f456843c7878e0b841368155057d0f1e17090a70dfe1c4c13682cf05b23b745eb87070dbe1d9c1988637007a193c7de8157011e0ffc1e583c717750ffe54b86150cee12dc24e857315250f2e17090a70dfe1c4c13682cf05b23b743b3803d0c9e0f2c55c844d0c2a1d6a1e5c65b068e2e4c1cd91dd21650cc6170826d007a055416a864f066229745678147214e1bfc3b38713059e402c76e82d9138e2bcc30e8677096e47ba198c03d05aa0cc43e982e1007a055485387070e121b7c3e1917d07963f8c56843cb85c2429c37f87130662162401e81550796051c2b08a82879709b476e82cf05b222bc57e4331a25a0b8601e82bba30e06ee892927f0ac2159c50e8a1b222e45f2093c129024e054c0ac84f701ae00e424983cb03750a2625085c284533cd450041d98cee1dfc25b84f082b710e41f8413188fe3ee208ec44b06b230f2089c16d260103a6070825a81571dec395830b08b213c2021c0d302b500f601e81d9023a0b6c137864f05aa010c08980e902aa02ac13c86ff0e264b844498d2e823b193c0ec80e905aa010c089803d0156461451a40aba37e00f60ec804305aa0554074811d131e193c08989910c22055402182d503b203a408e89850c9e044c4c88e57131e02ac26084bf21b6263c4c890af1322263c370870902b209f4861880d007a0b8410680d10dce4cdc4c640ab8fba40548618fdd0ed21e8c13c85d701550476327811311260472089c615026103a6021815505aa193c307811301d204c408e89908263134c33b816d0d21047641189c481d3044c02181d902aa0b5407490a90c9e0aec0bf813116be0b6c2af8565023a1c344548ae51606051c98f411d84de3da2074c11301d2047426985650ad628a450081bd23321c1437687950452157c51742298c160754284853d06f607d208ec1132152183c02182d50cb61954323864f0a0e0cc41ff828902fe0e2c23a869108a22d942ad8a33234228a2089d0a90c1e0b5432d864f022612dc28383ff05120e2c23a84510aa1044e0ec8f6b0086076408982dd0ad63cd42af8565131617544c44113808607640aa811d130a113433587291e961d9c33680ab893215bc4c64043822610ec055804303b208a416e86370abe1564308917f0df90d462ac8350845302ac91680e90156157c089844102aa010c33384830ae9044e07480ab0abe010c0aa865b0c9e141c264822902aa010c264865b0c9e2db4055850705aa13542ec84d10226061436380ca8993010c08ec89303b102ae16a865b0c9e19640558119023a1aa426984d10cc602d422384c88ccf208c54646638156046432a811d0cb61964323903e8157187433184d50155198e33784788157193c32d82d501562ba43318b5f0cb21aa42688b55099316ec2e143a5996a048c6bd40ab874a02ac21a8441249a0b545aa40ab82fe193c32c84c9264a02aa1d2c64f18e605fc1d280430c3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x960618067004a42a429a856b00c9030e05880170182019c850802102120c0a058c067018242840884065840a030403382b51de1009640d80668047019c40d8023002e019c0e5855b040a00942b4887c804b019c0118017039615a400b80c100ce091c058868705fe12cc04e82b91eda000c0618025095e0ecc10282b5020606d4032881510e609ac0ea8575078a36b2123c0c11bf6019a081c067103603040338021002e008c18482b90396040c12380670ab608140608fd51f1a15a477843098612018c0308021002e040c197824780ce005c01181cb0ad21faa05fc5f71699019e033914123e6019c3f580c1030e019c93d912480cf16ac12388b10b5620f438d88a1017e1c1c3ae877f089a019c030845f191e0cdc25b8399083a13ca05fc0bf018218a4159871b1f76209238dc5ab230e20f2314c6290b561fcc3f791248c5316ac4668121017e0b04314883d0902461c4278fb1114118a62d588b11ee218a205fc5ab017e02c46d385ab107a1c848c387f28c5707ac592462980ce018c61c42ff802e008c17f81c48b57030434683090c5218ac17f8f6d0b5518ae060856705aa02c400b84b3013a1cfa2d5c06500c216ac3158cad03d632c2315c1ed03e2368a314c017061200840818023038a159c7aa85aa85ff030416a82ff002e008c5d08f7e8b5701940308d8b195607bc6c743319b4632c40f68d8e8613061c060430380ca3e346d841a9824635da088c56b0fd503ae2fe859d09f9030681180eb03520adc060861d00ca018c18185f705620b6439688bb037a1c6c2d581110b961c0a060c5ab0046005c075872d0396081438d80c100ca018c8be86030f861cc4314861d0606113c2fb8897056218d416c90bf0612161c4018331041608ba314c5ab0c0604422d5c72d0c5606a407582b7116e230431487b91fba3f34422411181d604440d482b700ce018428481bd0e720f3429183370b1e0e6421c888f0b5620d239cc78d0f121c243df8fcd22fa213a396c567022118a603380630c4e3fa4462847909a618a2315c561022118a623f883c8223081431481bd10f6156407581a9056e450410286290e360194030887d0c0618ac14681111fb607c40f58ce2822306a410280eb0c5620cc14682b722821c6c43e917d0f7e1e543018629036e0484060806300c2008c16e88850cfa392c2d0913d0416143429d901b03d607b46778ccb02223312315c0eb040a1c6c03280630c560b641588617110a0b74419462b835203ac15b9141040a1c6c43e8bfd22f918a60d480eb056e0814314855910f6458443f4629840a450443e8201a22a45f2075c2050e36005c01180eb102a08043fe81c5036e09843154201840a03ac40a82010c522202315c06500c6380458e82831cb518a60d4862b0c521c6c102806700c6009400b803d18ba323c23b84b71036134c7a78885242606d40de8f4d10f51ca62cf82368e3b163c60640eb81d606a2100c20103510c0e0338063253506a6181902500c61c740d487f28e3b323c25b806700c631748c3883d09a606a403380650042005c08487f51b9e369438e87f10a6e48d2390c06303510c0e18186e5246d0c0e38d80c1017e15ac37283030e42157c39482df22891ca6102806518b621f2390c56b231d1c6e42e856110ce1c6c436856710c62f2c136882a8e3b019c0328e59220d1c6e2b5885c8e1b094482446f3a52a15b22e7c5cf04f217442eb8c44826b04d414546f185f24d9a36acc67255e1dd2367c80918a64842363d0dd04591ab602280768cdf00f4117466d8af23baa335c6490ca6141a333cb5b2269083e1078d508aeb41ec2304047808e15d403b80b519f6068488c466380fe02146a745d98c3a11dc62e85ef0bee161204ac3f50782109486580948b0b47f49304575808e06842b381ca8ae719fc889456f88f2113c274455187f610aa26fc0470395132607a9068898b05bc28344c18cfe35d225fd06926ae14ca25cc3e5174d128602681ca893f111c2e141ff8336090c0ff449d882a0ed224dc08b2131124e04086f288e729ec19e8aba879b14240de852485230a447bd43c38906497a1a0d20b00050b8e7c9823085c3020c11d905e859f400439c92c884cb0fb482183e684bf097c55f859312e1097e2c8858f12b5056e91089710b1a2c120aac1bd029f46b47e64143882a3932093c2f7222500f601e82e102aa050c0938a2110462b52093c2e102aa050c09382cf0c9e0d04040814f15c6227c50b863702820b8c38287070e123f743cf877f0c7e1cac88188930616097c1328aeb05b20b2430a86750cee168425b8ae709e213cc286858b0b0a11f49b1414f889a0d040a3863505c2050c32d8659029e1c1c38486df0eba18fc0ac8fb908be023c23e8337079a27fc0ad8a0a829f049c1a0814705c2050c01e8155059e193c7dd827904fa263c13481b5037a187482583c30ebe1d5c39886e10ef60c2c0ac82d9011e053c11684811ab21b4c47643c3889a19643f48fb908be23b423e8337023227fc2998c5d1ef628c47d0838b096e3d6c5d68a0a8683049c17081550286193c0a986db0dae1b8436f8fad0eb21d9c389872f1f760c2c16c82e30c6a47bc4b3863f096e0d044c7916b0e390d06851834117ad0b8e8538a16829f13c462184b70cee28d20a1c127007a0b54327820d02860b8c0a743339a52) (ReplayFast.packedGroup 6 0x26462b382fa92ff095c33a42fba37e25fc31982fb07be16244ea90b513110bee17d88729317428c4c2487390e646fc30f89e890e746fc3198873236226062c48c8890e746fc31986270f721e8c2c48872900309b4400497f928e253631983de928f16242c589b2926312bc3914025889e1854012492b8ba6117a17dc4b316be0bec18c42358116021c11a406594960192490c50d0b464812488c5991d191c3622691aa8bd717ac978870d0ce923be6838d0d0af233c2470c0d700dd237e3938236913f18cc44f48cd866e46e2462c4b71e8523062c4858b120522ee7ee88b7837a466245acf9b0b8522c60f38f9b04aa1dd2454c3690ad9229e2cc80b5209208ba3b5c4e70ed522862c6858b1255227e2c687a28fdf14443f744cf8b2e3eca151c5eb0545030e30f80c28633185418c4103899e040a24fc689093d154606c85508013029c004489b82e60532011c43b0045226630a8c8c876312c41d8489782122a7a26cc67f09b1198e0408662911f18dc6a245438c662fba00ac05f00290916319854280130294004419d848a0672442c6371c4d22061e1925c90ff0c9c029835490fb05fc06544e596a613942b4464b8c96193c117487b96fa3ef2439d187138d21c68c38aee90db181430189ce90cf460457747f185aa16643f886ee90c719f498084ad0ee92176243891c90ab121c490484f8c6611fc57e484588fe2be241ec47f13911eee24387ba906f20dc4978589126120de2c6859113a120d606e8232906720cc4a3858b129920ce2c6859314f920c606f82329057037c8c648258bfa166c6bc481b8dfe1c2c7d348178b1a4a2a40ac7f1045d203694982b09013356411747f388a61fca401c2f70b6a4862169c1fb05a635342c047fd8b3a232a234cb8b22ca11a2274c17b09d11fd623f89548fe7187495247f1a31a08ca3f7c51305211fae21f842f01951f9605b80c70321136630b82f909b219da3f1c58b073e465a3e9cc590fc51f462c7858915851eee23f89128f5b12bc32e47ab9ab233ec11742c38c6e0b0a3cdd18712c91cfe5cb933c8d7702cc05b84e88c230b5439f443388661114065445785ee032a151c5f7054611ea22ac45508ae0ed45c384a8860718441818a9a894308bc25082328d3734cc5b446118606162c53c44ef8c0212ec27745d98fda106c8444571830a076a260c11b0bb10c66269831888d313348d440938b26024a18cc67f09810bf63188633160d0b0e3198a2485370bbc065422985ca4ab425d8147169d08160178b8681870a6c1148205216a030c243818711c508163e9829b040a3f4a14dc7d30452042430282c315fe0a6a161c1091e02121c0c388fe848713349b64229821208a412182c305fa0c6430892468633042411485710632184488e858f146e3d0c52584b708d228e218cc1090d360c643d6469b827e443c3cd457193f227840308f6b0dfa12dc2c78f4313e50bf61618243021228045228aff05fa402c18cc7170f761f4217ec13f028e443c54642c38486042411489af134e26049348319134611a425b8f431bf22682121c10904521f9430286210f721edc38a870b058604843f587ab0fde09bc3d692f50d360a1c0cd82430fe2181431087b900c21aec8dd8571215608c2161c10904520bf416147f1a27e28f23f7d13f13c11fae8768a448fcb04244d789811372264a3eec41d23791f5e2c492b88fa704244d789a72612260218cd1e7095e443c2668b8b06322e5c19584788fa3188c7f48605135d08a6114899304522a1c4f0422984520b6c79a89ae834f08cc0d384a0836306c410447cd84d62f2a2d5c67d0b551f2606e918c8f37051c542477d85b21dde30a8bde8ee71e0c3cc8eda89831304339476f816a3dba3b6c0b7018e062a3b5c4e501951da63b4876b07820efc6b1476b9e0e0f246b247699ace3c441e28f088b6f185427285b68ecb4a04980897a8ae70bdc2b9475b82ee11ea39cc18909591cb6457856c8dab3f2436a449ba58e11da00bc0170935176600b85d88983005c2604585802e1612390c0171a291c7600b8d3e8e37005c44c4517802e145a36ac0170da9045e00b811683b7005c0ed438d802e0e32314c017180d16ae00b92fc8aeb005c9774569802e4aba2b1c01720d512b600b88de885b005c216441f802e496a197c01718ed065600b8bb08297005c20f40cb802e032a019c0170065042608481950c1a17ec31c832f0962113c26e914717ce052c256916520e10cbe5df8108829705cc0a58457086d06560848195049712c45df419582120cbc54784dd17ce018418187af0f76065403191b91549065603081951e76092a0cacfe514f6065454845218b224d0a197c109061312bc5df43038b1e162453e42ff8b3e3e72125c9151946479a123c4dd0fd904362cf810c840b092c3dc4195867e1c742e385c9102e1482088c1bd0a1209ac8d5911a821301840848823150a06f47138589151104264fc81bd22c227f2081c0170f9610ec2cb867d09b2170c69c88de818749fc4ff40c1a30e2a0a058c20b25e2094433a406780c2398a032c4b30876165c7a183ad01ba382c132801f1f09018e8318a9c80c318dc31989fc804b137423a40238b2e0652010c6351eb1005e0338205004a397c01280b1002e030403390a100420424011806300c2158c2b488b7037a32ac6b881231b39)) (q (ReplayFast.packedGroup 6 0x20267f487b91fba061c404880b0c02213c24381bd229d213e85388e4901737e4404c18700ae42d48f988e68feb46f42d087d689df4be48ce84ee8953163c981447b92ae4c0a224c25906090a8e99c8e028113022404684a884932c9c22782488543153c15140578ab2015a140c61d0236114c901409581a60252124c2a108f5015e2248d610fea187c02b82c5135600f42ce8f73010e04b407682490502202c4274249807a20241248b35045d213e2fe8281009e1612405c8a7174d1fd62b389ab089203fe01e80ff0502345c7b944499016112430f87f50ace24523fac7f52395202e2ca85fd00ae213c2248567224a2be446992330c66202c85f8b5f0b96180c16c8d5323e623a2427c2d70f5911262b38057109e11244d58ca3129b12d416b90288feb1fd4892484f889226ac30b92b114bd11262b384489017395c1ef4449889244944a687f510151126224805713561a242ca80ff0a66283489c8b5509a24cc2405c84f217d1126224895523ae015c40589aa950b1ee43ab846090171dbc3f281e316c2202a4aac6890b2a015c4d58a8700e62554506cf611692170a4aac689227213ec406c2d71899202e30e8119256a1b4a0d6d007101903ae2d1850d18f5015e2b380eb1356015c30f8559122a0acc0d640eb935642ec07546fb964a2552075c6fb0b3a0b5411780571356187c40589150b3a17f416a8ae524fa35849788b35237a01cc075480b8b3a0b5411b812d030e2d3408c8a0c8df7187c4d580570df644ac48a888124fe0acc08c826d0fde354c16c835d030614cc5c78b4c8df7015c57c8187223a2bf22f3d23f097d11264d5859501fe14ca1d0d1d713e9015e2ac8056841309c46ff40a182de065202bc057135602842ce82d5045e0e840d6820887430acc104cd610333267c10540a19356015c05083071ac208240d68ae1033106b66b085950bfa49d42fa82730a6612fc0d684b524ea17c40c183132496078c92b80c9089241820d6c1190d16091c09e8393150902862ca89ab05660c1c6b0820901420664401909703c627a2050c3070d1602840ccc1071aaa000c6ce8dbd1b92066411d80d104ce1bec8328fcb21a5015e2ca8b4f0d1a17f429985ed0a2a015c16a822f11964bc428185c281ff04643f740578bfa26ac5a785330bea179c2f685f301fe06b408d8b4f0a6617b42f385fd0be626ac2fa80ff035a046402b40ff96a62d3c4d585330566041c02b85e70742053426a80fe80af2d4c5a789ab0d1a42ec08385330a2614540508a4f00f6015c01987ff20aa202a5a9c46913552d3e0a481872556372465f81f11b392d3648a814905664bca51bca3712f526ae8df91250906159c03083df1342162c4d54b3f8c461ee47ee91d90ba242fa592c48910651ce60c087389647167411b440f881e2c7620d8c2e92533eec49447ad8d121eb2542d28f26810286050925115092bf6241848711fd2be6241883295d3356467a4ae58d1a1eb2568c4af094d2b0e2de82a48a83150462e4ab389622aca22bc2f908ad2aee21c8398957320ac39a487790ee339c0f58cf8956718e47db4a9f957e2b741cf8b048ee71dcc365481d949a29c41cf8a588a8707ec6a9881d0a852a3e5478c0a95371a0417991128ed7060c3b54a8f907a42fa544c599016a094440a823307c6170a543c32522ed2a1683c85c2885b10b47be4a47889e452a010c44d0041018e51d806290c70954431497f948e2c120f4c1e91a5625fa541c48115e129ce165900d0ce905ce0a6817302ea19da38dc0330e3603bc23a4a6586823632530ca4f0135297e269924c907b180c302883c94b70b643268676949f494424f4a47944e07ec4b84a45a4a628d219ac5f70669204e987848321b114862908a790b26252a403c40506b51ffe40988070ffd28ee19c833d157d1eb631d87ac946728cc688484f8c62213a51cc3b109624a1c01949eb923e120457b49d993b2188a4dcc5950a6524169bf822c8cdb191431d864300e64bdc4dc4619887e03741f445578cda0e7228bc6190a2e155a46ec8dd03aa24124e4c9eb139127864f08a3907020e0c77a4a3999fa0df467b49e193c233fa51bc17508f128ce793837f1e3d28a66ef8de306ea379a511cfa91979287e6f58c991bc1286665581eb1959284e469848511b5283e0b7909a941b1fbc1404a059c46321466449f58b2a145429949f19d76048c70446eb9a0a1baa4f6cce706e633924f5c9eb19d60e0476349eb87060df467249e99d5e3e7c7308cdc93cf337474e83791d29278e0298352900b20146d849e19dee3bea1eac3d523d127264e48cec93973a041bc8e8493933b241bf8ed291df0bcc1c6466d8cda07bc477466d9db219b477749c5938a33ac1bb8ce6938b0dec1c18eca935f26bc67649b987e20eda4d7cec906ea3b324cfc0b5018a06324cdc037000526467868991201e3422071c0e300f50cd62fa83348dd71bac78549919f1e0dc4681498d819241da375cd0b06ea3c3a0fbc6eb03ed090e30e811904850eb621d83ad1e85253630186011089228630b921c85f746fc17d899b11420b9c4ee8fe90f861cc4936898c914346fc17d8873a30e272a17dc873237e0bec03288a112990bee17d859510e617f430f803d057a2644525843b0b523d0c07683ad132b159c3934991a37e18cc4c883df0b1626844c9c4832249) (ReplayFast.packedGroup 6 0x299474944038d12141c7a183b31a2e2d4c32d8657046d0efe090836f09d6123c3b0902b12da4b2411b85670ad62d3474181331c090ece096818502fe048434485071e862d4c18184af0cb6195c2758567076615ac1cc85eb027608dc5a68e811d1239fc2f98e868767159c0c2830308320ecc11a80cb04a620d21d9cf6715c215ac5a683b30ed204e450f43b3957e4584564412d9e861a242838b5308061db4257865b0cae04b41d98237106a15ac2b0838f04a635640ca8181058a33d21d9c6890a0e12bc7a18b53080604b47b38ae10ace041c18184eb0ad60e3c5a68003143e36446c78d9b1b3e32ac6cc8d9500fe22344ad82c5062203541df825d1b2607843a6412d8eda159c08383030cb6195c2b5839901c204b481c801b003e08dc6fe83b3169a35fc50f8d9f0e6e36623b6c567020e0c0c2d080b7083210543b6856b0bd63f4450f8003169a2afc4ad8ac91b1e08443b94737892a2ac2201cf430d12141c25781431a2e041c5a9830306de196c32b84eb0ace08dc2b589dd01ce2d346cb8d8f1b36367c6558d990806035439b92c896a71a24283865b0cae3d0c2b381c7106a068c9784a6593362d722f9c373259a1cf43b1848e820317cc2fa810086830d045324b4f803a4ba25a6c1bd036e25c259fc55924a12c965f4815682f705ec19744818c7e3d1485f413584d6075409a91d483e707548ea826103e502ae240909301552c1e3ab8fdd0a3e1e8a52fca5f1a6d2be61728c169597163463d4ac184c21c7e0db821f843e1c7c93349e793ce336c1c1837719ad2ade6698e7506f639ea55ac58b23291bae26393471cfa1baa500c0e1171d080651485650ace15641cd820100ae2aa453f8aa113fe2a942c5907f2329024e0498a42840306d42b385650ab228044fd820113fd28060da8a290ace156450085670aca29fc0da88850b162a92500ce1515463b848518a00950f188c7f486031545297e1608183057929260e181c1006509d66908932834b069413a4a2997f213748ff4a2385aa20d2506caa11552168c5524a078bf214b484346bb88ee11e422786ba93bb0e5495549b59de63b0c0f78d109367021c04683ec93572b8c0ea89c2888717f42214429877e48ac5e143bf87ea0efc214496d8d7a40ac20193492041259e0b6816f228d24ee2cc893a874b0e946ee4955a5b608b249dcb2d046d241e05a8b568887166c22149039e723e6c68048e99b9e32cc1ba8dcc91cb3ad42018ebc91a713fc0c64093929e098404948c1832a08da45cc59d1ab2078c05a8814914f16740e180991e5914562ce8515038214ca41ac8351029043631d84b10219223e1e4815891174b5c1cc47558fd60fb2209c4130eaa3ee2075c58d01d522261a2834b083d1fce0d087f290e73ebc0ac484f896e223a111c4b104450d060018341042e36da239cf8b22ba1424239483d9452288a1dcce03077120de0ca823288e7147419f84729053165c3f580cb1a360992408c11921120bc4388924b254248bc97d480b88a200ca404c16f24051fd617c87ea8fe7495c2e147e3a10e41a23ebc1830fe11f3658b87bf83de2dc2367c39b066e1b3a33cc01900560d4c9544571818a031c2dd44e183f23caa1d7c4e1075d0bf617e8c80895300c487e40a1838e0282209c14712cd030e06182fa83ff43c40ff42e785aa167c21c87f481871f34061841305ce1ee2209c6270c4644ac2b0883c85cf030c7ee8fbb10e5030e06191bf05ce2772061cfe90f721e142b884a905aa104c2cf87bf0a3a1f5c2d091bd0872204406145718ae23fa43dc8fdd116e21ca2b8c4a90826187c21d91bd0b421f1416c8e1d1a6d12a67f487b91fba18c43d1851d1f7620da234cd370ac238ac0b6899f1f3210cc2dd91bc8827104c18181b51ea6162499389b488270c0c0da932e87bf0b6445043038606015c25483df230e2ad21efc6790606015c25483df1582185c26c888910064ac406591f3030a240a1efc0a100ae12a41818a4900ae3fa469d8a0686070c0c2e584a900ae202a181c0a105f612a402b830308d248341ef430381420bec25480570b16213c45c899306061f8c5838b5f055e104c2b847e38b161f4685a8a248e5b00f416b46f7867e117a254c4a90dee1cb43e6c5890b951cb68c38ab68def19e4254933b0b961624565888b1006185c26c91f32562241c0c280ca8d1b447428fc27d0a3e442a33cc0a105f5087610e81588bd704b45d383988b970f7c2e285d121650d76346867906ba13fc83041af835e17aa28cc02f0fe5082628c8208899f1a2c26742d38b1a0b4a21bcf65086d11ee31987e285fb0dd463842c38c2a44c2050c47b05fa3f4416187ed0bb2200c05042c385fa11ec37781f9058606f42e585a10b5a1dcc981858f0fa21f344da45cb8dee0bf2161c61f05fa11ec02b85cb0dee16b443680570586202c85f46f79fa238ac8de80df0da9172e71587391c5616648de849f086a11042b4872c88f7015c23d82fd00ae1bdc79b8957058642fc31f85cb0c061c248ec896c8def015c37b8605136624bc97689890b26221237bc05712ae42fc59f8637127507460e886f685fb0bf440484a922c62b2a17ec80900ae2b0441482fd07bd219e5a38c3f03e22f92427c84f23e62302427d1f31231202688e884f1012163c98481bd20b245ea427c80900ae4474405d18710cd))) (q (q (ReplayFast.packedGroup 6 0x7462268b4483631b848b68158802b28b400a8a6f036245d44eb41b1961607ec562858b03a22c3c00a8a6f0c6e06c457b86fd0c7e0b6438488a1096e3f1c2108aa10ace3f3458041fb83a22c3c411824b15c5074600a889314dd06c60d882d9002a29bc51682dd16be2c3a0d8ca2d214e1bfc3898dd7027e051c8878ae2828b4a4432e4015945a00544eb81fb161e0b94304868b028a06c42ce85fd04de18dc16a820d10462b8c31d8ae51a862bdc2588fbb158a3ef437f858b1e961c2c38987a90cd20a1c97a84bd03a107ee00a89d7028a06c42ce85fd1f3a0b547dd87050e0e1d2436f882315c624c42588af7158a054c09f84dd1616159c99e858b15420e6c19c916683632c042088b0a828b25d4585858d0c66005487289d682831d744954091a1c61c5a00aca2d002a2b1404889750b2618dc7c3809112ea499c5164091945a09b400a809105661f5c69b81f905b230941664091945a005456290a70e0e1b7c3bf8153027e051c571910f15ee27ac27b888f051d0056201865b0cb228b4585843112ea07ec2c6820705de06c438f81b724ce2b2c12e82630d321c1437f850b0a1e04fc0a38141028a1be43cf871316022b8c11085810ace0ec4169808f01220e6c93883ef002a2eac1a58e491b75100e5168b0b086225d410382ef0d16100c0fd81b715961a64285814716022b8c31d8442880710c44ba820705de2c2c5168af71a6a100c5508acb0a16159c58044318362167c16a8a2d0dde08cc0da808f10e6428a177cb0b0b420bbc4ba8d37237a10ec21c8af708062a82177ca2d04cb16340db8884840f0bb417782f10362230c2cb87eb086241845168b0b12ea07ec58788c324a249cc0a5841504ca081c25884b315c6053457b84bb1c8510c617788c305da1fac16c8a2d18c61bbc8de80cb036a052c20a87b3040f04fc0a3933f15c506c651681f903620b646128660836318742cb868b21ba081c1299061087610e457b8aa108060c5c9248d370c8e19540d84403945a0acc1ff891e840f165c34590dd1186081c105904905aa34dc00e803103460ac40b58f75046e1fac7bc80dd032a46f43e392c5002e346c22184b308621a6a1dfc68b21ba200c0d785d90fda02c453982b102f2068c0ca8fd0876717f429986430bf10a9e0708d2c840311c423c84530e49067e2b281088293182c30389de8287159c2ac8a87106642f200cc143224a08040cf814900323d0c344850702860c0c3e4812d095e195c9358a1f10ea121c47b818702fe061417d80cb0b624932100c19f1e86050c181810720d23ddc0958187030a009c43e81db04ae0a9c17d419f829200647a186890a0e050c18187c9025a12bc0648419082a16bc67d819f0402287c7bb87688403018418181b514ee29f453d8487089a143447b8fa3227226820cfcf43060603a40cf8805197d067e7a18303099242320a4cf4302860c0c0968148803304b47a18143060605247a18689025a141c32b8143060603a400c865b15864074018801f1586151c20c83030c3e120c0cf871d038a0a1441a419f830a06241628ca080330064015834f203a2b0a0a4c5310699050e34485070cae04b40a1819f0cb63d0c0a48565069a421c25481c7106a41a47e7849d143d05263448507025a050c074819f095e19147a1866b040234f40a4856514f105260a48ac28403080419e843d104627ca100c51d069a157c0da9189177a03a42548e531e8d067e0a181b5025a1a2428384af1e86080428e80630766067c55843b39e8604b4100851d00c6050c0da83958b1e210c29386f684031a240a181b5025a141c2578f43072a3d0c3448507095e04b41df84030ab2050c0da847314fe2a841d987a10a42041c13e87070dbe056404783c91bd6374c87582008a433d0c53f888302fe06142568aa515520e7c55a44739e861a2428384af025a0efc20185590286168419c8891158a0ecc3af87971f7212141b9890902fe06142568ac9159a1434303853888072ac419c8a8a877f050c09686890a0e12bc1df8a8b11460ecc3af846108be1214225890f1832061c0bf818513862964256918515d50efe0a183b30ebe4a5a1d9c1b51e090e560318add033f11348864143825a1a2428384af1e86050c0cf8063072a2b74226845f0ebe1b847f18a26872b3d0c0968143033e0e54031834d076606f473f8e8f1d2215b416283770706151c09d8cd68767061c08381bd1b290e5654e806114fe163c644419f8abe04b434485070cb6191432b8f430cd605240cf912f1ad611e422981330e4a05ac7ea818b01ba08dc290839500c206f4239439593f2225c14ec8931479067e33586890a0e191409681491e860d3415280e100f604ec6b54149a03a35ac307802f08a211d4099816b053a047a0a1c5651e861a246b0855924ae04b428384af0286067c0a48b491402279c4f48877138a0ddc0f58dc6833f1a242838657025a14cc289901d2251050e545882313fd04b620183bf1e861a2428384af0766050c68b812d02422d4c181865b0cae13ac2b38237033e15ac073839526ae2d3466f8e9b1d2e3a7c4cd83fd16b9100e34485071e860ecc68b8b530cb6195c1818567046e067c2b59357169a36721dfcf430d12141c25783b30286345c096812116a60c0c32d8657077e100c18184eb0ace067c2b580e7072a4d5c5a68b7519ae) (ReplayFast.packedGroup 6 0xde75d80071d660dcc00084eb07ee07240698d0f0849001e01b8eb9000e3ad475d839319c20dec01b8eb9072633847e08d5700a6036c7fd869f0d7a042c07780f10252382201bc0071d6a3aec06d805b06ee017c3a886a3006e3adc0568d571ff6033e2828ce0815b0f6c3bc405f800e3ad40568ebb06ee0fdc029800109d6036c0668ce101ae017c2128d57077a3fec1aa86a50ec614c4181848e819b016c28240ad9d760ddc1fb8325209a3adc01b8751015a04dc67040ad800213ac06b805f02d2109201bcebb06ee216a003c00719c20e247ca40078002001c75c843b1ec2014c1a84007800e355c01b8ebb000213ac06d80ad077a0f0475b8f6716ba0fe42668ebc815b036c75d83831ff61a9c3a986a10d56033c00084eb084a0fec75f81db1d51001e75d80db00b6400c3bc8fc107b60ef475c8eb707ea02b467080d70706017c3a8874f0d46423c975806f1cba001c11283a701ce155a056c05300b60e2403b405f9f823ae402d87791d76000427580d707060ef41ed80cd0849000602f800100b602b41eb8778815b02b46708001072e065a056cd57015a3acc0cb800107163ad418d836f01b63fec34f902b0b7a201c75f40f781de4d5202fc05b01ee05446708eb70002065c1b780db07163ad402f804b1eea03de75b8001032e0dbc06d805b1c120e2c1cb8eb519c203dc9648d570e7a1de47c883bd0462059416740ad80020e440cb405f81ee355a008c41b0195000602f8eb31d72065c0568e0900020fdc1c38eb48003017c759805300223ad4000815d03f505a61e08d568023017c7598387032d000675d8eb9032e0dbc06d800100221a7c35b88e119c1004681586bd06b6004484041659c6612445e9405f9d72017c75e83f91d7613b406d805b0442382411e81651c662f4c0b48491031a130c09b877119c21a8c98a423d9d720884704819701b608c41038f911d6a1a9498a838f19c1088602d812b02d6063202fc6b700b6065c19b82211c123ae406d8ce1262a1a7c35e873300be04a2110c1512655081e1718ffc8393016c1de83c90ef2355a0cdc26b10363eea0cbcebb032e371440981bd0fc639720cbcdc51d762fcc1038587032e3acc75d819b19c20e0401d8dc5122a036c754812b01aa38243f7806f03921a7c59e8e32840f24547de90e504d23f9c8f341ff8d5a33820cbc19726ad07ee8588e3283c33fec9aa8d56832f078475a80db01de03c47d28e091c6608c47c88ebb032e1a9406d837b1cda3fec75c83e11aad07860298bf117ea1ad4191834f077a07847199357005a03cc0778e0903f6144473341fb8646036c62c836d24e22d2475b80c907e63af411884950d7e423c1d4820b0739078602990b0839303c425f419b80b61ab20cbcf9519c104a61188e3281ef0c7c1fe8f831ff5036e9a98da4815b014c7ba40958d9204a202dcda501c2016c0288cf480b7016c6d280f30215017e5e9849109462f0c75b405b81ee03846708ebb00b6039475c805f1d6602544f8904103f5025604a80b51d52038467082211c32083410b821103fe397202fc0951d5203846708221015a017c70c40cd87ea3ada056c0af00b603846708bf117ea27c46d280ef08da1194193872119e9025602d80e51d720ef41e083c91d6e4b5c759405b81ca3ae475e805b09da3aea02fc20d042e084472e8ea500aa072202dcebd00b63ad406e8d5701c2017c04a8eb680bf03846708ea900be039475c83f90442033405684250e9e33d435582e9041a08440cd40ad81ca3ae405b83bd07924784759405f9d7e3aa403f805f01ca3ae41fc8221019a09042a8874d0f02078424981651d62065c719405b9d7a016c11e8eb7065602b46ab80db1d52090411d8ebf1d4a127404b8d1319e902b675e80e51d720fe410386af0ea602b2103cebd00b6081c11e8eb71d520cac1208ebf093a0ef412e82e8847b039475c83f9015a1d3c8478ea901ca3ae411f82411d623afc11e8bc30922125444d8e3280b7016c07bc0dd1aad02b611080e51d720334215405b81ca3ae475e83f90442033403f80f71c12016c0b280ac81ef01fc0728eb91d7a0fe406680e119c23aa402c826f0926078471980f71d6109be11080e51d7203343a684250aa20f2475f823d81ce3aca04acce1006e3aa40728eb9044202d404a820d042233d40ffcbcf1d4902b63c080ad0e9a124421283bd078207fa110c0e51d723aec1c1820781c233820ffcf671d6d07ee2358eb483b7386464f820d042239740cdcd131d49065e70480f781ee333a0b0d033062d057e65190f71229022e40180ca80f301e403940478c8a18ec1de859d041a011c86e808b038214c41128b3525e22e4c1f8911107363e8420e8b19163e415c48687b1114a1ed45158405007e15dc615408b808e3d945d986470be217b42f285ef0b3a0ecc1a3834511be1ec411b90dd0ff20174045863b077a03ec04b83e100e624f44a088a507ea036411e919b145640740a5893712a60c7c48081612285011e32386c10c8e167411985310c7618e41de820d008e404c58c8f5f00e624343d88857127a254c2de8b5b063a240434b87f90e8e15e40ff4047812e16743228531255208341f38197008e265431d8fa120ae0e6c3d88857114a250458f904f0ff228ac1fb819b082a076c3a182c902be40ba0cbc59d2335011e0cb80471455)) (q (ReplayFast.packedGroup 6 0x15a00dc01b00bd0b4e83e8954800f039400342cf89620eba124c61d0491096612c8a88859b121c54142c986de284a161c5970759093e2268147049e11647974219842e08648e842b58aca024214ec0170121011e3208046836306d40d84287926a253c1e1828e84df2aa48c38a968443024400b89a50aca461c4d6409193f2225c14e826f0122428c37f870b1faa09bc44b89a715f2157c54c40918442225c14389a705ca06d437781f901221982143c1b5056a157c0db894b1fa21bbc3938ae884df225c85a8a9c844306dc4a542078b46449a0ffc5670aca156410389cd002a07540ff82c1040a2a5409c813b044108f629884b91fa108866d88cad1b460e040f88da90a62362a103c559040e159c301899319822692103c56713262a42102d07d162a1bba0ffcd371e7200020fdc58b0b0507de4e58cd4837707640dd856b144107660ec927f22490766510856503b2288493f81d91442189c3dc8a1b037a36d20ecc55f13ee286c2ea8a1c83a306f41308c9703ed072619d858f037a14a445b4197a18a11720c5c1bd15b9061659a88148287168c49083a3226d03a62ac86b31ac2495a049c339219901e629883351491008e2c58884802f16542fe8689002e14c403c84b3004625dc32e8825008e065a03cc5950d12076400b856701d21a240498189231a01e4626831503161a242ca80930ace005c0748189231a01e40948c7922ee17f49418c4d062a14c42ac8143030a0db40c381c90dd620cc88e895115fa35720e4c769132220cc88e8a80830b024c3448595086a103c2e140798c7643e403c4143802e159c0498c790aca156400a859501d214c43448143185e170c93885a1158606064ff8aa5129e05262868aca8287024c2fe85950ace005c2b291db18f206248c680e90a6215640da843502922d9403c86eb110a27fa049c5fd0b2a024c0c080170ace03a40a1814900f21ae20a4c4352509050e04981810292050a0c0c82b002d05268d9916f040a06020a1c5fd002e024c2b380e90b2a01e401e84fc8127005c2ac85950d12170c04981c125e2050c527803d1029050e04985fd0b2a00f439140938b2a17f404982d70e45024e34485950b86005c2b380e90a6215940da8c79203a2b0c03085670286024a089c8851091005e2b285950d1205242e180170292006200bc1490226061c0bf81850ab21a2427d81c9083600dc0fd801715c219b44064017802e07420fdc11302fe07240c280170b2a19bc03241d18b2a19ba0e4c1490d1216542e1414989fe052430a868922ad05262ca843b03922e2c0a441c9a2de0f6428985328293044c0a4817f02990526089843b00ae15640a481818a0613fc21a843b08aa2b420a4d1f9002a13fc21a8441087606045758b110a1a49340a481d113bd06060c384ff030229c48c2924d13b506060c384ff002a47e428685a303022964526881d0b1615f4926879d133a113480241818b4606049268329136d06062d186070b1611ec7fb82dd142d044e2ca85fd0d12159c08981810312072403d81fb00ae033c3e5843b0b86081c69b81ff1051081e0768312839316542fe868906220c543d682070b86072462685ed00e614cc8e683db22e62e92103c5fd0b2a1eb4344843b086a140c0a241fb8ace044c0c4807b0ab200540c085950bfa1a240c581fb0b8610ec21a84ff0a0603b40948313250a2de467a8d59040e29145068ccd124a01b498e42079dde3a2c0f88d0c83f7044c2b3818900f607ec0ffc25719e907ee08981810ab2062c0fd856303922c742dd41fb817602f42dd418b83161ce485d81d2831718e42ca85fd0d12170c1ae85030625044e34485950226170c84585fd058a03b439684fc822715640fd8113088e072405984d30d121aa2089c55903f61a24089818a83f7165452785710315024e030809314fd07864ff93051515076e34481d98a0613ec0e6c0190b85072627d80188357187494441978876165c2988559244601345304169837a06dc4b94165969a2f420aec4b719d105460da8772825317f43fe41059b72189c16c81d90f81040640186f10fd503de401867d0b2e170c3fa8e4a81eb165c8308d01099e10bc2b440f383aa0002078cd370582036e0c186d481af166416a82f10bb21fb430b880302de0efc41b40d387020e0c7398f611cf1033e2598302819b287c1a0895a815b00f4591406b89ca0b0a02fc027005a130202dc0b902ea04040194037883606aa003c4ff24b100066d2800100b6382407780071d663aec0828ce10702017a000c05b1c12001c7598ebb000213ac06d86a50ec604146708381091e016c7048001006e3ad423580ef20d23d0c181405b806e3ad45f88bf500b600bc07980f500d63ae4205838b0fa901ae0668ce100b603c471980071d66036c5a5931480b7001c7598ebb00b601ac1b7838103fd01ae5c48e3301b6016c1188f910d4a033c02fc0db03c100de02f8d57006e03dc7044037821e00dc02d805f1aae400c2cf8359000e3acc00080db17e22fd423c84cd09aa00f403584f91c66081c75c405f806e0004003808f004500de02d87791aae00dc75c8359000202b4704805f09fe2392056c0371d723aec0038eb306e6000406d810519c23fec34f902b259a13fc75e405f9d76001c7598373000213ac06d81cd0e7a3e443b18231091e38cc18180f120d1) (q (ReplayFast.packedGroup 6 0x16f4844894c80a314c4056404580be19f431c8045007a12d46a1404580be017400985310b2a19f431c85fd0b8614ac92780e9008a16ac4ee8f570661011602f894c802703e402f80cd145202bc45084dd0ace01742b28045011619f431c85fd0a5a493c0688a4900a212d462682d7062a060c00940cd808a156408280f900be165433e86390bfa0bc43968c4d0b8614b401b8249096902be289923a808b159c02e805f01f2041402282f10cfa185c31c872d189a02bc45584b4815f04640c740458cfa185c4fa80b11f9216542998513076a17d42b280571006156408592190da60ac494485a10236035c0578629054a011459680cc8217078c67d89f4820b0174072808a81f3017404585590b2a3f2433e85670c2e18e42fe83c706da00c400f8513065a14cc0e2803d01f206bc41840f98cfa15642b38fc906da00c400f8595078e144c29981c5007a18e46a186f11006170c97881950e69017e02e808b0ab2165437888031f9219f42b387eb00be0f1c1b68c590062007c28983e90a66025c0e2405f90061bc402f8fc90329017e02e88030de21fac7e4805f0aca017440186f10fd6041407c8567066e14c4056810b011603840db89e6821724fc440828e820b264c07cc56500ba200c37887eb0b2a3f2433e85670c7217f42e1805f066e0d2c298852b015a493c08582cb06820a1a057c1810029017e2ca88030c2e18e42fe8aab07e20fa432d8e03206e4124119405d80be02bc2ca86390bfa03e417890890fda16f44d981fd0566017207ccee30ace185c07c810522563f2c42641058cfa185c77180f90226217c70881051129044e30b8ee301f215640898869100220ba089c6171dc603e433e8567022649fc08281ba822719f412740f98aca19f4451824f10a5017e7718567022615942ac805f01f222cc4518891079e220a089c7ff021b00f4714405f909a231c02f888481f320ec02b81b5217e180c08940e38c7e3ef4384826d04fa06dc49f40d18c7217f49278617083e00cc2fc81a125120ac423287ec8137030c3dd408f86ca0b1c4058476809f2dec5bf865c802305bc00840038abe000a021c34d06a6013c39440038ad6183c6fd82b91faa17ec00189031f362c540f2907d03ce00740168031169e02d406280c9023e0db4333847708f2113c72b803f05a60d0402e85871cc64394493403f8136027401e86c08007183c6fd82b91faa17ec071803f020e25643e3800301a2023c0868b5908ee03e4021410d88a63f546fd87251bf60ae408387c70bf611e406e805c81a337ec15c810712b20cc2001cfd51bf60ae4307810712b21f1c2fd83310006023c3078dfb05723f542fd805d0401023e2978599038d017618a8f628087281c5ac4003820e0cc43e380b30006047c22980f9140d000e19880030f8e11dc2fb805d011e010c177408f835203940f78cb7197232fc8208cbc80bb14c4594404381ca20f201fcdfb0572041c1d7860f007e119c7ea8dfb05721f1c2fd8043023e031c029c2ad06d9010e3e385fb005a00bc07c85f90aca146a01fc7c700a6038c02e86871bf63f542fd8307011e0c441d28331035208fc0f78cbf194e0a0c0b1803f009a382c3e490e1041a08ac0868caf0966067424289a51a8e268a01fcc59197632dc00180d1007e0f140218c7916ca0fa465e837d1341010e10686e70086100465e85bd1985023e0298c5901c637ec15c8fd5066206d413e87070dbe023c0b88b650aca12a2047c08f02b105c650f83e911b9014e3078dfb05722d8419180bd082e014c113833080a72d3c029871a81c7183c6fd82b90bf6038c95587f907263d84191817105223d5a0b8cdfb05724aac7ea8cad1b6236bc1c18170872737ec15c92ab1faa041c6568db11b560dec0b8c2ef024635cc39283310a62420a071c60f1bf60ae47ea817101c60e4c1778107195a36c41d681231ae605ac10080e511a50eb63fc860f1bf60ae47ea85fb1b5232b46d88daf1b56048c8208d7300060c54100872501ba0cc47b1852f210d038e3a288870da2038c6d18003075a085c6c5417182e20ebe03d8ff9016e4d7a0b8cc59075e0bbc1d98b6524e2041c6d48cad1b6236bc6d68db3024613b46b9842902e212546c043b3805e41346568db102461c946b943af93922d948268da9195a0e046d8428b84d6182c385878f23560a2c29e844b021e3fca1d6cdaf000636ac5c08da887532cb45a08236874f40745b291bc852303bc148923e87473b5c77f81eb03de3a8c5048d26873b0e741c0837d1a450e7679883831a310e4e4d789ed07020dec7624391895a170a0d4ccb103522012198c331143207c40f78d8a87132264842435d89a60abc2de801886b70cf48664351925e030c499434f852a3252101c26b04063eea1a3c3290aca239c1a2c56b06350cd6194856b002e0c6c473432991da0ca447381bd0669022e7e486f101150cd67a9858911d50ca6476801705750c9e28488b7037a39a218fc31f0b120c9c85a88e6864f430c7ee889f064e13ac0c7861f06520cae0da827c86530b542b386ef1276245486e89e8864f42d4468431f8c66437a18dc2ef06270cf40a0c1bd04fa15540a0870685df23ec47182ef08220242177c56511fa0bbc47f8109002e461c47c42efa30e23e400b80910b12142c0de90d485d306fc2c8888485c70ce48d7405f836a) (ReplayFast.packedGroup 6 0x1a60de8069011a164407dcbeb1e0a1e32046c0fb0cbe02340e281bd06b602ba0e2c65f015e1b9415b88d509160d744ae40fb8cbe02340de851d038e01a428480af0abe240c49688bb0c1603ec0ea87910a7a0dec73240d38cf6183431c85fb071101a62af8003011a197c057851d14aa25840df81c703a209840348e7b01a62ada07ac69517cd02363068599035a013404682d51c5603d42d985b512ce0e340ca818318c606be0688198811b06b40468967035d023628e8087011a244444e865b119a2e4a0d7c65f035a02bc1b7851d1f92040e02685990ede06543f58427046e12a48db8aaa809b18349588103009a1f2c4b390b70195014e7e4863926ce014c93241ad86ba18e401e84b5188d06a60018c9082e712148d740af818a02bc0b981090ad62b9c8b18adc83471e248b841738ace067c545412d8b1a09b42a140c188820abc269812c815f03040af80af1421057e1368127a30e0afa060c0170ace0302067c1c7060503268cc898a818b03140678aea818b031456f9187019103f68c3827d081241ca07dc1d5117606f465240cf8aca031456f40c9802e2b5a062c0c50ad60c4c54640c595d602be8c384090b96188c31e80a9960e1ee2053c8191672084c73840a585324dba051c0d109bd02160de8b04810712c424b408196120c24578407f971a2c5c0918b6a801b248c00688db0b1a18cc31f8709234d003603f807d124618cc00688f505aa167c04081b504fa1c1c384875d0c7e162448d85fd008e159c345865d122a12c47dc890e8103248c31980811302246a040c00d11ea0b5403f810700fa011c3458c4d0ace1bbc7e8855905de245449d83e307ca35644e48eab197d01fe49189090b16173c484833f0672246c2b388fc80fb005c48d81bd002e246c03e8909173a248a03ec32900fa236c132892280fb12cc03e800d11ea0b542cf8107010218ec572812900fd020600688f500fa243c0a390c10252232c03fc91b037a2dba03ec3291246005c48d850b0b1206d4698404d888e166404b8d4a801b0ca41368307058a0c1c0c7810710f6005c491858912350026004800d010a020c613400d83520134456807d0c4e00343dc407d88fe06a2026c1a9001a1ee47f480cf1191003638a8200801306a4004800d108e156445f90c3035e0204041871505a22102006c1a90c0608fc3114009801206a40d7830705f6002e00b8044801300243dc8715052100260d481af060e0bec31186270c06211c06780090c3e057a004c1a9035e0c1c17d86230c06211c30f80a3001a02a405280a70102020c02680af04120314004835f001638e471e8299058a0d846fb812107d5002e0d481af060e0bec03e8649003500260d481af060e0bec311860304fe0214041800b200e01f4324801b1f4238340048ea6801706a40d7830705f609fc00580a70102021403f80831a9238fc71880fb1f424b0c0eb8e3b1c7a390434786e8818b06a40d7830705f6188c30188470c2e02040428083018a032417b85b903be06b407e8e3e815f06a40d7830705f6185c86e80af024e031417b81ac824f401c86e820b209200b494082b0815f437402681a90c46180c42381270c5a02bc7d090e7220d02be0408085015d049e0d486230c06211c0408085019216e407e80af9c5e39140f58e34809b06a40d7830705f6188c30188470c2e013405781a321ba4a0c81692f1166a089406280c9035a198c07ecfa12266441a057c67d015d006e803801b146d02be0d486230c06211c31c8081010a01fc04185b700fa2ed46a48e3f045631e41dd407d835206bc18382fb0c46180c42385b70c2e18e40428083200e1d9407e82c7005e114c7d0836718361f52026c1a9035e0c1c17d86230c06211c30b864d024e40b40b98653035206bc18382fb0c46180c42386170c7201f4040808500fe020c6a48e3f009a0f7405783b8819f06a40d7830705f6188c301884700fa0c245af84d9063215cc26b814d019e40c40fe41af835208fc15081af05a60ae20d7c1a9059608fc0d780c3038a3fa414d88c885970a840d482cb037a0b4e0d4823f1fd20a840d788bf05373cdc14d42a1847e0a840d442cb818608fc15cc81f0c0a188c0d442a18ab20a6e8be8846852342744204287a31a20ac124c559251d08fe3dc86d9178d080684e884a838b1b2c6298bc0835f020404181af038a218400b81bd10c907168c381a8835f1a6441641a9810202145e386d70ece1c4c5dd81a9213a20e20d4c1a9178e438c36d41a9838a06a48aa88588353455418481bb035219ec3069155035e20b440780ab040107160d7808101060714425886b22a60b420e2c1c50c62020403f909d047e21042c48c56847f06a40428083178e1b743cf90f30ab6211a0e2c1a9010a020c0e2420198e61f9a0fec2f9032a3f0a0f3c79f06ad071638c879f21e6157c42341a9810201fc0d441af810201fc00181a990a22c9484e41a7860606d42e38ac70b1e45720cec2b31021060648a8c5482e30bb414d411f89620bfa089c2f50b3223ba085c597214904160d3822e81f3166441a40e9807a3dca068d0e9046d03362cc8a22815f47fc1db8415015d02c6138861d007a02c425040af84e209cc01983690542145a02ece151405011602f8fc90c2e03e400991e1008a014626e873f1155011602f801300ba022c02280df00a2))))) (q (q (q (ReplayFast.packedGroup 6 0x2e405d81df0602024c0a182690355024e00a8853119e231c03b886e80f3005c0178565008e020c0da85670ab202b4134827300f20d640a18093159a2aa457f82e28127005413b87050f2a047450685a315922bec86b809282873fac02f411d8c0e14e42868a71253e28c2056c559008e020c0e0803d11721594017859d0356498c0c2405f834e2762023c05f010606d405680470a5a07040e185fd007a04741348e290b0904767f581a681ff14c4009405f8aca020c05680470a6214b40e081c3036a159c00b85fd00be27fc07f8013146903fe0dd88530cbe493c2c28a3904d211f40e28a1680bf15642b28015015a00bc0418531036a159c00b90a30e0a1bfc3ca8f4b00be290c5388a630a1a0ffc47a80ff0c0e168c8da88790a7212dc08e40ff802e004c53a40778c0e081a02fc565010606d48518fdd0e5609b405680470a5a07040e18567002e17f402f924f147249b457f8076815b15940178083036a159c2ac80170bfa41f415e800105f600540ea899d007a263c136870324de2acc4d580f323ce0712041c0e90106026404380ad137218a42b380ff0ab21462056c03d01060f9407f8087111200bc2b280ad008e1564626864b1ab206ac0b68c0e81ff020c02385fd01fe00f42df40ff8ace1c9c2ac859d01fe356432588b481ff1594056802f05f6156400a80170ace0bec4f48aff23ce491c0a1937c815b03fc33e8083008e159c2ac859d0bfa00f430a8053015a08d404b85bf072103fe041801700bd03c627188a0816f19f42e140838ace020c017801701fe063a041c0ad1a2e159c2ac851503ca159401782bd015a1c9c67a4077838a0312017c0170b3a17f471582d50d16020c0178077016e03c40b884b5028903c62ce814d20c203c459f40b78b3a05348308083016e318c04b90e71fa214c41f440b78d1616742fe82d5008e19740178e2b00ee053483080f10106005c0b8823d1a6e14541598a0f133e169c358818d204e4da203bc59d029a41842d0802f0ace03c42b280830d160b5400b85fd016e10640b08047114e197403b823d0a2a4bc437781b503320acc7cc41999a6e264416c81e10f8a09ba0b0c81525e2027600e809d01a105362b382d5002e16740e8851502c2241c0a680b7041620520b0c02f0d160b542ce85fd008e06642df82b302c106660e8851505aa005c2ce85fd008e16fc0cc8232829b159c00b84c6822f037c819402f840a00bc0238264805f045c8de8205163200bc0da841d0ab235640788565002e159c0ff80830d160b542ce85fd0a3a19741068d3714be0b047af817d02720f540a6825904722bfc0628d1f1be212546688e3703de391a11cc23908fa26d433283a2847313cc6da877a841b00bc128902d040b045c8de81d10a2a00bc00b856705aa16742fe8fd10a6617b42df8907041507462988fc11fa1045e2b2811701e200bc1298d3702da0c1208fc7271fa1045e078802f0ab2094c0418017022e26341424117858238ac52f8a0f02fa047a08ac25322e616ea017c59d14461bbc2b3853101e215942ac82050b3a0b541198727036a005c0ff80831c560c1c2fe851d041a011c63185bf20c216842b8909b005e25ec52482490832045c2dd8239055a17fc2378ba3031a048412c89c913c209ec5198a050506074408a86210d8a1f04349877f04ce108c27b427b89122bfc1ce84bb13550966110825915fe466499386ff002a27fc3858af884b326d4137915b2619092604180f10b3a17f416a8233008e16fc83085590ae2005c84d8565049100be2ce85fd0ace0b5411980470b7e418400b80f1010615642b8909b0aca00bc1d38249889234dc94682c08107159c345859d0bfa0b5431d865d010603c412c87f1050e092212cc68b0b3a17f416a863b0cba0a4412c808304f50a4634582d50c7617f40418017019a159c1488253120e46f2148c5670d160b5431d85fd010634dc07880170b3a156407c90610ae2167400b868b05aa18ec2fe80831a6e159c07c9061019a1564078829109b60a12148c59d002e1a2c16a863b0bfa020c69b856701f241842ac80f11c56494408fd2c524f2032a07cd20101ca001c2e0928d031903c634580f10eee03c42fe811f05aa0bcc2b3827b01f103c671586d5002e17f496082d50b3a12d4631809701a2159459a80f0850f2ae4377427b966a40b41d042658d16167431c863b21f201cc143903484c320fc0fa423fa3aa317c86741039f9217ec01e8ab302050896273875b2601087e57d8969043e06ea109c25b268226e2094c4b3008e04a20d3c2130d12069c11284b30876165c7a18a4b0586131426886c30329089611f8261044a3fa4313848315022af455342618426005c3138483012108fe2b081a7844a084c00b86230c06189c7f48b03161a28bc2c48855044a188c3018fe90426005c58185c90b8a090c06281a7109e3d0a112c213002e189c06084830211084e109822484572bcc620896a844b189c31186031fd2187c57f85611089084e31386230c060114109848302121584576916315e9084e23f8626841312042e285d120e9027e2fe85e68013002404f420180121bd20fec1bd0242147408481fd0f723fa457e862683fb1e147ee86cb214627f20efd0ef03c5075e19f81bd072903c606b80f083a327344ef87411385071624c827a811b2c245788229144d) (ReplayFast.packedGroup 6 0x15e40078c2102f63182052c0070081013e03085fd014a013a06dc0610bfa013e1a6804e814b01840278c810bfa420c32886530cf201841bc80410ca6176c2f08c9308760f4c052847709563d72052c5bd008210342ed80270202414a020c5db0bc20104238404f85fa0e041bd8c688083010409b810f00c2013c08980a50bfa036c275843b088e0d340a183810bb6178423a80e51705050e2de80d500b2176c2f08c9d0482101c23a8133069e31840b3866516ce080206dc041014a044c08780db009e102c0a185fd0bf622a20a1c0610bb617ec2f0836d08ea153c0958381122a04bc5c140db821e02942fe8f61064646dc0a14041821e018408980a50bfa195461f837b01b630cc1a68323044e2f3421d80430081050e2a78108826f326c0878061022602941c0837b18ea320c2058227259e0422087c5db0bc211c41c580a481cb04bc083404f814a044c087813718aa013c030838106f63124625840b044e4b3c67a404f82d60394220804f032504de09b804f0882039432a8649062e05dc0c641378bfa17ec030804f030210ec1a6813718a9013e32986550c921944027413787023122089c5db0bc211d40528113168e2cac32a85fb0ca22c5c077857b21922c4c11b8b21042e1f7c164844100c1044e0898b2e825707bc604412597ee07bc616410f8bb6178423a40b98a8e15b2052c5db0bc202940878474814b029458d8b170256041a052c0a5017204e40998b6a8173194c32a86490ca22e7c027c12b009d02962ed85e108ea11c40528c2916f603bc86481f117a1029632486510b86029408480b9023b1efc5bb4113825e2c5a084c10902262c840f78bc4822707c4315410996562f340f68bec817717f432a8651034202ea07fcbcd01aa17ec0f7806f178a04840918bd105820a645ca40db96560e0461840cf83d62dc2020c06109064c4201cc039166e010459040bb8942071a05cc5fd025e1ef2053c5fd070a1ad201cc03b00722f6204dc13716f5024e2fe85fb038e0592048d26f01864522042c5fd0f76310446b4067969a2dba030c08500c2019c04880931faa28fa048c09100c2024c4fd409180c2019c2b2810901223f347ee872b24da157c551408580ce157c03089a9010a28fc053809101362a8c13582df037a1c0a030c08500c2181c05c80670aca02440de91631482449c4fe40b980ce159404880610a6a168c94e89fd037a4a7a030c067056a026c55380610b12068c3e740ad8c0e075413580ab85be0cca054c2df0df9029e2b280668137067c03340938abe019a042c00300cf019c042829d00c214740618109034e1ee43e187a30b1207f455382ef030e290464389fc810b019c049808500c2026c0d387b90f46029c2c691871291029e8c38a928137019c11086050c461ee47ee91d51251024e0428013012102160338061018602a40d3406780ce253c0db89ff110a1634552406780262a94048858900ce27fa023c0470126000c28e8109067a015c57d90d7010a4332049c0470d02015c30a856b03ae2b241258ae7049e28c2023c51d0136029c049863d0a3a015c53889db0cfa3eec58386ff0e560c2c16c88af0eee005457380470e19029e049863d00ae185432f80a715f629c4583867d0e561dec055830b001a0b6433b84b709e211f465180af104628c2053c51d013715ac18981088127024c0de91eb1911024e38287090f1218fc2e681bd0a4501de28f85ca80af01dc02b82bb21a2069a044c61f04ee4c9c38491e71fbd011603b804500ad01de02b807709b2185495888030f96165c1848195256610b203bc303036a01dc00b8957041101de012801700ee1cb448840778b32015c401861525621364065849f088e2d7c338801880af009417d40478a121434582402b9032029c1078d5e804b00940178046804b011c00580470ace011c02b8125004a18542fe8fc9005601dc30c86d480ef011c02b8089004a0cdc049855900ee2a143104093942a187c89591e71102163479d40898d0218e4221830f16bd01de3028603132626a202bc047002e011c01285590016159c50a8a8f0df64492023c047011201dc0238057018621b4061809b0c421ee47ee915080ef011c03b8089834e035c3dc8fdd0107461c03cd32304f901de0e980da808f030402340578ac2011a021d1b70085011e601804700ae22bc0e985ad1536184c18180a1205a0b542cc91bd1062044a02bc0471806074c2d686130d0216dc01340479e6e300a015c63905460eea013c6810cea133c2b4402589ba009c01587ed018600941848303036a4c9c4e891b1128e472a015c68109620bfc04485e10bb60b3c25386770ad242e46314027804a092c06740258bfa1a041238b31004a137439f824b00ae356c0d28a468047466485189828027009c01780830a62005c011801305f5008e0138017005e15642b28083008e03fc00a81b520fa0af400081d5131e26dc01189da804f15940178083036a1564013907d057a0bec000801503aa277c4ce929f131d009e00b802f0aca011c041852d0382070c0da8559004e01e41cd802b002a39bc04987050e123f743cf863f0e5602b403b8acd0b162c4203bc0b9156a01dc52640b9a4da29c2056ca31146a2ad45054093a14628c451a8a0b156a162c0f3402b836a17f402f87b91fba09dc1348b270fca0eda013c0270056)) (q (ReplayFast.packedGroup 6 0x17c69d80c4806f00ec0d38d3b006e12240574037834e1f0c39887c10efe34ec278830b018a12dc1ef402580aa009401b80030072069c027895d0f723f7493381ba804b013c0018039006e0094062801700b2069c3dc8fdd2392499c508404f800600e401280c5009e019c18181b5265e0172027c075009d019e03788c500cd01d6001803900de04a418181b501f901be02a8037000600e40d38025018a18c43dc802f160e2b3a033c00905aa01540018039004a031401b8da1246a0b642d08599005e34dc8de82b321163d7c4a984fd26762b3a02cc95f261224e202ac003230e00e2027c0030072057c508404b8aca284201cd1e3142e00e456e826d1f7a01262c48ae6807300bc01c40418c0e1fdc00a847d0aba018201cc039002a258c01b8a1700822b7400580c501d62b9a020c039002a258c2c881bf029d00e64b18a170ab20ba456e4037807200dc01dc0c3237e26f201cc0370006270c56e91a115cd00de01b80390006005c56a802f12c6270c01d80c50ace1824030847d138609ac7dd91af036e1c1438386ed0f2a1d742ac845b002a26ac2e981f506ea14f201dc02f12c6228c30a855915ce005450b850d1f92009c2d08aca8073000c017896313861b8c8f1824c806f009406286010c6200bc00b856700c200dc1358126806f26ec49689c10912406201ac565121500a613f82fa801300240148037006a00247ca8b7a806f192432890fa805300240148a09006e00e401480090bb617841c78fed001217f432a85fb0ca22cb4083823700cd00e601480090276038432985fd0caa17ec328803707522cb403a82c501420e5c1f84037805200d61538008805300a400485db0bc20e3c01a847716f603bc96c403581360022014c5bd18a200d4625802918a900d66288061006a0dc462440358012194c2fe865100920d341a983250e4e0fb2014c00901ce0e3c624800f86fa0182004c00f006a176c2fd85e108ee002414a8311057900265978c29001200a2007c00f00120494599400f8caa192400787750b6a00dc18b803901ae016201cc0410bf60b0499a876a806f00242f185fb035600da007c00f0caa00d42fe803908820e64025908700aa31b49aa8b7700121f3201cc00f007600d42ef85db0012158402086530bfa178c32a85dd0c9219442f0803905624bec0bc811b009e2aec21c89b306920d0c2e1803308360eac98c811518da06ca02cc0090bfa071c084404f808205e400786490ca2013c2e184450319013e01d8035001e010432985dd083616f444583aa8073195401a85db0c9217ec2f08039062e0b0409984768077010401d80350bb6178424d403b808205d401d804b8012042201dc6530bfa178484384ab12f500de9a782bd185200a60f78000801300ec01b800f0012111401a85db0c921784112856103d200a44318432807700dc00780090872110402080350ca6176c2f084771eba15840f2802d006245bc25540398bfa17ec04840378caa194400785611ab202ec1178009088200d42ed85e108ee4bec14c8c55010a024a004c035001e0dbc02084b70bfa195432486510b86158435985a124ae22d46ac822f003a00c401b8b2117c22f345ed8cd917922f4402c83f704760a641498b9517aa058c170800920b60ef41aa8ffd17b100de2fe85fb007100d60078041096e17f432a86490bf6194401a85610716170c2d080370d663564590822f00732d3402b807e806f1924328800f0716170c2b08041006e01042ed85e30e7600d432a86490bf64d3c18b9351058100d6007838b006a219c61f800f0ac2192432887f3025500d600783870bfa00d401d80390fc62e0a01ac00f0ac24cb43248651009617f4027869f0d7a00d484387f320d2047201ac035001e0d8c32486510b8616842b08041096e17f432a85fb00de00dc7c28777022a08bc5a6807fa46a05a2037c035009601045b78b95024608c43ec8bae809f003c1b785fd00de0484091807f17361ef40f880fe806b192432885c3001e0e1c2b0932d0096010420b836f0bfa19542fd80350d66356412b80a5007208bc3a885bb0d46015c5a680fe806b003c996836f0bfa013c3a886a3006a01bc090807f0f7a042201ac0350071029600783870ac2192432885c30082105c1b785fd0caa17ec3598d5904ae4d841178c4f24a2015c5a68be117ba2f62027c00f265a0dbc052804f001e0dbc61d92d5186d00d6328865307ce17f432a8035007631b43d28b82814b30c40f78bfa809f07bc60092d51809012e2358040801f0294025800f00c2013c1bd838301b610ec63e40a5801e0184027804b014a13fc02040a58c921944053404b801e0184027837b0082176c32486510bc2029423b804b014f170c0738c6e8097003c030804f0bb61784020837b014a11dc206838100962e0c5bb8227259e033c5b7404b801e0184027804106f602941c085db0bf6178423b85fd102624546e188810096029c09c8c48814b17ec48a846b170a04bc625404f809e010427f800f162e2cbc2fd81391229012e32a8651009643d2027c00f00c2192432885c316860ddc1be8b3b01ce2cda007cb470bfa013c0078c710646278c5c6400f987e013c0078c590a9e04aa007c041009e01841bf8c93014a11ac5d485bd193a090421f83bd01aa17f42fd8c8b063a15b42008041082e14d42a78e2d1812) (ReplayFast.packedGroup 6 0x1aea016c61d0aa6107c016861b03ba00ca01fc099007e1dbc0f18057007e1dbc91e80290fca01e40d387b91fba046430e86d3204e17c413487fb02de06548bc8066813300fc3b78057005209c404c81a1247a1b4a04cc02904e200fc3b787e500f200f4181859f01321eac369409982da230201fc07900520acc0c18099003a09c47f38d59099600fc363409980520acc03c81190152153401e83030b3e026411b40a980520acc054827324e902a60be80290152015c08c861d006611440e583031472480a054c10d00f3015c01481a70f721b6403c84b7202e009431a80a9043a1e6a054c1a70f721d5c09881a70f721d5c7ee80a880f301e401440a98d1a08aa03cc1a70f821dfc3dc8fdd00f211fc278402980ae02a40c380c3005227544cc8035015615844e740aba2fa34ec4c440a9a30e030c8df89c6814b015c241806106420d9c2b740898aca19ec1ae84850006157c23e83130112259452e891303e631cc4e3408da0e20dbc01e8911020606b2044c56515d9020630a8e6b00a34a142ac86150cfa002c31d8051166201fc2b38e52801302940408a2704da2bc4004800d04f202a43838abf0dbe1d743bf82cd02b211841e484f6801302ac04680610012289c136808914d62c24318863b10263ef41478a3b0962056c16a80ae811b023408c80ad0642113c05540ad811a02ac08c80150c3a289c0048b0926da12dc85386ff1e9646d4582408d8012289c58489d30c120b940468025015a00540ea8202815b289c0048b0913a60b94136844f23461c3c190408981760026004917f0149002605580090e5a022202ac0ad239e4742010c615049d00265828a270012009401088bd0daa09b40a3805509a6205c4b882d500ba166440984b5038a06d498d405584da002401286330fda2f9c5fc89d3002a0b64305850d1bae1c5c22687a6801322f436a80b31f92185431c844f09ba091c5f3805500123b7a010c8bd0daa02cc7e486150c7215840108025089e13741238055267a00260048cf2804322f436a8561002a143406086150cfa124405a8021096e19cc5fc8a270b420b64136857f03f225fc02e8c63096902d636a80b50b0e45fc0ad82d518c6025c068820a804314340608af1092222f47e486150c6600843d78a9f0eb21e4c01385a1240a1fa44e9819d123502ee5138893161102be2cb868b007102b610d81590db61b7c7d6872f04fa0864186408189d6161c055863b010212bc51390a70dfe1c1c7ee87130dbe1cac887926d027e29ac5eb8157008a08544b840ab804a208c51340a984da09e4383877f0dbe2bc44118153004a04fc67484b7059a13c2053cf2f214e04fc37f869d094d02968968a268143166427d803b003246f204dc59f09660112049c9db14620b945884091854a0e64030400980120a8a044c0091565006e004801a80a7002402940858012041203fc009055901f6004814480eb00243d6406f80122b92034c00910fd019e004890480bf00242a5405d80124b0202dc00926fd01560048436809f00242d4404d80124702025c009164d011600488ca8077002427e403980121972016c009005a493c140805b1ef500de2588024806b264c0304025806e00941ae80c4804b00dc00b803b00722b7401a8685009e157c56c860b03aa09ac0558024807300e401d81bd008a012c07d801480970c4c024c56100c101160128039006a00dc34280690abe03143188045015226fa022c037006a1a1401c832702aa2612012c039006a00ec01b802514b21a144cb80170abe294c1938a54807300d401b802500720114342804900961644529823f1379012e01c8049006e00d40228685004a257c496894300d2157c06280ad12c1012601c8565008b00ec01b89630b22012a01cc03b004a00e452c8055004a162452b4039807600e402280488073159401b804d006a1a1401c855f15b226fc2c78f6b118a2aba01cc037009a00d401b8685007202b44c2404d818a01a40268aad0b162b6a01cc037006a1a1464382dd0c0e1f847e284b71e8600e4027858f136100e630382dd04da07541994035807600e401b807d006a00e401d8037068a01f202cc33d00c100ee02b803b00b2069c0628d3b008a28440d387b900ae03143188b0680b3069c3dc8fdd004a429c4f2403b806e005c01d4039a3e600e202ac56514a5013e2b289bc807300e4030856b007202bc0128a591126285a025c01715b9011600b803680730484083836f00da12144ac8cbe806f013c0628045007200dc4498346806f013c0628039112606ec01b8039009e0314025805500c206f490483ca80ab15ac01b404b9126012a027c037008a159432f8069015e2b3c48583ff0095011601c80370aca011415589bd04d615942af8ad90c16075419982db0095011601b868318e601147ee872b006e01a406280390d9a031401c926d130901160de80c88073009401b856514a601a406286311302295a01bc025006e29448c38a58806f009401b8ad505f6069c022803901890116022802505f6069c3dc8ad3159e162476081ba807334ec0dd4037806e461c50b403784da00dc85187090f8600e40d3803b0ace022201cc03700722214024c04915b900de01b818b0073156400a8039018a19f4573850d0c2a04b400989628073321c16e86070fc219a47e285a3220100de01b855900ae))) (q (q (ReplayFast.packedGroup 6 0x157c2ac832f0012006c31985890a16006411980bb22b900662cb867d0b5a156407a85c30ac2196c00c86790fd500662cb867d0b5a157c07a85c3085e22bc21f832f0036156400480110ac20bcc40182bd0032096c015822d0822019200cc55f100622bc17982bd04aa156401e81c719e900462cb88af01ea16b433e80870abe18bc07b85c30fd60f5c179825504a20af42ab801a800b1a2c71580050022026c21d810b003e40d404b814b0031007e00280110136166416a806f0d1634dc039818722e64acc0838b510f8d00460028011005e1664031834d003e34dc06681db008a0bac486401f800a06243458599003e170c2d0802f0022018c00482d5102a07e4795801a803f001416a8599088e205404e8b34800b0044014802f00120b543458599000a018c1a6890d007212d400f85c30b4215b42a2844f00361384042401f800a004434582d50b3200bc1a6802900c6243401c84b50b7a2cc40088005003e03e469b401f8b7a0044017856d000a1a2c16a8599069a00a4031890d007212d400f881524b217041ea8021009a2cd2010cbb92679007e16a8599022d00162cc868b05aa007c0088029005e00840028fd1095200b425880250c6a06d4004915f003500b601c863b2299001621782d50d1616641eb83e300ba00e431d8f6500e600942748004803f004416a802f0d1616640218031003e12843088fc10de6170a014c2d5005e1664014811e8043170c05c80908023006c017800905aa1a2c2cc802d0872170c2d0801118c6024c98d4011805a0044063868b0b3210e42e184191a3600d418882d500423e641d4803e804300b421c8011018e346c34585990b86106c111802d00221a2c2cc84390b86106420d80252272008201ac2d508721a2c01785991a6e01cc01c809b031a04ec1cc83e506921842008c68b0b3200b421c85c30ac238ac01a8253050a004430a8574806b00bc004802d05ce1c1419586ee805b00b48de8445006a38ac035403585aa166401691bd088a20540fc8561005e00241228411015d00b62cc8035030600b201ac03502da0c44345859905aa38ac03484ad075203b401c80a108d1024e0fc815080d30b540c480dd035e20d201ac5611a6e00d40c1925101ae0b0201ac599005b0b540b04021889a18d401780090ac20054088841100b5006e034802d0126008444980348013006c00440c18036087a05fc01b01c502f600d8274802b006c00a40bb80362d3205ac01b22fd018e00d8062815f006c52240ad803628ea055c01b04bd02a600d91f8814f006c8ed40a58036209a051c01b13dd027e00d89b68133006c4ad4093803629c2047c01b13b5020e00d899c80fb006c4b440798036251203bc01b12f901d600d89cc80e3006c53a4069803628c2033c01b1415019600d893e80b7006c4c740498036214a020c01b126500d600d8b10805b006c518802d10460092016c01b0c7600b416a802123f21a2c0178599001200e42588ac922fe45a2016c01b146225e4006815b001206fc85187050f1237045f5833d00920052006c01b001a476c518826d004247e47de400d802e006c518802116222bec00689db012618241148025089e12c4053400d80362bec010859b001a28c458882b30c3a04644118041004a159c31d844f076212c403090d7014e0a3c16c833703064a642ac8213013e4a9c474400d803628c400d800d003609b413c87070efe1b7c00b8afb26ca208c0a9912d09e2009409f815d23b5008600d8a31003600d44ed802115f600cc0168a710d0215642b3801500c2182c23e8fb103aa00943be8202806b002c019c01b0066006c00484eb008d00ce0108afa805b006c5188615214e208c4108fdd004a04fc395906d09ba296c1854021803628c418480250cfe0082014c7270145006e01a803300364474014401b803600b4019879b0b1a21c2016c06512ad006e00d8033005300b4892401b80661f4401e859900363fa43dc8fdd00ea009430090a70c4a00a419a401b80363fa43dc87010375006e00d847f05f60b5434585991fd21f043bf87b71e9613bc012863b007212c418180cd205a13dc12987dc8037006c012863b089e187401e8599010a00a44cf805a803712ec246801b063d015e22b80f1019500d62b38034809f12d401c40338066030a025c59f046e193c144403f81da013a01dc4a5004900ce0d387b90eae3f7403b402d80ae2174014c01b006613ec28084d109fe00a402b8187048605fc08c861d007600b42cb803d1e9e013c23b8297207500ee18181c7007a166414b807c806700a400d8187183217bc396802d0b321a2401d81cc805b006c0e380650605006e016803f0052046403c8033003617a4033401b82fa00fc02b80290232048414f80691c2e3bb42a0854f0a92012c23c8f0f00363c647af8e510482101478a80d91ffd01a60ee829f0232187424180a500c202f4985836b08361034047807107322d6c09e834900d100ce041811923e21c44019924a81070bb427a4079805a00fc02b802902321dbc91e92a100cf0c8401a403386be02fa016c03f00ae00a40d387b91fba046409c82b3010618742a987e50ede48f489a81a70f723f74016844f26da05bc0ca832b00cd00b630e802d0bee2024969402d9d9e1dbc91e861d0aa61f9489a802d003a186c019819102de0d7c23c403386be) (ReplayFast.packedGroup 5 0x4c2b38029002e00dc00d858d00ca1c043ed800b0ab20052005c5a30a6a002c8da8cc7096e02f43e9803a802f005c0138064802f00a42b38017004e01f444084128053000403b80278b1a006a012c06500f2224c03b402386e20182010c37700c1007e036806080231214030400d86e60182005c44f0049001e00980b480030004008800b000e15ac00d800d0011001e003800b06ba19f42b68c731faa063a008c0010026001c0118633004e0054004858900420044014833f1bb100460098009002212c440185990202007c05b80b3012e168491186cf0ea90086009802b004e00240119161036a00b42de804b012e0082016c02b0026009c003856d0b3210e405b402b86ba166433e8639007a013a014c15500cd009e2b580d700261664003835d0cfa18e401e86f1188e2444058810301a641c425a402380260d7433e801b0ad60184023801b144a2bbc1ff8c731231008601e89110115007e30b8e6b1006015a008c04900361044004400d81764582000c0010c1a06a4000867d1ad604ec000856b0c1a001c02980610022159431c867d0d22007c04681c71206003200fc07f24e100460018000801b02244f44001800e19f40008f9b1e722e42000c00d0026001c00a800d000a0af40008011001100662c4801a8023075402d8411011d003600d8615000e005433e800d00ca01040ea860b0022479410140118c2a093c26e8024801b001c00a850d001a165c00880a500b62b040a480830b4244c4013840d20c1004600380150cfa182c8ea87050dfe1e543858fb505b23ab4902400d800e005433e801100ce027c00c80f3057a001404c91d50e0a1bfc3c4870b0372305c00482d9001a185475681488033001c45840118022004c2b3806106ba001c19c8019002a006c286801f00ea07644c3807d0182182c0b99307102e098c12e81350b4a3ffa00fc0110ace018400d83cf004a0044009808080330044009856700c20d7400d81b700fa0f3c7e480510049004600481bd0012163c0038015235a002445b90a300b5001e33e85ad17ce22bc0088559000e0bc42b080610032157c0558009038e02ec5988033004a47fc28586cb0f061e2c3c687990e961c24011833b073e07ec73b83d1042207241a84019800e157c0024007802219f42d68559000e16642af85c317ce0d742b0925901be00240199161036a03a2003c5610032157c0e380bb002201840038a01015a39fa003c55f017600440e38be7000e01840fb854f19e900660e388af17ce18e42af856101760b1415e8061051a006409d89e708c6017a00cc0110ac2001c5f340118022165c45780f50b5a19f42e1842f087e)) (q (ReplayFast.packedGroup 4 0x168c0038031038e00d2007c5a3000e001401488d9002e1e1c48c40078b460014003801706362462003c0070046003a003c01d003e00cc00c81cf000e0d6400b801f0b4600bc16e8261037a00b2017c02f0b46289423b81bd0022112c02c8196803b00147fc807b165a1b4400e90908067006429b801119d9006601180050a6a168400882a91a3a49c48268cbe801f14d400c80052556422c1d7800e8047168c011800b006500d600f896f002206dc6ce8f9519b900ce00b8a250063142402c85548047005c2d18031005a14240de90a30e0a1e24011852480630b647df4019803e0062010c021005e142431881d505161e0c1e6802380160162010c5a303aa066c00b802c800f0a640034005800a001a007c00f1e463c9c0118f1e801f003c790800d1e39003e00780211e35000e0019148800b0adc002402f8c1e0012016c00314d100ae00188f08053000c47940278006299a012c0031331006e0018a6c8033004468840178aca0012001c003000900562af8004802701640a0400b8ad60012004d0930129001e6e280058002002400280a9000e02fa004c009000201c431880070c7e1c2485380a280130004004800b01520152005c0010049002600080a90b32001c3d7863f1f5a09f401e81b0800f002405380070013002c00c80088017) (q (ReplayFast.packedGroup 3 0x2c0a004c003001d001e003800b0025001e0018015004d000e00b8009000600647dd87050e0e1e543ae80010036001c00581d50c160032004c0030032005c0128005001200aa006c53b0a7e174c22d800d08bd000e00c80170002007c008800513aa182c0ea80030405004600f8001002e006448e80098022002200fc019003e3f743ab8fbb04f2429c2eb845b004600140104023802e262200fc0070c0e005c00c87db0cd20b7400f800526e1007e00f802180220d1a00fc34700130024005801e803b004400f80088033002c018401180160042007c015139d001e00580170b460084003803113a1001e0058017001e) (ReplayFast.packedGroup 1 0x16005c00180130002001400e8015122d00060098003000e00040048015230a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31373 : (runProg 6 (evenMask 217) (s31373,get4 s31373 0) p31373).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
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
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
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
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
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
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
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
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h14 h20 h26 h28 h30 h42 h64 h78 h80 h84 h88 h90 h93 h106 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u42 (R u26 (R u14 Z459 14) 26) 42)
  have u16 := (R u80 Z758 80)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u46 := (R u62 (R u42 (R u14 Z2367 14) 42) 62)
  have u58 := (R u62 (R u57 (R u42 Z2971 42) 57) 62)
  have good : Claims4 f s31373 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4228,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1047,(R Z5531 u93 93),Z1047,Z1047⟩,⟨(R u7 Z1993 7),Z6426,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3019 57),(R Z7204 u88 88),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4506,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1353,Z5662,Z1353,Z1353⟩,⟨(R u42 Z2255 42),(R Z6638 u108 108),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u126 Z3294 126),(R Z7524 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z436,Z4852,Z436,Z436⟩,⟨(R Z1603 u93 93),Z5855,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u80 Z2490 80),(R Z6839 u28 28),(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3564,(R Z7735 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u80 Z794 80),(R Z5419 u93 93),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1833,(R Z6136 u10 10),Z1833,Z1833⟩,⟨Z2743,(R Z7055 u10 10),Z2743,Z2743⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4354 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1101 u30 30),(R Z5570 u93 93),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2041,(R Z6478 u108 108),Z2041,Z2041⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7279 u108 108),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z297 u78 78),Z4642,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1379,Z5700,Z1379,Z1379⟩,⟨Z2332,Z6708,Z2332,Z2332⟩,⟨Z3352,(R Z7561 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z546,Z4897,Z546,Z546⟩,⟨(R u1 Z1674 1),Z5974,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2581 u52 52) u58 58),(R Z6874 u108 108),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3609,Z7777,Z3609,Z3609⟩⟩,⟨⟨(R u65 Z840 65),Z5443,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1885,(R Z6196 u28 28),Z1885,Z1885⟩,⟨Z2825,(R Z7095 u10 10),Z2825,Z2825⟩,Z3809⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4399 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1139 7),(R Z5594 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u120 Z2073 120),(R (R Z6520 u88 88) u108 108),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u126 Z3195 126),Z7338,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4702,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5742,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2417,(R Z6745 u10 10),Z2417,Z2417⟩,⟨Z3425,Z7599,Z3425,Z3425⟩⟩,⟨⟨(R u14 Z602 14),(R Z5234 u93 93),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1735,Z6008,Z1735,Z1735⟩,⟨(R u116 Z2642 116),(R (R Z6897 u10 10) u108 108),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3661,(R Z7850 u108 108),Z3661,Z3661⟩⟩,⟨⟨Z897,(R Z5484 u117 117),Z897,Z897⟩,⟨Z1928,Z6284,Z1928,Z1928⟩,⟨(R u120 (R u116 Z2921 116) 120),(R (R Z7120 u10 10) u88 88),(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩,Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4443,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z1193 20),(R Z5634 u117 117),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R (R (R u42 (R Z2162 u10 10) 42) u46 46) u58 58),(R Z6586 u108 108),(R (R (R u42 (R Z2162 u10 10) 42) u46 46) u58 58),(R (R (R u42 (R Z2162 u10 10) 42) u46 46) u58 58)⟩,⟨Z3229,Z7494,Z3229,Z3229⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4813 u93 93),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1562,(R Z5828 u117 117),Z1562,Z1562⟩,⟨Z2441,(R Z6808 u28 28),Z2441,Z2441⟩,⟨Z3458,(R (R Z7648 u28 28) u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z720 7),Z5287,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1791 u43 43),Z6080,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R (R Z6988 u88 88) u108 108),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3725⟩,⟨⟨(R Z964 u84 84),(R Z5509 u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1963,Z6382,Z1963,Z1963⟩,⟨(R u121 Z2952 121),(R Z7146 u10 10),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4248,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5538 u93 93) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2007 71),(R Z6434 u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3031 57),(R Z7217 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4532,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1364 u28 28),(R Z5683 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2259,Z6656,Z2259,Z2259⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7528 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4857,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5862,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),(R Z6843 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3570,(R Z7743 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u80 Z804 80),(R Z5425 u93 93),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1848,(R Z6148 u10 10),Z1848,Z1848⟩,⟨(R u62 Z2777 62),(R (R Z7064 u10 10) u108 108),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4368,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1119,(R Z5576 u93 93),Z1119,Z1119⟩,⟨(R Z2054 u56 56),(R (R Z6494 u28 28) u88 88),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u116 Z3106 116),Z7308,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u7 Z310 7),Z4650,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1389,Z5707,Z1389,Z1389⟩,⟨Z2345,(R Z6732 u10 10),Z2345,Z2345⟩,⟨Z3372,(R (R Z7578 u28 28) u88 88),Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z572 u10 10) u16 16) u28 28),Z5210,(R (R (R Z572 u10 10) u16 16) u28 28),(R (R (R Z572 u10 10) u16 16) u28 28)⟩,⟨(R u65 Z1695 65),Z5984,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2586 u52 52) u58 58),(R Z6884 u10 10),(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3614,(R Z7791 u108 108),Z3614,Z3614⟩⟩,⟨⟨(R u65 Z849 65),Z5449,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1895,(R Z6218 u108 108),Z1895,Z1895⟩,⟨(R Z2848 u56 56),(R Z7099 u10 10),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4404 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1146 7),Z5602,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2078,(R Z6538 u28 28),Z2078,Z2078⟩,⟨(R u126 Z3200 126),(R Z7353 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4719 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1461,(R Z5748 u117 117),Z1461,Z1461⟩,⟨(R Z2426 u43 43),(R Z6760 u108 108),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3433,(R Z7608 u108 108),Z3433,Z3433⟩⟩,⟨⟨Z625,Z5251,Z625,Z625⟩,⟨Z1751,Z6020,Z1751,Z1751⟩,⟨(R u116 Z2646 116),Z6920,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3675⟩,⟨⟨(R Z913 u84 84),Z5489,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1937,Z6354,Z1937,Z1937⟩,⟨(R u57 Z2940 57),(R (R (R Z7124 u10 10) u88 88) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3873⟩⟩,⟨⟨⟨Z141,Z4452,Z141,Z141⟩,⟨Z1235,(R Z5639 u117 117),Z1235,Z1235⟩,⟨(R u107 Z2232 107),Z6602,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3233 u64 64),Z7503,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4821 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1577,(R Z5834 u117 117),Z1577,Z1577⟩,⟨Z2451,Z6812,Z2451,Z2451⟩,⟨Z3506,(R Z7682 u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z5296,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u107 Z1805 107),Z6100,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u116 Z2706 116),(R (R Z6997 u28 28) u108 108),(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3735⟩,⟨⟨Z969,(R Z5515 u93 93),Z969,Z969⟩,⟨Z1972,Z6400,Z1972,Z1972⟩,⟨(R u121 Z2956 121),(R (R Z7154 u10 10) u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z3996 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4316 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1079,(R Z5560 u93 93),Z1079,Z1079⟩,⟨(R u71 Z2016 71),(R Z6452 u88 88),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3048 121),(R Z7242 u88 88),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u14 Z264 14),Z4548,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1370,Z5688,Z1370,Z1370⟩,⟨Z2295,Z6672,Z2295,Z2295⟩,⟨Z3322,(R Z7542 u108 108),Z3322,Z3322⟩⟩,⟨⟨Z514,Z4882,Z514,Z514⟩,⟨(R u80 Z1638 80),(R Z5871 u117 117),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u121 Z2535 121),(R Z6852 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3579,(R Z7754 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u80 (R Z808 u78 78) 80),(R Z5430 u93 93),(R u80 (R Z808 u78 78) 80),(R u80 (R Z808 u78 78) 80)⟩,⟨(R u116 Z1856 116),(R Z6168 u10 10),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u62 Z2790 62),(R (R Z7085 u10 10) u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4373 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1125 u88 88),(R (R Z5582 u93 93) u117 117),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2061,(R Z6502 u88 88),Z2061,Z2061⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7320,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z319 71),Z4666,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1393,Z5730,Z1393,Z1393⟩,⟨(R u126 Z2382 126),(R (R Z6737 u10 10) u88 88),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3382,(R Z7588 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u80 Z577 80),(R Z5218 u117 117),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u65 Z1703 65),(R Z5992 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2602 116),(R Z6889 u10 10),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3619,Z7809,Z3619,Z3619⟩⟩,⟨⟨(R u65 Z856 65),Z5456,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1902,Z6240,Z1902,Z1902⟩,⟨(R u120 Z2858 120),(R (R Z7103 u10 10) u108 108),(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4415 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1169 71),Z5625,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6550 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3204 126),(R (R Z7358 u28 28) u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4770 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1471 u30 30),Z5818,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u107 Z2432 107),(R Z6775 u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3445,(R Z7619 u108 108),Z3445,Z3445⟩⟩,⟨⟨(R Z651 u93 93),Z5257,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1761,Z6036,Z1761,Z1761⟩,⟨Z2655,(R Z6949 u28 28),Z2655,Z2655⟩,Z3691⟩,⟨⟨(R u20 Z919 20),(R Z5495 u117 117),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R Z1949 u46 46),(R Z6362 u28 28),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2944 57),(R (R Z7131 u10 10) u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z3877⟩⟩,⟨⟨⟨Z182,Z4468,Z182,Z182⟩,⟨(R u121 Z1276 121),(R Z5648 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z6614 u108 108),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3257,(R (R Z7512 u28 28) u88 88),Z3257,Z3257⟩⟩,⟨⟨(R u65 Z418 65),Z4832,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1586,Z5841,Z1586,Z1586⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z6819 u28 28),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3521,(R Z7699 u88 88),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z742 71),Z5301,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1819,(R Z6118 u10 10),Z1819,Z1819⟩,⟨Z2723,(R Z7039 u10 10),Z2723,Z2723⟩,Z3753⟩,⟨⟨(R u20 Z982 20),(R Z5520 u93 93),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1976,(R Z6410 u28 28),Z1976,Z1976⟩,⟨(R u121 Z2960 121),(R (R Z7167 u10 10) u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4340,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1089,(R Z5565 u93 93),Z1089,Z1089⟩,⟨(R u71 Z2022 71),Z6468,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7259,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z292,Z4630,Z292,Z292⟩,⟨Z1375,Z5693,Z1375,Z1375⟩,⟨(R Z2316 u46 46),Z6688,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3337,(R Z7553 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u107 Z529 107),(R Z4890 u117 117),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1659,(R Z5960 u10 10),Z1659,Z1659⟩,⟨(R u121 Z2548 121),Z6860,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3594,(R (R Z7765 u28 28) u108 108),Z3594,Z3594⟩⟩,⟨⟨(R u1 Z817 1),Z5437,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1866 u108 108),Z6188,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7089 u10 10),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4391 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1129,Z5590,Z1129,Z1129⟩,⟨(R u120 Z2068 120),(R Z6512 u88 88),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7333 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4680 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1439,Z5737,Z1439,Z1439⟩,⟨Z2403,(R Z6741 u10 10),Z2403,Z2403⟩,⟨Z3388,(R Z7592 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u80 Z584 80),(R Z5227 u93 93),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R u42 Z1723 42),Z6000,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R Z2634 u52 52),(R Z6893 u10 10),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3644,(R Z7823 u108 108),Z3644,Z3644⟩⟩,⟨⟨(R u20 Z877 20),Z5463,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1922 u117 117),(R Z6252 u88 88),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2869,(R (R Z7108 u10 10) u28 28),Z2869,Z2869⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4419 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1175 71),Z5630,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R u42 Z2157 42) u46 46) u58 58),(R Z6568 u28 28),(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R u42 Z2157 42) u46 46) u58 58)⟩,⟨(R u126 Z3208 126),Z7489,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4780 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1553,Z5823,Z1553,Z1553⟩,⟨Z2437,Z6800,Z2437,Z2437⟩,⟨Z3452,(R (R Z7633 u28 28) u88 88),Z3452,Z3452⟩⟩,⟨⟨(R (R (R (R u14 (R Z678 u10 10) 14) u16 16) u30 30) u46 46),(R Z5264 u117 117),(R (R (R (R u14 (R Z678 u10 10) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z678 u10 10) 14) u16 16) u30 30) u46 46)⟩,⟨Z1765,(R Z6060 u88 88),Z1765,Z1765⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6965,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3710⟩,⟨⟨Z954,Z5502,Z954,Z954⟩,⟨Z1956,Z6370,Z1956,Z1956⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7139 u10 10),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,Z3881⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4486,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58),Z5657,(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58)⟩,⟨(R (R u107 Z2240 107) u108 108),Z6628,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3261,(R Z7517 u88 88),Z3261,Z3261⟩⟩,⟨⟨(R u65 Z427 65),Z4842,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1598,Z5846,Z1598,Z1598⟩,⟨Z2482,(R Z6832 u88 88),Z2482,Z2482⟩,⟨Z3531,(R (R Z7719 u88 88) u108 108),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z749 71),(R Z5308 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1825,(R (R Z6128 u10 10) u88 88),Z1825,Z1825⟩,⟨Z2735,(R (R Z7043 u10 10) u28 28),Z2735,Z2735⟩,Z3758⟩,⟨⟨Z1023,(R Z5526 u93 93),Z1023,Z1023⟩,⟨(R u7 Z1986 7),Z6416,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2964 121),Z7179,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4197 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4230,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1049,(R Z5534 u93 93),Z1049,Z1049⟩,⟨(R u7 Z1995 7),Z6428,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3020 57),(R Z7205 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4508,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1358,Z5680,Z1358,Z1358⟩,⟨(R u42 Z2256 42),Z6642,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7525 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4853,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1604,Z5856,Z1604,Z1604⟩,⟨(R u80 Z2495 80),(R Z6840 u28 28),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3566,(R (R Z7737 u28 28) u108 108),Z3566,Z3566⟩⟩,⟨⟨(R u80 Z801 80),(R Z5420 u93 93),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨Z1836,(R Z6138 u10 10),Z1836,Z1836⟩,⟨Z2744,(R (R Z7057 u10 10) u88 88),Z2744,Z2744⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4356 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1102 u30 30),(R Z5571 u93 93),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2048,(R Z6480 u108 108),Z2048,Z2048⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7283 u108 108),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z302 7),Z4644,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1381,Z5701,Z1381,Z1381⟩,⟨Z2336,(R Z6713 u10 10),Z2336,Z2336⟩,⟨Z3353,(R Z7563 u108 108),Z3353,Z3353⟩⟩,⟨⟨Z555,(R Z4899 u117 117),Z555,Z555⟩,⟨(R u65 Z1689 65),Z5976,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2582 u52 52) u58 58),Z6875,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3610,(R Z7778 u108 108),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z843 65),Z5446,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1888,Z6200,Z1888,Z1888⟩,⟨Z2836,(R (R Z7096 u10 10) u88 88),Z2836,Z2836⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4400 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1141 7),Z5596,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2074,(R Z6524 u88 88),Z2074,Z2074⟩,⟨(R u126 Z3197 126),Z7340,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4704,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1445 u84 84),(R Z5743 u117 117),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R Z2423 u43 43),(R Z6747 u10 10),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3427,(R Z7601 u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u14 Z603 14),Z5239,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1739,Z6010,Z1739,Z1739⟩,⟨(R u116 Z2643 116),(R Z6898 u10 10),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3663⟩,⟨⟨Z909,Z5486,Z909,Z909⟩,⟨Z1930,Z6292,Z1930,Z1930⟩,⟨(R u120 (R Z2928 u88 88) 120),(R (R Z7121 u10 10) u88 88),(R u120 (R Z2928 u88 88) 120),(R u120 (R Z2928 u88 88) 120)⟩,Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4446,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z1194 20),Z5636,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u107 Z2226 107),(R Z6588 u108 108),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3230,Z7495,Z3230,Z3230⟩⟩,⟨⟨(R u71 Z367 71),(R Z4814 u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1563,Z5830,Z1563,Z1563⟩,⟨Z2443,Z6809,Z2443,Z2443⟩,⟨Z3501,Z7654,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z722 7),Z5290,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u107 Z1793 107),Z6084,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u116 Z2700 116),(R Z6993 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3729⟩,⟨⟨(R Z966 u84 84),(R Z5510 u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1965,Z6384,Z1965,Z1965⟩,⟨(R u121 Z2953 121),(R Z7147 u10 10),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z3918 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4252,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5540 u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u71 Z2010 71),(R Z6436 u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3033 57),Z7221,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4540 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1365 u28 28),Z5685,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2260,(R Z6658 u108 108),Z2260,Z2260⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z7530 u28 28),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z4877,(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5864 u117 117),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2512 57),(R (R Z6844 u28 28) u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3572,(R (R Z7744 u28 28) u108 108),Z3572,Z3572⟩⟩,⟨⟨(R u80 (R Z805 u78 78) 80),(R Z5426 u93 93),(R u80 (R Z805 u78 78) 80),(R u80 (R Z805 u78 78) 80)⟩,⟨(R u116 Z1850 116),(R Z6152 u10 10),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u62 Z2780 62),(R Z7082 u10 10),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4370 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1121,(R (R Z5577 u93 93) u117 117),Z1121,Z1121⟩,⟨(R Z2055 u56 56),(R (R Z6496 u28 28) u88 88),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u116 Z3115 116),(R Z7309 u88 88),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u7 Z315 7),Z4654,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1390,Z5725,Z1390,Z1390⟩,⟨Z2346,(R Z6734 u10 10),Z2346,Z2346⟩,⟨Z3373,(R Z7581 u88 88),Z3373,Z3373⟩⟩,⟨⟨(R u80 Z573 80),Z5211,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u65 Z1698 65),(R Z5986 u88 88),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2589 116),(R Z6885 u10 10),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3615,Z7798,Z3615,Z3615⟩⟩,⟨⟨(R u65 Z851 65),(R Z5450 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1897,Z6224,Z1897,Z1897⟩,⟨(R Z2850 u56 56),(R Z7100 u10 10),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4407 u93 93) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1148 7),(R Z5604 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,(R Z6542 u28 28),Z2083,Z2083⟩,⟨(R u126 Z3201 126),(R Z7354 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4720 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1464,(R Z5749 u117 117),Z1464,Z1464⟩,⟨(R Z2427 u43 43),(R Z6768 u88 88),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3434,Z7613,Z3434,Z3434⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z5252,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1757,Z6028,Z1757,Z1757⟩,⟨(R u116 Z2647 116),(R Z6921 u88 88),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3677⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5490 u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1940,Z6356,Z1940,Z1940⟩,⟨(R u57 Z2941 57),(R (R Z7128 u10 10) u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z3874⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4455 u117 117),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5641,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u107 Z2233 107),Z6604,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3234 u64 64),Z7504,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4822 u93 93) u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1579,Z5837,Z1579,Z1579⟩,⟨Z2454,Z6813,Z2454,Z2454⟩,⟨Z3509,(R (R Z7691 u28 28) u88 88),Z3509,Z3509⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5297,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u107 Z1808 107),(R Z6102 u10 10),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7003,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3737⟩,⟨⟨(R u20 Z971 20),(R Z5516 u93 93),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1973,Z6404,Z1973,Z1973⟩,⟨(R u121 Z2957 121),(R Z7158 u10 10),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4320,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1082,(R Z5561 u93 93),Z1082,Z1082⟩,⟨(R u71 Z2018 71),(R Z6456 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3055 121),(R (R Z7244 u88 88) u108 108),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u14 Z267 14),Z4552,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1372,(R Z5689 u117 117),Z1372,Z1372⟩,⟨Z2308,(R Z6674 u108 108),Z2308,Z2308⟩,⟨Z3326,Z7547,Z3326,Z3326⟩⟩,⟨⟨(R Z515 u43 43),Z4883,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u80 Z1642 80),Z5954,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u121 Z2541 121),Z6856,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3589,(R (R Z7755 u28 28) u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u80 Z809 80),Z5431,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1857,Z6172,Z1857,Z1857⟩,⟨(R u62 Z2792 62),(R Z7086 u10 10),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4374 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1126 u88 88),(R (R Z5583 u93 93) u117 117),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u120 Z2062 120),(R Z6506 u88 88),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7322 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z320 71),Z4668,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1426,Z5731,Z1426,Z1426⟩,⟨(R u126 Z2388 126),(R (R Z6738 u10 10) u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3384,(R Z7589 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u80 Z578 80),Z5220,(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R u65 Z1704 65),Z5994,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2611,(R (R Z6890 u10 10) u88 88),Z2611,Z2611⟩,⟨Z3620,(R Z7812 u108 108),Z3620,Z3620⟩⟩,⟨⟨Z859,Z5458,Z859,Z859⟩,⟨Z1919,Z6244,Z1919,Z1919⟩,⟨(R u120 Z2859 120),(R Z7104 u10 10),(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4416 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1171 71),Z5626,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6552 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3205 126),Z7364,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4772,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1472 u30 30),(R Z5819 u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u107 Z2433 107),(R Z6795 u88 88),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3446,(R Z7623 u108 108),Z3446,Z3446⟩⟩,⟨⟨(R (R (R (R u14 (R Z675 u10 10) 14) u16 16) u30 30) u46 46),Z5260,(R (R (R (R u14 (R Z675 u10 10) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z675 u10 10) 14) u16 16) u30 30) u46 46)⟩,⟨(R Z1762 u106 106),Z6048,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2658,Z6953,Z2658,Z2658⟩,Z3696⟩,⟨⟨(R u20 Z922 20),Z5497,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1951,(R Z6364 u28 28),Z1951,Z1951⟩,⟨(R u57 Z2945 57),(R (R Z7132 u10 10) u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z3878⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4470,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u121 Z1277 121),(R Z5649 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R u107 Z2237 107) u108 108),(R Z6616 u108 108),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3258,(R Z7514 u88 88),Z3258,Z3258⟩⟩,⟨⟨(R u65 Z421 65),(R Z4834 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1588,Z5842,Z1588,Z1588⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6823,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3522,(R (R Z7701 u88 88) u108 108),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z745 71),Z5302,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1820,(R Z6120 u10 10),Z1820,Z1820⟩,⟨Z2729,(R Z7040 u10 10),Z2729,Z2729⟩,Z3754⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z5521 u93 93),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z1977,(R Z6411 u28 28),Z1977,Z1977⟩,⟨(R u121 Z2961 121),(R (R Z7169 u10 10) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4342,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1092,(R Z5566 u93 93),Z1092,Z1092⟩,⟨(R u71 Z2023 71),Z6470,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3059 121),(R Z7261 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z294 u78 78),Z4632,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1376,(R Z5694 u117 117),Z1376,Z1376⟩,⟨(R Z2318 u46 46),(R Z6690 u108 108),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3339,Z7554,Z3339,Z3339⟩⟩,⟨⟨(R u107 Z535 107),Z4892,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u1 Z1663 1),Z5962,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2556 u117 117),Z6864,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3595,Z7769,Z3595,Z3595⟩⟩,⟨⟨(R u1 Z823 1),(R Z5439 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,(R Z6190 u88 88),Z1871,Z1871⟩,⟨(R u126 Z2815 126),(R Z7090 u10 10),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4392 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1132 7),Z5591,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u120 Z2070 120),(R Z6514 u88 88),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7335,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4686,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5738,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2404,(R Z6742 u10 10),Z2404,Z2404⟩,⟨Z3390,(R (R Z7593 u28 28) u108 108),Z3390,Z3390⟩⟩,⟨⟨(R u80 Z589 80),(R Z5229 u93 93),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1724,Z6002,Z1724,Z1724⟩,⟨(R Z2635 u52 52),(R Z6894 u10 10),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3645,Z7834,Z3645,Z3645⟩⟩,⟨⟨(R u26 (R u20 Z878 20) 26),Z5481,(R u26 (R u20 Z878 20) 26),(R u26 (R u20 Z878 20) 26)⟩,⟨(R Z1923 u117 117),(R Z6256 u28 28),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R Z2877 u117 117),(R Z7111 u10 10),(R Z2877 u117 117),(R Z2877 u117 117)⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4420 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1177 u88 88),Z5631,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R (R u42 (R Z2159 u10 10) 42) u46 46) u58 58),Z6576,(R (R (R u42 (R Z2159 u10 10) 42) u46 46) u58 58),(R (R (R u42 (R Z2159 u10 10) 42) u46 46) u58 58)⟩,⟨(R u126 Z3209 126),(R Z7490 u88 88),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4782,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1554,(R Z5824 u117 117),Z1554,Z1554⟩,⟨(R u107 Z2438 107),Z6801,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3454,(R Z7637 u88 88),Z3454,Z3454⟩⟩,⟨⟨Z705,Z5266,Z705,Z705⟩,⟨(R Z1787 u43 43),(R Z6064 u28 28),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u116 Z2694 116),(R Z6972 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3712⟩,⟨⟨Z956,(R Z5504 u117 117),Z956,Z956⟩,⟨Z1957,Z6374,Z1957,Z1957⟩,⟨(R u121 Z2949 121),(R Z7140 u10 10),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z3882⟩⟩,⟨⟨⟨(R Z192 u84 84),Z4490,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58),Z5658,(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58)⟩,⟨(R u107 Z2241 107),Z6632,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3291 126),(R (R Z7518 u88 88) u108 108),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4845 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1600 u93 93),(R Z5848 u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u80 Z2484 80),(R Z6833 u88 88),(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3546,(R (R Z7723 u88 88) u108 108),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z751 71),(R Z5309 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1827,(R (R Z6130 u10 10) u28 28),Z1827,Z1827⟩,⟨Z2738,(R Z7044 u10 10),Z2738,Z2738⟩,Z3759⟩,⟨⟨Z1032,(R Z5527 u93 93),Z1032,Z1032⟩,⟨(R u7 Z1987 7),Z6418,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7182,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4200 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4238 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1072 u117 117),(R Z5535 u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1996 7),Z6430,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3022 57),Z7209,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4510,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1360,Z5681,Z1360,Z1360⟩,⟨(R u42 Z2257 42),Z6644,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨(R u126 Z3302 126),(R Z7526 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4854,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1605 u93 93),(R Z5858 u117 117),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u80 Z2500 80),(R Z6841 u28 28),(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3568,(R Z7741 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u80 Z802 80),(R Z5423 u93 93),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨Z1845,(R Z6142 u10 10),Z1845,Z1845⟩,⟨Z2745,(R (R Z7058 u10 10) u28 28),Z2745,Z2745⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4362,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1108,(R (R Z5573 u93 93) u117 117),Z1108,Z1108⟩,⟨Z2052,Z6484,Z2052,Z2052⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7287 u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z308 7),Z4645,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1384,(R Z5703 u117 117),Z1384,Z1384⟩,⟨Z2342,Z6725,Z2342,Z2342⟩,⟨Z3355,(R Z7568 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R (R (R Z567 u10 10) u16 16) u28 28),Z4903,(R (R (R Z567 u10 10) u16 16) u28 28),(R (R (R Z567 u10 10) u16 16) u28 28)⟩,⟨(R u65 Z1692 65),Z5978,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6878 u108 108),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3611,(R Z7783 u108 108),Z3611,Z3611⟩⟩,⟨⟨(R u65 Z845 65),Z5447,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1893,Z6212,Z1893,Z1893⟩,⟨Z2837,(R (R Z7097 u10 10) u28 28),Z2837,Z2837⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4402 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1143 7),Z5597,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u120 Z2075 120),(R Z6532 u88 88),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u126 Z3198 126),(R Z7347 u88 88),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4706,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5745,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2424 u43 43),(R Z6753 u88 88),(R Z2424 u43 43),(R Z2424 u43 43)⟩,⟨Z3428,Z7605,Z3428,Z3428⟩⟩,⟨⟨(R u14 Z605 14),Z5245,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1744,Z6012,Z1744,Z1744⟩,⟨(R u116 Z2644 116),(R Z6900 u10 10),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3665⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5487,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1931,Z6350,Z1931,Z1931⟩,⟨(R u57 Z2938 57),(R (R Z7122 u10 10) u88 88),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4447,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z1199 20),Z5637,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u107 Z2228 107),Z6592,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3231,(R Z7497 u108 108),Z3231,Z3231⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4815 u93 93),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1566,Z5831,Z1566,Z1566⟩,⟨(R u107 Z2444 107),Z6810,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3503,(R Z7656 u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z723 7),Z5292,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u107 Z1796 107),(R Z6088 u108 108),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6995 u28 28),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3732⟩,⟨⟨(R Z967 u84 84),(R Z5513 u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1968,(R Z6386 u108 108),Z1968,Z1968⟩,⟨(R u121 Z2954 121),(R (R Z7148 u10 10) u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4313 u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1076,(R Z5541 u93 93),Z1076,Z1076⟩,⟨(R u71 Z2012 71),Z6440,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3045 121),Z7232,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4545,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1368,Z5686,Z1368,Z1368⟩,⟨Z2261,(R Z6660 u108 108),Z2261,Z2261⟩,⟨(R u126 Z3306 126),Z7533,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R Z4879 u117 117),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5865 u117 117),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2518 57),(R Z6847 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3574,(R Z7749 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u80 (R Z806 u78 78) 80),(R (R Z5427 u93 93) u117 117),(R u80 (R Z806 u78 78) 80),(R u80 (R Z806 u78 78) 80)⟩,⟨Z1851,(R (R Z6154 u10 10) u108 108),Z1851,Z1851⟩,⟨(R u62 Z2781 62),(R Z7083 u10 10),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4371 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1123 u88 88),(R Z5579 u93 93),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2058,(R Z6498 u88 88),Z2058,Z2058⟩,⟨(R Z3120 u108 108),(R Z7310 u28 28),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4659 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1391,Z5726,Z1391,Z1391⟩,⟨Z2347,(R Z6735 u10 10),Z2347,Z2347⟩,⟨Z3375,(R Z7582 u88 88),Z3375,Z3375⟩⟩,⟨⟨Z574,Z5214,Z574,Z574⟩,⟨(R u65 Z1700 65),(R Z5988 u88 88),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2590 116),(R Z6887 u10 10),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3616,(R Z7799 u108 108),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z853 65),Z5452,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1898,Z6232,Z1898,Z1898⟩,⟨(R u120 Z2856 120),(R Z7101 u10 10),(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4408 u93 93) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1149 7),Z5606,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z6544 u28 28),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u126 Z3202 126),(R Z7356 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z334,Z4730,Z334,Z334⟩,⟨(R Z1469 u30 30),Z5752,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u107 Z2428 107),(R Z6769 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3437,(R Z7614 u108 108),Z3437,Z3437⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z5254 u117 117),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R Z1759 u106 106),(R Z6030 u10 10),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u116 Z2648 116),(R Z6922 u28 28),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3689⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5492,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1943,(R Z6358 u88 88),Z1943,Z1943⟩,⟨(R u57 Z2942 57),(R (R Z7129 u10 10) u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z3875⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4462,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5642,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u107 Z2234 107),Z6608,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3235 u64 64),Z7506,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4824 u93 93),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1584,Z5838,Z1584,Z1584⟩,⟨Z2459,(R Z6814 u108 108),Z2459,Z2459⟩,⟨Z3512,(R (R (R Z7693 u28 28) u88 88) u108 108),Z3512,Z3512⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z5298,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1814,(R Z6108 u10 10),Z1814,Z1814⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z7031 u108 108),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3739⟩,⟨⟨(R u20 Z973 20),(R (R Z5517 u93 93) u117 117),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1974,(R Z6406 u88 88),Z1974,Z1974⟩,⟨(R u121 Z2958 121),(R (R Z7159 u10 10) u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4322,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1086,(R (R Z5562 u93 93) u117 117),Z1086,Z1086⟩,⟨(R u71 Z2019 71),Z6460,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7251 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z270,Z4624,Z270,Z270⟩,⟨Z1373,Z5691,Z1373,Z1373⟩,⟨Z2310,(R Z6676 u108 108),Z2310,Z2310⟩,⟨Z3328,(R Z7548 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R Z518 u43 43),Z4887,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u80 Z1644 80),Z5956,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u121 Z2542 121),Z6858,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3591,(R (R Z7759 u28 28) u108 108),Z3591,Z3591⟩⟩,⟨⟨(R u80 (R Z810 u78 78) 80),Z5432,(R u80 (R Z810 u78 78) 80),(R u80 (R Z810 u78 78) 80)⟩,⟨(R u116 Z1860 116),Z6178,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7087 u10 10),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3789⟩⟩,⟨⟨⟨Z35,(R Z4378 u93 93),Z35,Z35⟩,⟨Z1127,(R Z5586 u93 93),Z1127,Z1127⟩,⟨(R u120 Z2064 120),(R Z6508 u88 88),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7326,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z321 71),Z4672,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1427,Z5732,Z1427,Z1427⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z6739 u10 10),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3385,(R Z7590 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z580,(R Z5223 u93 93),Z580,Z580⟩,⟨Z1706,Z5996,Z1706,Z1706⟩,⟨Z2613,(R (R Z6891 u10 10) u28 28),Z2613,Z2613⟩,⟨Z3635,Z7818,Z3635,Z3635⟩⟩,⟨⟨Z864,(R Z5460 u117 117),Z864,Z864⟩,⟨(R Z1920 u117 117),Z6246,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u120 Z2860 120),(R Z7106 u10 10),(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4417 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1172 71),Z5627,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2126 121),(R (R Z6554 u28 28) u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3206 126),(R Z7366 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4776,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u126 Z1541 126),Z5821,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u107 Z2434 107),(R Z6796 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3447,(R Z7627 u108 108),Z3447,Z3447⟩⟩,⟨⟨(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46),Z5261,(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46)⟩,⟨(R Z1763 u106 106),Z6052,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2659,(R Z6955 u108 108),Z2659,Z2659⟩,Z3707⟩,⟨⟨(R u20 Z926 20),Z5498,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1952,Z6366,Z1952,Z1952⟩,⟨(R u57 Z2946 57),(R (R (R Z7133 u10 10) u28 28) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z3879⟩⟩,⟨⟨⟨Z189,Z4472,Z189,Z189⟩,⟨(R (R Z1282 u90 90) u93 93),Z5652,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R u107 Z2238 107) u108 108),Z6618,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3259,(R Z7515 u88 88),Z3259,Z3259⟩⟩,⟨⟨(R u65 Z422 65),Z4836,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1589,(R Z5843 u117 117),Z1589,Z1589⟩,⟨(R (R Z2479 u16 16) u64 64),(R (R Z6829 u28 28) u88 88),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3524,(R Z7707 u88 88),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z746 71),Z5305,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1822,(R Z6124 u10 10),Z1822,Z1822⟩,⟨Z2731,(R Z7041 u10 10),Z2731,Z2731⟩,Z3756⟩,⟨⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R Z5524 u93 93),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R u7 Z1981 7),(R Z6412 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2962 121),Z7174,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4344,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1095,(R Z5567 u93 93),Z1095,Z1095⟩,⟨Z2030,Z6472,Z2030,Z2030⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7262,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4636 u117 117),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1377,Z5696,Z1377,Z1377⟩,⟨(R Z2319 u46 46),(R Z6698 u108 108),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3341,(R Z7557 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u107 Z538 107),Z4893,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u1 Z1666 1),Z5964,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2560,(R Z6865 u108 108),Z2560,Z2560⟩,⟨Z3596,Z7771,Z3596,Z3596⟩⟩,⟨⟨(R u1 Z828 1),Z5441,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1873,(R Z6192 u88 88),Z1873,Z1873⟩,⟨(R u126 Z2816 126),(R (R Z7091 u10 10) u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4394 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1135 7),Z5592,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2071,(R Z6516 u88 88),Z2071,Z2071⟩,⟨(R u62 Z3181 62),Z7336,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z326 71),Z4688,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5739 u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2409,(R Z6743 u10 10),Z2409,Z2409⟩,⟨Z3422,(R Z7594 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R Z596 u108 108),(R (R Z5231 u93 93) u117 117),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u42 Z1726 42),Z6004,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R Z2637 u52 52),(R Z6895 u10 10),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3647,(R Z7837 u108 108),Z3647,Z3647⟩⟩,⟨⟨(R u26 (R u20 Z879 20) 26),Z5482,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1924,Z6268,Z1924,Z1924⟩,⟨(R u120 (R u116 Z2910 116) 120),(R (R Z7114 u10 10) u108 108),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4422,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z1183 20),Z5632,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R (R u42 (R Z2160 u10 10) 42) u58 58),Z6580,(R (R u42 (R Z2160 u10 10) 42) u58 58),(R (R u42 (R Z2160 u10 10) 42) u58 58)⟩,⟨(R u126 Z3210 126),(R Z7491 u28 28),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4802,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1557,Z5826,Z1557,Z1557⟩,⟨(R u107 Z2439 107),(R Z6802 u108 108),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3455,(R (R Z7639 u88 88) u108 108),Z3455,Z3455⟩⟩,⟨⟨(R u7 Z716 7),Z5285,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1788,Z6068,Z1788,Z1788⟩,⟨(R u116 Z2695 116),(R Z6978 u108 108),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3713⟩,⟨⟨Z958,(R Z5505 u117 117),Z958,Z958⟩,⟨Z1959,Z6378,Z1959,Z1959⟩,⟨(R u121 Z2950 121),(R (R Z7141 u10 10) u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z3883⟩⟩,⟨⟨⟨Z194,Z4494,Z194,Z194⟩,⟨(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58),(R Z5659 u117 117),(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58)⟩,⟨(R u42 Z2253 42),Z6634,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z7522 u28 28),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4847,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1601 u93 93),(R Z5849 u117 117),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2488,(R Z6834 u88 88),Z2488,Z2488⟩,⟨Z3550,(R (R Z7727 u88 88) u108 108),Z3550,Z3550⟩⟩,⟨⟨(R u80 Z790 80),Z5312,(R u80 Z790 80),(R u80 Z790 80)⟩,⟨Z1829,(R (R Z6131 u10 10) u28 28),Z1829,Z1829⟩,⟨Z2740,(R (R Z7049 u10 10) u108 108),Z2740,Z2740⟩,Z3760⟩,⟨⟨Z1044,(R (R Z5528 u93 93) u117 117),Z1044,Z1044⟩,⟨(R u7 Z1990 7),Z6420,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7185,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4206⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4240 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5536 u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1997 7),Z6432,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3029 57),(R Z7211 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4528,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1363 u28 28),Z5682,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u42 Z2258 42),Z6652,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u126 Z3303 126),(R (R Z7527 u28 28) u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R (R Z489 u78 78) u90 90) u106 106),(R Z4855 u117 117),(R (R (R Z489 u78 78) u90 90) u106 106),(R (R (R Z489 u78 78) u90 90) u106 106)⟩,⟨Z1606,(R Z5859 u117 117),Z1606,Z1606⟩,⟨(R Z2501 u108 108),(R Z6842 u28 28),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3569,(R Z7742 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u80 Z803 80),(R Z5424 u93 93),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R u116 Z1847 116),(R Z6146 u10 10),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2772,(R Z7059 u10 10),Z2772,Z2772⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4364,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1110,(R Z5575 u93 93),Z1110,Z1110⟩,⟨(R Z2053 u56 56),Z6492,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7307,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),Z4648,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1388,(R Z5704 u117 117),Z1388,Z1388⟩,⟨Z2344,(R Z6731 u10 10),Z2344,Z2344⟩,⟨Z3359,Z7572,Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z569 u10 10) u16 16) u28 28),(R Z5208 u93 93),(R (R (R Z569 u10 10) u16 16) u28 28),(R (R (R Z569 u10 10) u16 16) u28 28)⟩,⟨(R u65 Z1694 65),Z5980,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2585 u58 58),(R Z6880 u108 108),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3613,(R Z7787 u108 108),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z847 65),Z5448,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1894,Z6216,Z1894,Z1894⟩,⟨Z2839,(R Z7098 u10 10),Z2839,Z2839⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4403 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1145 7),Z5601,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u120 Z2076 120),(R Z6536 u28 28),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u126 Z3199 126),(R (R Z7349 u88 88) u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4716 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1458,Z5746,Z1458,Z1458⟩,⟨Z2425,Z6758,Z2425,Z2425⟩,⟨Z3430,Z7607,Z3430,Z3430⟩⟩,⟨⟨(R u14 Z609 14),Z5247,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1750,(R Z6014 u108 108),Z1750,Z1750⟩,⟨(R u116 Z2645 116),Z6918,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3668⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5488,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1934,Z6352,Z1934,Z1934⟩,⟨(R u57 Z2939 57),(R (R Z7123 u10 10) u88 88),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4450,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1206 u56 56),Z5638,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u107 Z2230 107),Z6600,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3232 u64 64),(R Z7502 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z387,(R Z4820 u93 93),Z387,Z387⟩,⟨Z1574,(R Z5833 u117 117),Z1574,Z1574⟩,⟨(R u107 Z2446 107),Z6811,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3505,(R Z7674 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z725 7),(R Z5294 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u107 Z1799 107),Z6092,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6996 u28 28),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3733⟩,⟨⟨(R Z968 u84 84),(R Z5514 u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1971,Z6392,Z1971,Z1971⟩,⟨(R u121 Z2955 121),(R Z7153 u10 10),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z3995 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4315 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1077,(R Z5559 u93 93),Z1077,Z1077⟩,⟨(R u71 Z2013 71),Z6448,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7234 u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z247,Z4546,Z247,Z247⟩,⟨Z1369,Z5687,Z1369,Z1369⟩,⟨(R Z2267 u43 43),Z6664,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3319,Z7541,Z3319,Z3319⟩⟩,⟨⟨Z493,Z4881,Z493,Z493⟩,⟨(R u80 Z1635 80),Z5868,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u57 Z2525 57),Z6850,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3575,(R (R Z7750 u28 28) u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u80 (R Z807 u78 78) 80),(R Z5429 u93 93),(R u80 (R Z807 u78 78) 80),(R u80 (R Z807 u78 78) 80)⟩,⟨(R u116 Z1854 116),(R Z6160 u10 10),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u62 Z2789 62),(R (R Z7084 u10 10) u88 88),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4372 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1124 u88 88),(R Z5580 u93 93),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u120 Z2059 120),(R Z6500 u88 88),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3124,Z7314,Z3124,Z3124⟩⟩,⟨⟨(R u71 Z318 71),(R Z4660 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1392,Z5727,Z1392,Z1392⟩,⟨(R u126 Z2377 126),(R Z6736 u10 10),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3380,(R (R Z7584 u88 88) u108 108),Z3380,Z3380⟩⟩,⟨⟨Z575,Z5216,Z575,Z575⟩,⟨(R u65 Z1701 65),(R Z5990 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2599 116),(R Z6888 u10 10),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3618,(R Z7808 u108 108),Z3618,Z3618⟩⟩,⟨⟨(R u65 Z854 65),Z5453,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1899,Z6238,Z1899,Z1899⟩,⟨(R u120 Z2857 120),(R Z7102 u10 10),(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4414 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1167 71),Z5607,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6548 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3203 126),(R Z7357 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4732,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1470 u30 30),Z5817,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2430,Z6773,Z2430,Z2430⟩,⟨Z3443,Z7618,Z3443,Z3443⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z5256,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R Z1760 u106 106),(R Z6032 u10 10),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u116 Z2649 116),Z6926,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3690⟩,⟨⟨Z917,Z5494,Z917,Z917⟩,⟨(R Z1945 u46 46),(R Z6360 u88 88),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2943 57),(R (R Z7130 u10 10) u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z3876⟩⟩,⟨⟨⟨Z163,Z4464,Z163,Z163⟩,⟨(R u57 Z1248 57),Z5645,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2235 107),Z6610,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3246,(R Z7508 u108 108),Z3246,Z3246⟩⟩,⟨⟨(R u65 Z415 65),Z4830,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1585,(R Z5839 u117 117),Z1585,Z1585⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6818 u88 88),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3519,(R (R Z7696 u28 28) u88 88),Z3519,Z3519⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5299 u117 117),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1818,(R Z6114 u10 10),Z1818,Z1818⟩,⟨Z2722,(R Z7037 u10 10),Z2722,Z2722⟩,Z3741⟩,⟨⟨(R u20 Z976 20),(R Z5519 u93 93),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1975,(R Z6408 u88 88),Z1975,Z1975⟩,⟨(R u121 Z2959 121),(R (R Z7163 u10 10) u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4328,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1088,(R Z5564 u93 93),Z1088,Z1088⟩,⟨(R u71 Z2021 71),Z6464,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3057 121),(R (R Z7253 u28 28) u108 108),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z289,Z4626,Z289,Z289⟩,⟨Z1374,Z5692,Z1374,Z1374⟩,⟨Z2313,Z6680,Z2313,Z2313⟩,⟨Z3333,Z7549,Z3333,Z3333⟩⟩,⟨⟨(R Z519 u43 43),Z4889,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1654 u88 88),(R Z5958 u10 10),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u121 Z2547 121),(R Z6859 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3593,(R (R Z7763 u28 28) u108 108),Z3593,Z3593⟩⟩,⟨⟨Z811,Z5435,Z811,Z811⟩,⟨(R u116 Z1863 116),Z6184,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z7088 u10 10),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,Z3792⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4380 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1128 u88 88),Z5587,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2067,(R Z6510 u88 88),Z2067,Z2067⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7328 u108 108),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),Z4674,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1430,(R Z5734 u117 117),Z1430,Z1430⟩,⟨Z2401,(R Z6740 u10 10),Z2401,Z2401⟩,⟨Z3386,(R Z7591 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u80 Z583 80),(R Z5224 u93 93),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1712,Z5998,Z1712,Z1712⟩,⟨Z2632,(R Z6892 u10 10),Z2632,Z2632⟩,⟨Z3642,Z7820,Z3642,Z3642⟩⟩,⟨⟨(R u26 (R u20 Z875 20) 26),Z5462,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R Z1921 u117 117),Z6248,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2868,(R (R Z7107 u10 10) u88 88),Z2868,Z2868⟩,Z3858⟩⟩,⟨⟨⟨Z87,(R Z4418 u93 93),Z87,Z87⟩,⟨(R u71 Z1174 71),(R Z5628 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),(R Z6560 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3207 126),Z7367,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4777,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u93 93),Z5822,(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93)⟩,⟨Z2435,Z6799,Z2435,Z2435⟩,⟨Z3451,(R Z7629 u108 108),Z3451,Z3451⟩⟩,⟨⟨(R (R (R u14 (R Z677 u10 10) 14) u30 30) u46 46),Z5262,(R (R (R u14 (R Z677 u10 10) 14) u30 30) u46 46),(R (R (R u14 (R Z677 u10 10) 14) u30 30) u46 46)⟩,⟨(R Z1764 u106 106),Z6056,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2665,(R Z6961 u28 28),Z2665,Z2665⟩,Z3708⟩,⟨⟨Z943,Z5501,Z943,Z943⟩,⟨Z1954,Z6368,Z1954,Z1954⟩,⟨(R u57 Z2947 57),(R Z7138 u10 10),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3880⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4482,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5655,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R (R u107 Z2239 107) u108 108),Z6620,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3260,(R Z7516 u88 88),Z3260,Z3260⟩⟩,⟨⟨(R u65 Z424 65),Z4838,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1597,Z5845,Z1597,Z1597⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z6831 u88 88),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3525,(R (R Z7708 u88 88) u108 108),Z3525,Z3525⟩⟩,⟨⟨(R u71 Z748 71),Z5306,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1823,(R (R Z6126 u10 10) u88 88),Z1823,Z1823⟩,⟨Z2732,(R (R Z7042 u10 10) u88 88),Z2732,Z2732⟩,Z3757⟩,⟨⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R Z5525 u93 93),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R u7 Z1984 7),Z6414,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2963 121),Z7176,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4347,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1098 u30 30),(R (R Z5568 u93 93) u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2031,Z6476,Z2031,Z2031⟩,⟨Z3071,(R Z7268 u108 108),Z3071,Z3071⟩⟩,⟨⟨Z296,Z4641,Z296,Z296⟩,⟨Z1378,Z5697,Z1378,Z1378⟩,⟨(R Z2320 u46 46),(R Z6700 u108 108),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3351,Z7558,Z3351,Z3351⟩⟩,⟨⟨Z540,Z4896,Z540,Z540⟩,⟨(R u1 Z1672 1),Z5968,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2579,(R Z6870 u108 108),Z2579,Z2579⟩,⟨Z3608,(R Z7772 u108 108),Z3608,Z3608⟩⟩,⟨⟨(R u1 Z830 1),Z5442,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1879,(R Z6194 u28 28),Z1879,Z1879⟩,⟨(R u126 Z2818 126),(R Z7092 u10 10),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4396 u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1137 7),Z5593,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u120 Z2072 120),(R (R Z6518 u88 88) u108 108),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),Z7337,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z4691,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1443 u90 90),Z5741,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2415,(R (R Z6744 u10 10) u108 108),Z2415,Z2415⟩,⟨Z3424,(R Z7596 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z599,(R Z5233 u93 93),Z599,Z599⟩,⟨(R u42 Z1729 42),Z6006,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R Z2638 u52 52),(R Z6896 u10 10),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3651,(R Z7839 u108 108),Z3651,Z3651⟩⟩,⟨⟨(R u26 Z882 26),Z5483,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1925,Z6272,Z1925,Z1925⟩,⟨(R u120 (R u116 Z2916 116) 120),(R (R (R Z7118 u10 10) u28 28) u88 88),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4440,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z1187 20),Z5633,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R (R (R u42 (R Z2161 u10 10) 42) u46 46) u58 58),Z6584,(R (R (R u42 (R Z2161 u10 10) 42) u46 46) u58 58),(R (R (R u42 (R Z2161 u10 10) 42) u46 46) u58 58)⟩,⟨Z3211,Z7493,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z364 71),(R Z4809 u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1560,Z5827,Z1560,Z1560⟩,⟨(R u107 Z2440 107),Z6803,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3456,(R Z7646 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z719 7),Z5286,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1790 u43 43),Z6076,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R (R Z6982 u28 28) u88 88),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3715⟩,⟨⟨Z961,Z5508,Z961,Z961⟩,⟨Z1961,Z6380,Z1961,Z1961⟩,⟨(R u121 Z2951 121),(R Z7145 u10 10),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4498 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1341,Z5661,Z1341,Z1341⟩,⟨(R u42 Z2254 42),Z6636,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u126 Z3293 126),(R Z7523 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4848,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1602 u93 93),Z5852,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u80 Z2489 80),(R (R Z6835 u88 88) u108 108),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3563,(R (R Z7729 u88 88) u108 108),Z3563,Z3563⟩⟩,⟨⟨(R u80 Z791 80),(R Z5418 u93 93),(R u80 Z791 80),(R u80 Z791 80)⟩,⟨Z1831,(R (R Z6132 u10 10) u28 28),Z1831,Z1831⟩,⟨Z2741,(R Z7054 u10 10),Z2741,Z2741⟩,Z3762⟩,⟨⟨Z1046,(R Z5530 u93 93),Z1046,Z1046⟩,⟨(R u7 Z1992 7),Z6424,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3018,Z7203,Z3018,Z3018⟩,Z4212⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31373 ok31373)
