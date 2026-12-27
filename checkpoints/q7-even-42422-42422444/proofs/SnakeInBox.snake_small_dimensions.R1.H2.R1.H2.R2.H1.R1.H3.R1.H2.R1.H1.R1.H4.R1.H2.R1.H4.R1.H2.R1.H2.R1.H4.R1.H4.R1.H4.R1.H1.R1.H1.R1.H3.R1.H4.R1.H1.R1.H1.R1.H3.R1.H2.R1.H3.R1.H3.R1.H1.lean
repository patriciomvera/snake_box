import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s34502 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94560952975371) (lf 6125039689778361270292) (lf 57349)) (node (lf 10773348923200854310916) (lf 98964502642712) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15772377291) (lf 963875879145439290) (lf 15772377291) (lf 15772377291)) (node (lf 141303419363505) (lf 1130534358420930582) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 13490004101) (lf 810742500255236140) (lf 7453250300183650320406) (lf 13490004101)) (node (lf 95119232770189) (lf 900814493943660588) (lf 95119232770189) (lf 95119232770189)) (node (lf 680005) (lf 1053965470992777280) (lf 680005) (lf 680005)) (node (lf 210015244697710) (lf 1130514568956166192) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 11879587985) (lf 1026926274868150279) (lf 8191291205416773091360) (lf 11879587985)) (node (lf 169328347742228) (lf 125354795581540) (lf 169328347742228) (lf 169328347742228)) (node (lf 123710025195735) (lf 1053959969005453398) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227941) (lf 6272568599774962565128) (lf 3227941) (lf 3227941))) (node (node (lf 119857237680266) (lf 1080989262411497483) (lf 7969930285327948841008) (lf 119857237680266)) (node (lf 15235326147) (lf 9150666019036560490540) (lf 15235326147) (lf 15235326147)) (node (lf 1108016365720846502) (lf 1103475376321282056) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3539285) (lf 1071931485487415304) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1138823) (lf 125351036649483) (lf 6494019607249497178132) (lf 1138823)) (node (lf 8412526040113556504708) (lf 1026926274868150296) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6376005711) (lf 1035945568885194810) (lf 6376005711) (lf 6376005711)) (node (lf 2056437) (lf 134700912394272) (lf 2056437) (lf 2056437))) (node (node (lf 1206988890464952330) (lf 864790093561856052) (lf 8191237156723686408214) (lf 1206988890464952330)) (node (lf 7449468967) (lf 98966516514868) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215151126) (lf 981902379933417544) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260675) (lf 138004682752110) (lf 3260675) (lf 3260675))) (node (node (lf 12013723795) (lf 119860190306376) (lf 7674755351953225105444) (lf 12013723795)) (node (lf 16711688373) (lf 8633886968994110799916) (lf 16711688373) (lf 16711688373)) (node (lf 141302345441441) (lf 126458467958886) (lf 141302345441441) (lf 141302345441441)) (node (lf 3457325) (lf 6493974564656153624584) (lf 3457325) (lf 3457325))) (node (node (lf 846763051944411276) (lf 126452897923174) (lf 1071971073275052112) (lf 846763051944411276)) (node (lf 56630151028807) (lf 8486367063997741006900) (lf 56630151028807) (lf 56630151028807)) (node (lf 1925227) (lf 1130525561388253192) (lf 1925227) (lf 1925227)) (node (lf 3539301) (lf 7453151215494289850380) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1409392645) (lf 98966516621364) (lf 972858889278636052) (lf 1409392645)) (node (lf 1351817) (lf 1026938369496236056) (lf 1351817) (lf 1351817)) (node (lf 1513271052884099144) (lf 125352782102586) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 2007269) (lf 1103496268921569316) (lf 2007269) (lf 2007269))) (node (node (lf 647179) (lf 1053941275965161483) (lf 7453277323980437848090) (lf 647179)) (node (lf 11215908654132681342992) (lf 1116998271174115392) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5973401673) (lf 123158725115976) (lf 5973401673) (lf 5973401673)) (node (lf 3195149) (lf 1103512764549021776) (lf 3195149) (lf 3195149))) (node (node (lf 85771907383428) (lf 1035945568885194763) (lf 936839987327451174) (lf 85771907383428)) (node (lf 12886466734) (lf 1008916279237083180) (lf 12886466734) (lf 12886466734)) (node (lf 15369789635) (lf 1117021365481701482) (lf 15369789635) (lf 15369789635)) (node (lf 3424567) (lf 7231871349203642138632) (lf 3424567) (lf 3424567))) (node (node (lf 123705863938193) (lf 10469457944) (lf 1071978764487606342) (lf 123705863938193)) (node (lf 48933703852103) (lf 8634040095779488186420) (lf 48933703852103) (lf 48933703852103)) (node (lf 9224444022773874507946) (lf 1103496267310956556) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3359091) (lf 6272640659568023879692) (lf 3359091) (lf 3359091)))) (node (node (node (lf 7231862348606289805445) (lf 125354795368459) (lf 8781370837496880168982) (lf 7231862348606289805445)) (node (lf 1053937981860438154) (lf 15033417752) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 123709085524113) (lf 9150485886046581620800) (lf 123709085524113) (lf 123709085524113)) (node (lf 2039929) (lf 1103478677137915946) (lf 2039929) (lf 2039929))) (node (node (lf 2214731789) (lf 125351036928007) (lf 7453277327278972731424) (lf 2214731789)) (node (lf 16174817457) (lf 15034171548) (lf 16174817457) (lf 16174817457)) (node (lf 136354006221000) (lf 1026940576170016854) (lf 136354006221000) (lf 136354006221000)) (node (lf 3326231) (lf 5903624711100845686792) (lf 3326231) (lf 3326231))) (node (node (lf 48929945346069) (lf 126458870685798) (lf 936842186350706730) (lf 48929945346069)) (node (lf 141300197744801) (lf 1026943871886327852) (lf 141300197744801) (lf 141300197744801)) (node (lf 134155788124324) (lf 9150639029324633423974) (lf 134155788124324) (lf 134155788124324)) (node (lf 3227975) (lf 7969786148149640167432) (lf 3227975) (lf 3227975))) (node (node (lf 12013838499) (lf 119858310512664) (lf 12013838499) (lf 12013838499)) (node (lf 119310502109321) (lf 8486529193584326639668) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507192058063) (lf 1103466581167652886) (lf 132507192058063) (lf 132507192058063)) (node (lf 3383707) (lf 7674755338759085572108) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548869) (lf 3892510731) (lf 720657308937617428) (lf 548869)) (node (lf 11611185315) (lf 14630207512) (lf 11611185315) (lf 11611185315)) (node (lf 14027415749) (lf 1053947873035026490) (lf 14027415749) (lf 14027415749)) (node (lf 140753663541424) (lf 1130500273828397082) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 106507) (lf 119858310512647) (lf 7674638250666331865110) (lf 106507)) (node (lf 103915460010125) (lf 1080958479038808108) (lf 103915460010125) (lf 103915460010125)) (node (lf 5973254165) (lf 8486529200181396406336) (lf 5973254165) (lf 5973254165)) (node (lf 17249018081) (lf 1130522265537675312) (lf 17249018081) (lf 17249018081))) (node (node (lf 1204243) (lf 1053947875249963072) (lf 855777398694952996) (lf 1204243)) (node (lf 12685058213) (lf 1080992563899269226) (lf 12685058213) (lf 12685058213)) (node (lf 1008928926708973774) (lf 125359359737956) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3227943) (lf 675614715594063880) (lf 3227943) (lf 3227943))) (node (node (lf 88521223397517) (lf 1117018061242564708) (lf 936856487383924804) (lf 88521223397517)) (node (lf 6778593349) (lf 900818886352912436) (lf 6778593349) (lf 6778593349)) (node (lf 8121098343) (lf 138001461084168) (lf 8121098343) (lf 8121098343)) (node (lf 3490135) (lf 8191327221019652587528) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1204363) (lf 131948911722503) (lf 855780696156143636) (lf 1204363)) (node (lf 10847144907794593103878) (lf 1116998268757737496) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449731147) (lf 136354072559674) (lf 7449731147) (lf 7449731147)) (node (lf 2056439) (lf 1103512761327796256) (lf 2056439) (lf 2056439))) (node (node (lf 10537279629) (lf 900818890849321012) (lf 999881586957139990) (lf 10537279629)) (node (lf 16040468655) (lf 15033663546) (lf 16040468655) (lf 16040468655)) (node (lf 119311441748119) (lf 8634040106774604464200) (lf 119311441748119) (lf 119311441748119)) (node (lf 3350935) (lf 1103500669115629636) (lf 3350935) (lf 3350935))) (node (node (lf 7748434236364146507923) (lf 1035937872303685643) (lf 765703200816054310) (lf 7748434236364146507923)) (node (lf 32439015923739) (lf 119858310627372) (lf 32439015923739) (lf 32439015923739)) (node (lf 1153045214564909216) (lf 131956026097776) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3244337) (lf 7453205256490795139080) (lf 3244337) (lf 3244337))) (node (node (lf 6375612447) (lf 1080992562758418538) (lf 936856480001867844) (lf 6375612447)) (node (lf 56630687883331) (lf 7896107282434980642868) (lf 56630687883331) (lf 56630687883331)) (node (lf 1630363545429098570) (lf 1130484879725854732) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3359083) (lf 8781316788803793485836) (lf 3359083) (lf 3359083)))) (node (node (node (lf 4630683653) (lf 105563585773579) (lf 8191264177221939052564) (lf 4630683653)) (node (lf 32438747504683) (lf 1117010363385823256) (lf 32438747504683) (lf 32438747504683)) (node (lf 1513271052884049936) (lf 126452293746746) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 8121147495) (lf 1130500274633703462) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187979) (lf 1080962875944468532) (lf 909811792090808346) (lf 1187979)) (node (lf 11879702701) (lf 123158725361736) (lf 11879702701) (lf 11879702701)) (node (lf 66526426882073) (lf 9150611991234194735176) (lf 66526426882073) (lf 66526426882073)) (node (lf 3162383) (lf 5534653800828964536328) (lf 3162383) (lf 3162383))) (node (node (lf 98966516703364) (lf 117656804900950) (lf 8781559997477323096102) (lf 98966516703364)) (node (lf 1564846) (lf 9150485875051465343020) (lf 1564846) (lf 1564846)) (node (lf 15504007331) (lf 136354475262072) (lf 15504007331) (lf 15504007331)) (node (lf 3440955) (lf 7969741112153366380552) (lf 3440955) (lf 3440955))) (node (node (lf 123156108116112) (lf 14631010328) (lf 123156108116112) (lf 123156108116112)) (node (lf 48933166964745) (lf 1026940573888315444) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826572574823) (lf 1103472078591655956) (lf 69826572574823) (lf 69826572574823)) (node (lf 3539315) (lf 8191102043237306908684) (lf 3539315) (lf 3539315)))) (node (node (node (lf 319495) (lf 126454307315814) (lf 738672806958759958) (lf 319495)) (node (lf 26941055131685) (lf 1117018059967332376) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728595) (lf 8412679173491640680512) (lf 1728595) (lf 1728595)) (node (lf 16712130777) (lf 134701583482922) (lf 16712130777) (lf 16712130777))) (node (node (lf 3288473609) (lf 128649974464523) (lf 972881983854805024) (lf 3288473609)) (node (lf 1466419) (lf 131956026343536) (lf 1466419) (lf 1466419)) (node (lf 122610245066907) (lf 1053965472469172310) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522841) (lf 6493920521460625080328) (lf 3522841) (lf 3522841))) (node (node (lf 18143619751945) (lf 128657893974122) (lf 7969903260431649685546) (lf 18143619751945)) (node (lf 12953460897) (lf 1117015864433901612) (lf 12953460897) (lf 12953460897)) (node (lf 7449927719) (lf 1117019159881777254) (lf 7449927719) (lf 7449927719)) (node (lf 3162443) (lf 936853185225162760) (lf 3162443) (lf 3162443))) (node (node (lf 15235080355) (lf 1080958476085461016) (lf 15235080355) (lf 15235080355)) (node (lf 118760746287240) (lf 1026919679543509044) (lf 118760746287240) (lf 118760746287240)) (node (lf 1080995317913796814) (lf 1103478675795738646) (lf 1080995317913796814) (lf 1080995317913796814)) (node (lf 3506559) (lf 6124994653782087483412) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 548883) (lf 109955994812423) (lf 8191075026037589147668) (lf 548883)) (node (lf 12148121765) (lf 128649974464536) (lf 12148121765) (lf 12148121765)) (node (lf 13960298692) (lf 963880277192015930) (lf 13960298692) (lf 13960298692)) (node (lf 974947) (lf 1130517866014703642) (lf 974947) (lf 974947))) (node (node (lf 1155211) (lf 1035922479140667403) (lf 909831588400414742) (lf 1155211)) (node (lf 846771849111306380) (lf 963869286773473332) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 52232775721031) (lf 8634112159970596012096) (lf 52232775721031) (lf 52232775721031)) (node (lf 17248821441) (lf 138001864179780) (lf 17248821441) (lf 17248821441))) (node (node (lf 1812127763) (lf 1116998269764829248) (lf 909831589339938852) (lf 1812127763)) (node (lf 3422871575) (lf 136349911859320) (lf 3422871575) (lf 3422871575)) (node (lf 123710025179345) (lf 136354476015736) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162411) (lf 8191029983444245594120) (lf 3162411) (lf 3162411))) (node (node (lf 103914386186381) (lf 1053968765970890854) (lf 114361960628294) (lf 103914386186381)) (node (lf 15369543875) (lf 1080962874132086836) (lf 15369543875) (lf 15369543875)) (node (lf 7584129097) (lf 137997836664840) (lf 7584129097) (lf 7584129097)) (node (lf 3277151) (lf 5903624713299868942348) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1597587) (lf 136348502523928) (lf 909831588266197012) (lf 1597587)) (node (lf 11879637157) (lf 123158724673560) (lf 11879637157) (lf 11879637157)) (node (lf 14027448523) (lf 128657893703738) (lf 14027448523) (lf 14027448523)) (node (lf 2056419) (lf 1130496975964553252) (lf 2056419) (lf 2056419))) (node (node (lf 11610988677) (lf 123157383012404) (lf 8191291199919214952470) (lf 11610988677)) (node (lf 12819226791) (lf 136349911810106) (lf 12819226791) (lf 12819226791)) (node (lf 135804653068439) (lf 123159933681736) (lf 135804653068439) (lf 135804653068439)) (node (lf 3383707) (lf 134704670638150) (lf 3383707) (lf 3383707))) (node (node (lf 3556941843) (lf 1080973869248479243) (lf 7453277330577507614758) (lf 3556941843)) (node (lf 1414162721943142426) (lf 7896071249239915102252) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6913040483) (lf 1080989269927788644) (lf 6913040483) (lf 6913040483)) (node (lf 3375413) (lf 6272631650169745866760) (lf 3375413) (lf 3375413))) (node (node (lf 1318945) (lf 1117024658043895920) (lf 936859778536783942) (lf 1318945)) (node (lf 98531217821732469624815622) (lf 8486403092794760036404) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13355938164155175485482) (lf 1103475376589717516) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3539307) (lf 675616914617319436) (lf 3539307) (lf 3539307)))) (node (node (node (lf 11074084997) (lf 117658214293590) (lf 6125039690877872898070) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 128657491050520) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 123709085573321) (lf 1117024657037197370) (lf 123709085573321) (lf 123709085573321)) (node (lf 8523800663) (lf 134701315047462) (lf 8523800663) (lf 8523800663))) (node (node (lf 1433739) (lf 105562444922938) (lf 7453223284083444187168) (lf 1433739)) (node (lf 16174686383) (lf 1080973872201597000) (lf 16174686383) (lf 16174686383)) (node (lf 66526426767385) (lf 9150620998433449492552) (lf 66526426767385) (lf 66526426767385)) (node (lf 3293455) (lf 6272523563778688778248) (lf 3293455) (lf 3293455))) (node (node (lf 5838675991) (lf 126458467762187) (lf 855780697632538666) (lf 5838675991)) (node (lf 175926222913568) (lf 9150548925446248644652) (lf 175926222913568) (lf 175926222913568)) (node (lf 1876069) (lf 1035953267077333092) (lf 1876069) (lf 1876069)) (node (lf 3375425) (lf 855777396815904776) (lf 3375425) (lf 3375425))) (node (node (lf 1335331) (lf 128653330300952) (lf 1335331) (lf 1335331)) (node (lf 5973286981) (lf 1117012566435889204) (lf 5973286981) (lf 5973286981)) (node (lf 69826438324303) (lf 138001461182484) (lf 69826438324303) (lf 69826438324303)) (node (lf 3424633) (lf 7453277316283856453644) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1368199) (lf 131951865233419) (lf 855775198732140566) (lf 1368199)) (node (lf 1351106279510458404) (lf 126452293746712) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5839151123) (lf 9150548936441364922432) (lf 5839151123) (lf 5839151123)) (node (lf 2056411) (lf 1103512761998884906) (lf 2056411) (lf 2056411))) (node (node (lf 5436219409) (lf 136348502523962) (lf 8191237162221244547104) (lf 5436219409)) (node (lf 417827) (lf 126458870857830) (lf 417827) (lf 417827)) (node (lf 1126021967331803290) (lf 8855464093750886432854) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3277083) (lf 7453151213295266594824) (lf 3277083) (lf 3277083))) (node (node (lf 10330573015638421454868) (lf 136354475335800) (lf 909831590145245232) (lf 10330573015638421454868)) (node (lf 9445602264933595480224) (lf 8855464070661142249516) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 61029808136231) (lf 1103458883646619656) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178833) (lf 882780298453483528) (lf 3178833) (lf 3178833))) (node (node (lf 1351717) (lf 900818886352863256) (lf 1351717) (lf 1351717)) (node (lf 58829174300739) (lf 1035926878798266420) (lf 58829174300739) (lf 58829174300739)) (node (lf 1076488969238724782) (lf 1103489670912180246) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 15033491467) (lf 675621312663830548) (lf 15033491467) (lf 15033491467))))) (node (node (node (node (lf 1138821) (lf 14630871064) (lf 7453223277486374420500) (lf 1138821)) (node (lf 15369412773) (lf 900825483422728216) (lf 15369412773) (lf 15369412773)) (node (lf 13960249484) (lf 1080973869248479290) (lf 13960249484) (lf 13960249484)) (node (lf 811059) (lf 1130500274231050272) (lf 811059) (lf 811059))) (node (node (lf 1155085) (lf 1116987273641295883) (lf 1071961174986047510) (lf 1155085)) (node (lf 3288719399) (lf 1035926880811532340) (lf 3288719399) (lf 3288719399)) (node (lf 52232641470487) (lf 8855491103254022799424) (lf 52232641470487) (lf 52232641470487)) (node (lf 3195139) (lf 138002669486160) (lf 3195139) (lf 3195139))) (node (node (lf 10403094675) (lf 105562445430848) (lf 909817289648947236) (lf 10403094675)) (node (lf 170432221560854) (lf 981883686356418604) (lf 170432221560854) (lf 170432221560854)) (node (lf 123710025113761) (lf 125358956331108) (lf 123710025113761) (lf 123710025113761)) (node (lf 3309867) (lf 7453178234893030866952) (lf 3309867) (lf 3309867))) (node (node (lf 103914386137229) (lf 1080990363735162982) (lf 972888582937837642) (lf 103914386137229)) (node (lf 15369543813) (lf 7896071253637961613364) (lf 15369543813) (lf 15369543813)) (node (lf 1621357445350457416) (lf 1130517864806744072) (lf 1621357445350457416) (lf 1621357445350457416)) (node (lf 3375461) (lf 6493920523659648335884) (lf 3375461) (lf 3375461)))) (node (node (node (lf 872488965) (lf 94568469331979) (lf 1071961174851829780) (lf 872488965)) (node (lf 11879637129) (lf 1080973869248479256) (lf 11879637129) (lf 11879637129)) (node (lf 16040714443) (lf 1035953265466703930) (lf 16040714443) (lf 16040714443)) (node (lf 1859763) (lf 1103489671851704356) (lf 1859763) (lf 1859763))) (node (node (lf 139271) (lf 1035926879402246196) (lf 855775199000576026) (lf 139271)) (node (lf 35737416622125) (lf 123158188490816) (lf 35737416622125) (lf 35737416622125)) (node (lf 1108004270019068054) (lf 119860190232648) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3260681) (lf 1103496271471706186) (lf 3260681) (lf 3260681))) (node (node (lf 10182836929063844724740) (lf 123159664713814) (lf 972881984257458214) (lf 10182836929063844724740)) (node (lf 12685058221) (lf 8855301941074556616748) (lf 12685058221) (lf 12685058221)) (node (lf 6913024035) (lf 1080990369439416422) (lf 6913024035) (lf 6913024035)) (node (lf 3506485) (lf 7453223270889304653832) (lf 3506485) (lf 3506485))) (node (node (lf 1297054836638023696) (lf 131950724497520) (lf 999913472794427462) (lf 1297054836638023696)) (node (lf 44535120453701) (lf 900818889976905780) (lf 44535120453701) (lf 44535120453701)) (node (lf 1126030764498763978) (lf 134702926233612) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 3309935) (lf 720652910891106316) (lf 3309935) (lf 3309935)))) (node (node (node (lf 13221601413) (lf 15033663495) (lf 7453205264187376533526) (lf 13221601413)) (node (lf 129204227498147) (lf 125359358771224) (lf 129204227498147) (lf 129204227498147)) (node (lf 16175079633) (lf 981894682815037504) (lf 16175079633) (lf 16175079633)) (node (lf 974935) (lf 1103496269055787046) (lf 974935) (lf 974935))) (node (node (lf 1695919) (lf 15032860679) (lf 8191102054232423186464) (lf 1695919)) (node (lf 16174686381) (lf 123159664885846) (lf 16174686381) (lf 16174686381)) (node (lf 136904298930377) (lf 1053952272424058952) (lf 136904298930377) (lf 136904298930377)) (node (lf 3211543) (lf 7453115184498247565320) (lf 3211543) (lf 3211543))) (node (node (lf 117657878806662) (lf 136354072559627) (lf 972881984525893674) (lf 117657878806662)) (node (lf 12953575585) (lf 1035947772606201900) (lf 12953575585) (lf 12953575585)) (node (lf 125909316706469) (lf 9150666049822886068324) (lf 125909316706469) (lf 125909316706469)) (node (lf 3547567) (lf 7231916385199915925512) (lf 3547567) (lf 3547567))) (node (node (lf 3422871587) (lf 94561892663320) (lf 3422871587) (lf 3422871587)) (node (lf 5436416009) (lf 1053965470187470900) (lf 5436416009) (lf 5436416009)) (node (lf 110620845065368920025317422) (lf 1130517865612050452) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3187075) (lf 7453367388276404027404) (lf 3187075) (lf 3187075)))) (node (node (node (lf 79791760533807327459983364) (lf 136349911810059) (lf 7969741119849947774998) (lf 79791760533807327459983364)) (node (lf 97318390292645) (lf 1117024657037197336) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569923) (lf 1117012567241195584) (lf 14698569923) (lf 14698569923)) (node (lf 2105533) (lf 1130511270421233712) (lf 2105533) (lf 2105533))) (node (node (lf 14026940557) (lf 900825487650652224) (lf 999887084515278880) (lf 14026940557)) (node (lf 1482805) (lf 15033663614) (lf 1482805) (lf 1482805)) (node (lf 69825364418639) (lf 9150621006130030886998) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244321) (lf 5682272789415183171592) (lf 3244321) (lf 3244321))) (node (node (lf 1269787) (lf 1035953267681312868) (lf 909823886718713904) (lf 1269787)) (node (lf 5033746499) (lf 9150620983040286703660) (lf 5033746499) (lf 5033746499)) (node (lf 1108016365720846502) (lf 1103469878763061256) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3375445) (lf 909801896486158344) (lf 3375445) (lf 3375445))) (node (node (lf 55528894341157) (lf 1035926877187244056) (lf 55528894341157) (lf 55528894341157)) (node (lf 14698537163) (lf 9150666023434607001652) (lf 14698537163) (lf 14698537163)) (node (lf 62129856716849) (lf 1103496267982045206) (lf 62129856716849) (lf 62129856716849)) (node (lf 10469179403) (lf 8191029990041315360788) (lf 10469179403) (lf 10469179403)))))) (node (node (node (node (node (lf 90117) (lf 94567328481304) (lf 6272613642368306118676) (lf 90117)) (node (lf 10773348927598900822020) (lf 105557411708952) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 129207314800843) (lf 123158187737146) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507191877809) (lf 1130494776270176282) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 13490069641) (lf 94561892663307) (lf 7969759134248457289750) (lf 13490069641)) (node (lf 103915460059277) (lf 119858311430188) (lf 103915460059277) (lf 103915460059277)) (node (lf 679957) (lf 1080987068757049408) (lf 679957) (lf 679957)) (node (lf 210015244697694) (lf 1103496269726875696) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 14027071633) (lf 1026926274868150283) (lf 855775199671664676) (lf 14027071633)) (node (lf 12685058227) (lf 1080990364876013670) (lf 12685058227) (lf 12685058227)) (node (lf 123710025195727) (lf 9150666042126304673878) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309861) (lf 6493929528659879837704) (lf 3309861) (lf 3309861))) (node (node (lf 981870491076804746) (lf 1117018059967332359) (lf 8781623053369664536624) (lf 981870491076804746)) (node (lf 15235375299) (lf 1080958477025542188) (lf 15235375299) (lf 15235375299)) (node (lf 7584145509) (lf 1103478674856214536) (lf 7584145509) (lf 7584145509)) (node (lf 3359063) (lf 7969903241739952013320) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1204359) (lf 126452897726488) (lf 855777397621211156) (lf 1204359)) (node (lf 1368103) (lf 1035933474257109016) (lf 1368103) (lf 1368103)) (node (lf 7449747535) (lf 15034171450) (lf 7449747535) (lf 7449747535)) (node (lf 2007267) (lf 1103492970118201376) (lf 2007267) (lf 2007267))) (node (node (lf 1206988890263601156) (lf 864790088797028363) (lf 909809593067552790) (lf 1206988890263601156)) (node (lf 11879702699) (lf 105563585773626) (lf 11879702699) (lf 11879702699)) (node (lf 103367511405016791359471638) (lf 1008923977697640520) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3285391) (lf 134703328313412) (lf 3285391) (lf 3285391))) (node (node (lf 14161207443) (lf 119860190339144) (lf 7969903257133114802212) (lf 14161207443)) (node (lf 2039989) (lf 8855247897879028072492) (lf 2039989) (lf 2039989)) (node (lf 141302345375905) (lf 1080992568060018794) (lf 141302345375905) (lf 141302345375905)) (node (lf 3522861) (lf 855771899257683976) (lf 3522861) (lf 3522861))) (node (node (lf 846764701413179532) (lf 126452293746699) (lf 999917877283504216) (lf 846764701413179532)) (node (lf 56630687899719) (lf 8633941016587685855284) (lf 56630687899719) (lf 56630687899719)) (node (lf 61030076801067) (lf 1103512759717183496) (lf 61030076801067) (lf 61030076801067)) (node (lf 3178857) (lf 7674512144379207122956) (lf 3178857) (lf 3178857)))) (node (node (node (lf 2483134469) (lf 10469457931) (lf 999880487445512212) (lf 2483134469)) (node (lf 1450121) (lf 1035945568885194776) (lf 1450121) (lf 1450121)) (node (lf 1513254010252492816) (lf 1053968763756265530) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2007221) (lf 1103500666968145956) (lf 2007221) (lf 2007221))) (node (node (lf 647199) (lf 1053941278180196404) (lf 909831588668850202) (lf 647199)) (node (lf 11216124826914795126800) (lf 105563586281536) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8120901719) (lf 8486529204579442917448) (lf 8120901719) (lf 8120901719)) (node (lf 3244301) (lf 1103503968992739416) (lf 3244301) (lf 3244301))) (node (node (lf 98966516703378) (lf 1080981565829988359) (lf 972868784883286054) (lf 98966516703378)) (node (lf 1573055) (lf 8486403088396713525292) (lf 1573055) (lf 1573055)) (node (lf 15369789603) (lf 128657893867626) (lf 15369789603) (lf 15369789603)) (node (lf 3522871) (lf 747672309632122888) (lf 3522871) (lf 3522871))) (node (node (lf 123708011454621) (lf 105563585773592) (lf 7969930299621600002122) (lf 123708011454621)) (node (lf 5436416071) (lf 8855401024664405458996) (lf 5436416071) (lf 5436416071)) (node (lf 1957999) (lf 1130517865075179532) (lf 1957999) (lf 1957999)) (node (lf 3391859) (lf 855775198061051916) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1105927) (lf 125354795688036) (lf 6125057705276382412822) (lf 1105927)) (node (lf 1053936882281627786) (lf 1035953265466703896) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 132505178546321) (lf 900825487046672448) (lf 132505178546321) (lf 132505178546321)) (node (lf 8121147481) (lf 1130500274902138922) (lf 8121147481) (lf 8121147481))) (node (node (lf 3288473613) (lf 125351036928011) (lf 882809991307231264) (lf 3288473613)) (node (lf 16174686353) (lf 125358956576868) (lf 16174686353) (lf 16174686353)) (node (lf 1117015867454570696) (lf 1035947775424774230) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3408153) (lf 6051198663690790535176) (lf 3408153) (lf 3408153))) (node (node (lf 18143619768329) (lf 126458870415371) (lf 972870983906541610) (lf 18143619768329)) (node (lf 12953559217) (lf 1035951071141085228) (lf 12953559217) (lf 12953559217)) (node (lf 1892455) (lf 1053968765098475622) (lf 1892455) (lf 1892455)) (node (lf 3260743) (lf 882809989696618504) (lf 3260743) (lf 3260743))) (node (node (lf 15235063971) (lf 123156845395992) (lf 15235063971) (lf 15235063971)) (node (lf 119311039013001) (lf 8634103146174271488052) (lf 119311039013001) (lf 119311039013001)) (node (lf 132507192058031) (lf 1103472078725873686) (lf 132507192058031) (lf 132507192058031)) (node (lf 3408255) (lf 7969903243938975268876) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 286727) (lf 105562176487448) (lf 7453205263087864905748) (lf 286727)) (node (lf 12148056227) (lf 15032860696) (lf 12148056227) (lf 12148056227)) (node (lf 14027415693) (lf 1080969471201902650) (lf 14027415693) (lf 14027415693)) (node (lf 132507124760752) (lf 138001461231642) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 221195) (lf 123156846174252) (lf 7969786155846221561878) (lf 221195)) (node (lf 846773498580123812) (lf 1116987276057837612) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 565269) (lf 8634103152771341254720) (lf 565269) (lf 565269)) (node (lf 17249018049) (lf 1130525564072607792) (lf 17249018049) (lf 17249018049))) (node (node (lf 1543675923) (lf 1080969471201902599) (lf 7453250307880231714852) (lf 1543675923)) (node (lf 12685058197) (lf 1117021360918298730) (lf 12685058197) (lf 12685058197)) (node (lf 123160269373646) (lf 126458871365734) (lf 123160269373646) (lf 123160269373646)) (node (lf 3260711) (lf 7453160220494521352200) (lf 3260711) (lf 3260711))) (node (node (lf 103914654638235) (lf 125353386295396) (lf 972885284402954308) (lf 103914654638235)) (node (lf 11953940559313576148996) (lf 123157382381620) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7584145481) (lf 1103489669972656136) (lf 7584145481) (lf 7584145481)) (node (lf 3539287) (lf 8781623031379431981064) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1335435) (lf 131950455947288) (lf 7453277320681902964756) (lf 1335435)) (node (lf 15503515811) (lf 105561572507672) (lf 15503515811) (lf 15503515811)) (node (lf 6375989319) (lf 14630764602) (lf 6375989319) (lf 6375989319)) (node (lf 2023651) (lf 1130534359092019232) (lf 2023651) (lf 2023651))) (node (node (lf 11611021453) (lf 963869285364187188) (lf 1071939182068809750) (lf 11611021453)) (node (lf 11745452199) (lf 125354795368506) (lf 11745452199) (lf 11745452199)) (node (lf 135804653084887) (lf 8855401035659521736776) (lf 135804653084887) (lf 135804653084887)) (node (lf 3449251) (lf 1130522266879852612) (lf 3449251) (lf 3449251))) (node (node (lf 1220629) (lf 1053952273028038728) (lf 7453250308979743342630) (lf 1220629)) (node (lf 172627285393450) (lf 123156845510700) (lf 172627285393450) (lf 172627285393450)) (node (lf 1153045214564843680) (lf 136354072608888) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3260721) (lf 7674566185375712411656) (lf 3260721) (lf 3260721))) (node (node (lf 2080595991) (lf 1117021358502264843) (lf 972885277557702724) (lf 2080595991)) (node (lf 56630687948871) (lf 981894682009731124) (lf 56630687948871) (lf 56630687948871)) (node (lf 1630363545429098538) (lf 1103472078054785036) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3391851) (lf 6051207673089068548108) (lf 3391851) (lf 3391851)))) (node (node (node (lf 4630814725) (lf 109961632866376) (lf 8781559987581718446100) (lf 4630814725)) (node (lf 32438613270563) (lf 117656200593432) (lf 32438613270563) (lf 32438613270563)) (node (lf 14027448521) (lf 1080992560946430010) (lf 14027448521) (lf 14027448521)) (node (lf 8121147479) (lf 134702926446630) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187975) (lf 1116991671687872523) (lf 7674755346455666966554) (lf 1187975)) (node (lf 106114751783085) (lf 1026930676673052744) (lf 106114751783085) (lf 106114751783085)) (node (lf 8120901705) (lf 1026930674659786824) (lf 8120901705) (lf 8120901705)) (node (lf 3211535) (lf 5682227753418909384712) (lf 3211535) (lf 3211535))) (node (node (lf 1237015) (lf 125358956118027) (lf 8191291208715307974694) (lf 1237015)) (node (lf 1581121) (lf 900814491930394668) (lf 1581121) (lf 1581121)) (node (lf 15772442819) (lf 8634112179761805312100) (lf 15772442819) (lf 15772442819)) (node (lf 3473723) (lf 8191102041038283653128) (lf 3473723) (lf 3473723))) (node (node (lf 123158188531868) (lf 15033663512) (lf 123158188531868) (lf 123158188531868)) (node (lf 4899528713) (lf 1035947773143072820) (lf 4899528713) (lf 4899528713)) (node (lf 62129856897103) (lf 1103473178103300116) (lf 62129856897103) (lf 62129856897103)) (node (lf 3252619) (lf 855777397084340236) (lf 3252619) (lf 3252619)))) (node (node (node (lf 581639) (lf 128653330300939) (lf 7453223278585886048278) (lf 581639)) (node (lf 26941055131661) (lf 125352782102552) (lf 26941055131661) (lf 26941055131661)) (node (lf 712787) (lf 8486466149786613104704) (lf 712787) (lf 712787)) (node (lf 17249018073) (lf 1103492970789290026) (lf 17249018073) (lf 17249018073))) (node (node (lf 5435957257) (lf 128652189450298) (lf 1071961175657136160) (lf 5435957257)) (node (lf 434227) (lf 136354072854648) (lf 434227) (lf 434227)) (node (lf 122610245001371) (lf 1117015867252473942) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162395) (lf 855765302187819016) (lf 3162395) (lf 3162395))) (node (node (lf 48930482233365) (lf 131956428636167) (lf 8191264189316566958122) (lf 48930482233365)) (node (lf 17248559281) (lf 123156846067756) (lf 17248559281) (lf 17248559281)) (node (lf 6912794663) (lf 9150666053121420951658) (lf 6912794663) (lf 6912794663)) (node (lf 3195211) (lf 972881982244192264) (lf 3195211) (lf 3195211))) (node (node (lf 12013887651) (lf 1116987273641295896) (lf 12013887651) (lf 12013887651)) (node (lf 118761216090248) (lf 8634112153373526245428) (lf 118761216090248) (lf 118761216090248)) (node (lf 1080995317913796782) (lf 1130500273559961622) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3539327) (lf 6272568606372032331796) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 548899) (lf 109960223064088) (lf 6272631656766815633428) (lf 548899)) (node (lf 11611185285) (lf 131948912001048) (lf 11611185285) (lf 11611185285)) (node (lf 114362766885004) (lf 123158724673594) (lf 114362766885004) (lf 114362766885004)) (node (lf 974931) (lf 1130534358689366042) (lf 974931) (lf 974931))) (node (node (lf 1269899) (lf 1053936880133685292) (lf 936853186164686870) (lf 1269899)) (node (lf 846773498580074636) (lf 119858848301108) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 52232775720983) (lf 8855473088855513284672) (lf 52232775720983) (lf 52232775720983)) (node (lf 1157561459784024256) (lf 16845881414) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 5570224147) (lf 1116998268757737483) (lf 972881984123240484) (lf 5570224147)) (node (lf 7986274327) (lf 7084360466799689891884) (lf 7986274327) (lf 7986274327)) (node (lf 141302345490649) (lf 15034171518) (lf 141302345490649) (lf 141302345490649)) (node (lf 3195179) (lf 8781325793804024987656) (lf 3195179) (lf 3195179))) (node (node (lf 88521223348365) (lf 1080990361923141639) (lf 118760007204934) (lf 88521223348365)) (node (lf 15369576645) (lf 1116991671687921716) (lf 15369576645) (lf 15369576645)) (node (lf 8121000009) (lf 1103492968507588616) (lf 8121000009) (lf 8121000009)) (node (lf 3318163) (lf 6051198665889813790732) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597603) (lf 136347495104523) (lf 936853186030469140) (lf 1597603)) (node (lf 1368229) (lf 1026930672914726936) (lf 1368229) (lf 1368229)) (node (lf 14966989007) (lf 131956428636218) (lf 14966989007) (lf 14966989007)) (node (lf 2056403) (lf 1103478676735262756) (lf 2056403) (lf 2056403))) (node (node (lf 11611119757) (lf 1026919677798285319) (lf 8781623039076013375510) (lf 11611119757)) (node (lf 16040452263) (lf 900825489059938368) (lf 16040452263) (lf 16040452263)) (node (lf 1108007568621101266) (lf 1026940575230492744) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3178761) (lf 134705073340486) (lf 3178761) (lf 3178761))) (node (node (lf 1677893637) (lf 1117002667811340360) (lf 104464745283622) (lf 1677893637)) (node (lf 12953559221) (lf 1008911881190506540) (lf 12953559221) (lf 12953559221)) (node (lf 7181475939) (lf 1117018066946818148) (lf 7181475939) (lf 7181475939)) (node (lf 3391797) (lf 6493992579054663139336) (lf 3391797) (lf 3391797))) (node (node (lf 35736342749209) (lf 1117024657037197323) (lf 972888576092618822) (lf 35736342749209)) (node (lf 98531217821735768226848774) (lf 8633977045384704884788) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407411962027) (lf 1130496974353940492) (lf 131407411962027) (lf 131407411962027)) (node (lf 3162479) (lf 7453160222693544607756) (lf 3162479) (lf 3162479)))) (node (node (node (lf 13221568645) (lf 14631010311) (lf 6493974572352735019030) (lf 13221568645)) (node (lf 90068884532267569981440010) (lf 131956025983000) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15101206729) (lf 131949851967546) (lf 15101206729) (lf 15101206729)) (node (lf 1040503) (lf 137999849930790) (lf 1040503) (lf 1040503))) (node (node (lf 1695883) (lf 109960223064122) (lf 747685503771656224) (lf 1695883)) (node (lf 132504104607919) (lf 1117002669220626504) (lf 132504104607919) (lf 132504104607919)) (node (lf 123709622509769) (lf 1035937873914544200) (lf 123709622509769) (lf 123709622509769)) (node (lf 3326223) (lf 6493884492663606050824) (lf 3326223) (lf 3326223))) (node (node (lf 5838725143) (lf 126458468065382) (lf 7453277332776530870314) (lf 5838725143)) (node (lf 12953575613) (lf 963864886713696300) (lf 12953575613) (lf 12953575613)) (node (lf 6778806309) (lf 8855491123045232099428) (lf 6778806309) (lf 6778806309)) (node (lf 3408193) (lf 765686708141637640) (lf 3408193) (lf 3408193))) (node (node (lf 2617548835) (lf 131951865233432) (lf 2617548835) (lf 2617548835)) (node (lf 48933166948361) (lf 119858848055348) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826438324271) (lf 1103489670777962516) (lf 69826438324271) (lf 69826438324271)) (node (lf 3449251) (lf 7674638245168773726220) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1122313) (lf 131951865454704) (lf 747680006213517334) (lf 1122313)) (node (lf 1351106279510458380) (lf 1080992560946429976) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14698602707) (lf 963875881829974080) (lf 14698602707) (lf 14698602707)) (node (lf 2105595) (lf 1130534359763107882) (lf 2105595) (lf 2105595))) (node (node (lf 9731940489) (lf 136347495383051) (lf 909815090625691680) (lf 9731940489)) (node (lf 12148170915) (lf 128657894113386) (lf 12148170915) (lf 12148170915)) (node (lf 1126020317460381850) (lf 9150611998930776129622) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3326235) (lf 7674512142180183867400) (lf 3326235) (lf 3326235))) (node (node (lf 10330573011789929414664) (lf 136354475212811) (lf 972881984928546864) (lf 10330573011789929414664)) (node (lf 1597507) (lf 9150611975841031946284) (lf 1597507) (lf 1597507)) (node (lf 131407143526567) (lf 1103463281693196296) (lf 131407143526567) (lf 131407143526567)) (node (lf 3244369) (lf 7674728314962298044424) (lf 3244369) (lf 3244369))) (node (node (lf 29140078338083) (lf 963869282075574296) (lf 29140078338083) (lf 29140078338083)) (node (lf 1486230763019452426) (lf 8855491096656953032756) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 1974385) (lf 134700241305622) (lf 1974385) (lf 1974385)) (node (lf 136348502523915) (lf 7453160227091591118868) (lf 136348502523915) (lf 136348502523915))))) (node (node (node (node (lf 1204357) (lf 15033491480) (lf 747678906701889556) (lf 1204357)) (node (lf 15369281669) (lf 963875879145439256) (lf 15369281669) (lf 15369281669)) (node (lf 1695823) (lf 1117002666804314170) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 134702926397472) (lf 679987) (lf 679987))) (node (node (lf 9887652990688889487364) (lf 1116987274916986924) (lf 882787995034877974) (lf 9887652990688889487364)) (node (lf 7449485359) (lf 1053941279321047092) (lf 7449485359) (lf 7449485359)) (node (lf 65427317907527) (lf 9150639008433912496192) (lf 65427317907527) (lf 65427317907527)) (node (lf 3219847) (lf 138003206357080) (lf 3219847) (lf 3219847))) (node (node (lf 12013707411) (lf 963880277192015879) (lf 936838887815823396) (lf 12013707411)) (node (lf 1396180759026647062) (lf 1008905284120641580) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 141302345490593) (lf 1053968771272491110) (lf 141302345490593) (lf 141302345490593)) (node (lf 3375405) (lf 6051252706886319079432) (lf 3375405) (lf 3375405))) (node (node (lf 720662262378037388) (lf 1117019160485757030) (lf 999910180702109770) (lf 720662262378037388)) (node (lf 1026930679425286276) (lf 981890283963154484) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1621361843396968520) (lf 1103500665089097736) (lf 1621361843396968520) (lf 1621361843396968520)) (node (lf 3391845) (lf 855765302456254476) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1409359877) (lf 94568470110252) (lf 882786895523250196) (lf 1409359877)) (node (lf 1368201) (lf 1117002666804314136) (lf 1368201) (lf 1368201)) (node (lf 16040845519) (lf 1053967664244621370) (lf 16040845519) (lf 16040845519)) (node (lf 1728691) (lf 134701180829732) (lf 1728691) (lf 1728691))) (node (node (lf 253969) (lf 1035926877187244043) (lf 7453232287984164061210) (lf 253969)) (node (lf 62126769446959) (lf 1035933477881299008) (lf 62126769446959) (lf 62126769446959)) (node (lf 1108007568621101206) (lf 1053965471529648200) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3293449) (lf 1130534361910591562) (lf 3293449) (lf 3293449))) (node (node (lf 99516339626131) (lf 1026938369496236043) (lf 1071961176059789350) (lf 99516339626131)) (node (lf 12685058205) (lf 9150449846254446313516) (lf 12685058205) (lf 12685058205)) (node (lf 7181459523) (lf 1117019166458445926) (lf 7181459523) (lf 7181459523)) (node (lf 3522869) (lf 7969732104954111623176) (lf 3522869) (lf 3522869))) (node (node (lf 1297071879269629968) (lf 136348502573176) (lf 1071971067906097222) (lf 1297071879269629968)) (node (lf 48933166964805) (lf 981902378591240244) (lf 48933166964805) (lf 48933166964805)) (node (lf 1126030764498763946) (lf 138001461116940) (lf 1126030764498763946) (lf 1126030764498763946)) (node (lf 3342703) (lf 7453205258689818394636) (lf 3342703) (lf 3342703)))) (node (node (node (lf 11074183301) (lf 15033663623) (lf 7674566193072293806102) (lf 11074183301)) (node (lf 129204361715875) (lf 126458870415384) (lf 129204361715875) (lf 129204361715875)) (node (lf 15101206673) (lf 1008916280579260480) (lf 15101206673) (lf 15101206673)) (node (lf 16712130791) (lf 1103500667102363686) (lf 16712130791) (lf 16712130791))) (node (node (lf 927837190414745734) (lf 15033491514) (lf 855777398426517536) (lf 927837190414745734)) (node (lf 106114751766673) (lf 1035945572509204566) (lf 106114751766673) (lf 106114751766673)) (node (lf 1117015867454570696) (lf 9150666034429723279432) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3227927) (lf 7674476113383164837896) (lf 3227927) (lf 3227927))) (node (node (lf 14362534022) (lf 125359358771207) (lf 1071961176328224810) (lf 14362534022)) (node (lf 17248559295) (lf 1053962171115716652) (lf 17248559295) (lf 17248559295)) (node (lf 134155788370116) (lf 1080989263351119972) (lf 134155788370116) (lf 134155788370116)) (node (lf 3195205) (lf 792708305905909768) (lf 3195205) (lf 3195205))) (node (node (lf 6644097059) (lf 864785690750451736) (lf 6644097059) (lf 6644097059)) (node (lf 5973286921) (lf 1080987067951743028) (lf 5973286921) (lf 5973286921)) (node (lf 132507192090855) (lf 1103500665894404116) (lf 132507192090855) (lf 132507192090855)) (node (lf 3219847) (lf 909804095509413900) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9740205138888510980100) (lf 136349911965816) (lf 8191102048734865047574) (lf 9740205138888510980100)) (node (lf 103915728511147) (lf 131949851967512) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698569875) (lf 119859653361728) (lf 14698569875) (lf 14698569875)) (node (lf 2007229) (lf 134701986136112) (lf 2007229) (lf 2007229))) (node (node (lf 10805715081) (lf 963875882433953856) (lf 7969903254934091546656) (lf 10805715081)) (node (lf 169328347856932) (lf 1035953269090599012) (lf 169328347856932) (lf 169328347856932)) (node (lf 69825364418591) (lf 1035945570495938646) (lf 69825364418591) (lf 69825364418591)) (node (lf 3277089) (lf 5903633718300100444168) (lf 3277089) (lf 3277089))) (node (node (lf 1270031589404983306) (lf 1035953265466703883) (lf 972874282441424944) (lf 1270031589404983306)) (node (lf 5570650179) (lf 1035922480751755308) (lf 5570650179) (lf 5570650179)) (node (lf 130857387704486) (lf 1130491476527284232) (lf 130857387704486) (lf 130857387704486)) (node (lf 3391829) (lf 936823494653034504) (lf 3391829) (lf 3391829))) (node (node (lf 55528894275589) (lf 1053941275965161496) (lf 55528894275589) (lf 55528894275589)) (node (lf 15772278987) (lf 1080962875072053300) (lf 15772278987) (lf 15772278987)) (node (lf 7583965233) (lf 1130517865746268182) (lf 7583965233) (lf 7583965233)) (node (lf 10470121496) (lf 8781325800401094754324) (lf 10470121496) (lf 10470121496)))))) (node (node (node (node (node (lf 155653) (lf 98965106622488) (lf 6493974571253223391252) (lf 155653)) (node (lf 88255274414894044026257412) (lf 109955995090968) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 129207314768067) (lf 1026926274868150330) (lf 129207314768067) (lf 129207314768067)) (node (lf 141303419117745) (lf 1130496975293464602) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 900799099506311300) (lf 864785695783780396) (lf 855780696290361366) (lf 900799099506311300)) (node (lf 97318390243469) (lf 123156846313516) (lf 97318390243469) (lf 97318390243469)) (node (lf 729157) (lf 1117015865776078912) (lf 729157) (lf 729157)) (node (lf 210015244632158) (lf 1130517867491098672) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 14027202705) (lf 1035933476472012864) (lf 747687702794911780) (lf 14027202705)) (node (lf 12148170917) (lf 1117019161895043174) (lf 12148170917) (lf 12148170917)) (node (lf 123710025162959) (lf 1080981566769725526) (lf 123710025162959) (lf 123710025162959)) (node (lf 3162407) (lf 855766401699463176) (lf 3162407) (lf 3162407))) (node (node (lf 119857170497674) (lf 1117018060974129252) (lf 107764890779716) (lf 119857170497674)) (node (lf 1017928978064244931) (lf 1116987274044571692) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 8121016421) (lf 1130500272620437512) (lf 8121016421) (lf 8121016421)) (node (lf 3408215) (lf 7969930263337716285448) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1335431) (lf 128651921014808) (lf 7453250299084138692628) (lf 1335431)) (node (lf 6912532515) (lf 1053947873035026456) (lf 6912532515) (lf 6912532515)) (node (lf 5302214727) (lf 126458467762234) (lf 5302214727) (lf 5302214727)) (node (lf 2007251) (lf 1103496268653133856) (lf 2007251) (lf 2007251))) (node (node (lf 9731940485) (lf 900818890580885556) (lf 936831191234428950) (lf 9731940485)) (node (lf 11879702695) (lf 109961632350266) (lf 11879702695) (lf 11879702695)) (node (lf 103367511432038389123694614) (lf 8412679177889687191624) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3293443) (lf 1103492972534120516) (lf 3293443) (lf 3293443))) (node (node (lf 12013756563) (lf 123158725189704) (lf 8781559996377811468324) (lf 12013756563)) (node (lf 2040001) (lf 9150395803058917769260) (lf 2040001) (lf 2040001)) (node (lf 1153045214564909264) (lf 1117021365079048298) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3178801) (lf 7231844327605877866504) (lf 3178801) (lf 3178801))) (node (node (lf 2214846491) (lf 126453166358630) (lf 1071975471321563224) (lf 2214846491)) (node (lf 47834057990211) (lf 8855301945472603127860) (lf 47834057990211) (lf 47834057990211)) (node (lf 61030076604459) (lf 1130534357481406472) (lf 61030076604459) (lf 61030076604459)) (node (lf 3309929) (lf 7969660049559096819724) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4630618117) (lf 10470121530) (lf 7674755343157132083220) (lf 4630618117)) (node (lf 96768164659336) (lf 1053959967663112216) (lf 96768164659336) (lf 96768164659336)) (node (lf 12396716465226540187664) (lf 1080990361923141690) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2023543) (lf 1103512761596231716) (lf 2023543) (lf 2023543))) (node (node (lf 647215) (lf 1080962875676033076) (lf 936853186433122330) (lf 647215)) (node (lf 11216124835161333678096) (lf 963880281889751112) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5973401625) (lf 8634103157169387765832) (lf 5973401625) (lf 5973401625)) (node (lf 3293453) (lf 1103512765085892696) (lf 3293453) (lf 3293453))) (node (node (lf 98966046916740) (lf 1080981567373705302) (lf 999890383050162214) (lf 98966046916740)) (node (lf 12886466734) (lf 8633977040986658373676) (lf 12886466734) (lf 12886466734)) (node (lf 15772475619) (lf 1117024664016584816) (lf 15772475619) (lf 15772475619)) (node (lf 3359035) (lf 7453232278088559411208) (lf 3359035) (lf 3359035))) (node (node (lf 123708011454609) (lf 109961632350232) (lf 8781623070961850581072) (lf 123708011454609)) (node (lf 44535120453641) (lf 963869284760207412) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129856929895) (lf 1103464382010146836) (lf 62129856929895) (lf 62129856929895)) (node (lf 3424627) (lf 747674508655378444) (lf 3424627) (lf 3424627)))) (node (node (node (lf 73735) (lf 126454307283046) (lf 6272631657866327261206) (lf 73735)) (node (lf 1053937981793255562) (lf 1053967664244621336) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 132506252353681) (lf 981902379396546624) (lf 132506252353681) (lf 132506252353681)) (node (lf 206716307161176) (lf 138001461362730) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5435957261) (lf 126450682773515) (lf 909831589071503392) (lf 5435957261)) (node (lf 132504104607889) (lf 126458468204646) (lf 132504104607889) (lf 132504104607889)) (node (lf 136354476007624) (lf 1080983771698561110) (lf 136354476007624) (lf 136354476007624)) (node (lf 3424537) (lf 6124985639985762959368) (lf 3424537) (lf 3424537))) (node (node (lf 48930482233367) (lf 126458870718566) (lf 1071950177185087530) (lf 48930482233367)) (node (lf 12953559201) (lf 1053965469650599980) (lf 12953559201) (lf 12953559201)) (node (lf 7449927779) (lf 9150666050922397696102) (lf 7449927779) (lf 7449927779)) (node (lf 3293511) (lf 104462732017672) (lf 3293511) (lf 3293511))) (node (node (lf 11476983971) (lf 1026915279751708696) (lf 11476983971) (lf 11476983971)) (node (lf 118761216090308) (lf 8855464075059188760628) (lf 118761216090308) (lf 118761216090308)) (node (lf 131407411994831) (lf 1103473178237517846) (lf 131407411994831) (lf 131407411994831)) (node (lf 3441023) (lf 5903633724897170210836) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 286731) (lf 105557411430411) (lf 7674566191972782178324) (lf 286731)) (node (lf 15369281699) (lf 125351036928024) (lf 15369281699) (lf 15369281699)) (node (lf 13624713357) (lf 1116998268757737530) (lf 13624713357) (lf 13624713357)) (node (lf 1153054011731607728) (lf 137999044624410) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 352267) (lf 1026915279751708683) (lf 882809990636142614) (lf 352267)) (node (lf 792728653582860428) (lf 864790094971142196) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1531272257321074708) (lf 8855464081656258527296) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 17248952545) (lf 1103512762401538096) (lf 17248952545) (lf 17248952545))) (node (node (lf 1812111379) (lf 1080969472745799744) (lf 855780697229885476) (lf 1812111379)) (node (lf 12148056213) (lf 1117024659453182064) (lf 12148056213) (lf 12148056213)) (node (lf 123160269340878) (lf 128657894621290) (lf 123160269340878) (lf 123160269340878)) (node (lf 3309863) (lf 7674521149379438624776) (lf 3309863) (lf 3309863))) (node (node (lf 86322065875085) (lf 125352782102539) (lf 1071964476205285444) (lf 86322065875085)) (node (lf 13490495683) (lf 1026919677798334516) (lf 13490495683) (lf 13490495683)) (node (lf 8121016393) (lf 1130511267736879112) (lf 8121016393) (lf 8121016393)) (node (lf 3162463) (lf 5534689831825006821388) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1597579) (lf 131948911722507) (lf 882809990501924884) (lf 1597579)) (node (lf 15503581351) (lf 963880277192015896) (lf 15503581351) (lf 15503581351)) (node (lf 7449731143) (lf 125359358771258) (lf 7449731143) (lf 7449731143)) (node (lf 2023635) (lf 1103473179177041956) (lf 2023635) (lf 2023635))) (node (node (lf 95118293049477) (lf 963869282075574283) (lf 7674755344256643710998) (lf 95118293049477)) (node (lf 12819226795) (lf 126454307012666) (lf 12819226795) (lf 12819226795)) (node (lf 122610110881943) (lf 9150548940839411433544) (lf 122610110881943) (lf 122610110881943)) (node (lf 3514795) (lf 138002265882694) (lf 3514795) (lf 3514795))) (node (node (lf 29138736029715) (lf 1080973869248479239) (lf 8781415882289246978086) (lf 29138736029715)) (node (lf 172627285393434) (lf 1026915279751823404) (lf 172627285393434) (lf 172627285393434)) (node (lf 1153045214162190496) (lf 1035953273654001764) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3309873) (lf 7969714090555602108424) (lf 3309873) (lf 3309873))) (node (node (lf 6375596059) (lf 1117021359777448042) (lf 999906875724578884) (lf 6375596059)) (node (lf 98530627489893313900199942) (lf 1008916279773954100) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1630363545428901930) (lf 1130493675819008012) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3441003) (lf 6272568601973985820684) (lf 3441003) (lf 3441003)))) (node (node (node (lf 9463472261) (lf 109961632899144) (lf 8781623037976501747732) (lf 9463472261)) (node (lf 58827831877675) (lf 15034171416) (lf 58827831877675) (lf 58827831877675)) (node (lf 15101206735) (lf 1117021358502264890) (lf 15101206735) (lf 15101206735)) (node (lf 991351) (lf 138001461329958) (lf 991351) (lf 991351))) (node (node (lf 1433745) (lf 98964502642699) (lf 6125057710773940551712) (lf 1433745)) (node (lf 132503030849709) (lf 1035937875927810120) (lf 132503030849709) (lf 132503030849709)) (node (lf 5973286937) (lf 8634112164368642523208) (lf 5973286937) (lf 5973286937)) (node (lf 3244303) (lf 5903588682303826657288) (lf 3244303) (lf 3244303))) (node (node (lf 1677910035) (lf 125358956437604) (lf 8781623047872106397734) (lf 1677910035)) (node (lf 21475369008) (lf 981902378054369324) (lf 21475369008) (lf 21475369008)) (node (lf 15772442787) (lf 8855473108646722584676) (lf 15772442787) (lf 15772442787)) (node (lf 3522875) (lf 8781397851398063046664) (lf 3522875) (lf 3522875))) (node (node (lf 1008911880453062800) (lf 125354795368472) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 5436416069) (lf 1053962171652587572) (lf 5436416069) (lf 5436416069)) (node (lf 69826572574767) (lf 1103478675661520916) (lf 69826572574767) (lf 69826572574767)) (node (lf 3375481) (lf 7453250294686092181516) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1122439) (lf 128653330571370) (lf 7674584207470803320854) (lf 1122439)) (node (lf 24741897609229) (lf 1080990361923141656) (lf 24741897609229) (lf 24741897609229)) (node (lf 680003) (lf 8634040102376557953088) (lf 680003) (lf 680003)) (node (lf 1153058410315284696) (lf 1130514568553513002) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 3288604689) (lf 131948912001035) (lf 882793492593016864) (lf 3288604689)) (node (lf 3959857203) (lf 14631010430) (lf 3959857203) (lf 3959857203)) (node (lf 1126021967331868874) (lf 123159664640086) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3195163) (lf 7231790284410349322248) (lf 3195163) (lf 3195163))) (node (node (lf 48929945329673) (lf 131956428824688) (lf 8781559999676346351658) (lf 48929945329673)) (node (lf 17248559265) (lf 8486529189186280128556) (lf 17248559265) (lf 17248559265)) (node (lf 61029808365607) (lf 1117021358905032810) (lf 61029808365607) (lf 61029808365607)) (node (lf 3260747) (lf 999903580008464392) (lf 3260747) (lf 3260747))) (node (node (lf 15235113123) (lf 94566456066072) (lf 15235113123) (lf 15235113123)) (node (lf 972891882211803272) (lf 8855473082258443518004) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1080995317913600174) (lf 134702926315542) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 10470088715) (lf 6493929535256949604372) (lf 10470088715) (lf 10470088715))))) (node (node (node (node (lf 77978150488493595035746308) (lf 109955994812427) (lf 6493992585651732906004) (lf 77978150488493595035746308)) (node (lf 15369347237) (lf 136347495383064) (lf 15369347237) (lf 15369347237)) (node (lf 13960298636) (lf 1026930672914726970) (lf 13960298636) (lf 13960298636)) (node (lf 974899) (lf 1103472079396962336) (lf 974899) (lf 974899))) (node (node (lf 1400971) (lf 1080958476085461003) (lf 972881983183716374) (lf 1400971)) (node (lf 1433647) (lf 123157383184436) (lf 1433647) (lf 1433647)) (node (lf 48934106488855) (lf 9150620994035402981440) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162371) (lf 134703731949642) (lf 3162371) (lf 3162371))) (node (node (lf 5570256915) (lf 1116998270033264704) (lf 1071961175925571620) (lf 5570256915)) (node (lf 170427658059798) (lf 7379508371979579588652) (lf 170427658059798) (lf 170427658059798)) (node (lf 123710025179297) (lf 1080989269525135460) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244331) (lf 855768600722751496) (lf 3244331) (lf 3244331))) (node (node (lf 103914654638229) (lf 1080990363466727526) (lf 130854635290694) (lf 103914654638229)) (node (lf 13490495621) (lf 98964502691892) (lf 13490495621) (lf 13490495621)) (node (lf 8121098313) (lf 1130514566271811592) (lf 8121098313) (lf 8121098313)) (node (lf 3342687) (lf 6124985642184786214924) (lf 3342687) (lf 3342687)))) (node (node (node (lf 7158066364012550996100) (lf 136348770959384) (lf 972881983049498644) (lf 7158066364012550996100)) (node (lf 11208532105) (lf 1035937872303685656) (lf 11208532105) (lf 11208532105)) (node (lf 16040730831) (lf 136354475212858) (lf 16040730831) (lf 16040730831)) (node (lf 2056371) (lf 1130500274499485732) (lf 2056371) (lf 2056371))) (node (node (lf 6346382602072256233604) (lf 1026919677798285323) (lf 7453205266386399789082) (lf 6346382602072256233604)) (node (lf 16040583343) (lf 963875883843240000) (lf 16040583343) (lf 16040583343)) (node (lf 999917878962176150) (lf 1080983770759037000) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3211529) (lf 134706147213382) (lf 3211529) (lf 3211529))) (node (node (lf 3556974613) (lf 109960223506504) (lf 909831589474156582) (lf 3556974613)) (node (lf 12953559213) (lf 8412580083304722071596) (lf 12953559213) (lf 12953559213)) (node (lf 7181492323) (lf 125359358984292) (lf 7181492323) (lf 7181492323)) (node (lf 3424565) (lf 855774098280972296) (lf 3424565) (lf 3424565))) (node (node (lf 35736342700049) (lf 1117024658312331376) (lf 1071967769371164742) (lf 35736342700049)) (node (lf 98531217821735768159698950) (lf 8855337974269622157364) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407411765419) (lf 1103478675124649996) (lf 131407411765419) (lf 131407411765419)) (node (lf 3244399) (lf 7674521151578461880332) (lf 3244399) (lf 3244399)))) (node (node (node (lf 10000375941) (lf 14631010315) (lf 855771900197208086) (lf 10000375941)) (node (lf 96218878664867) (lf 136354072559640) (lf 96218878664867) (lf 96218878664867)) (node (lf 16174948553) (lf 136347898544186) (lf 16174948553) (lf 16174948553)) (node (lf 7986798679) (lf 1103492970520854566) (lf 7986798679) (lf 7986798679))) (node (node (lf 1433735) (lf 117656804573242) (lf 7453232291282698944544) (lf 1433735)) (node (lf 12953460909) (lf 109961632792648) (lf 12953460909) (lf 12953460909)) (node (lf 136904298930391) (lf 8855491107652069310536) (lf 136904298930391) (lf 136904298930391)) (node (lf 3195157) (lf 855760904141242376) (lf 3195157) (lf 3195157))) (node (node (lf 84023517438318590189256710) (lf 128657491320938) (lf 104465013719082) (lf 84023517438318590189256710)) (node (lf 106115691421857) (lf 123159933452332) (lf 106115691421857) (lf 106115691421857)) (node (lf 6778560549) (lf 9150639028225121796196) (lf 6778560549) (lf 6778560549)) (node (lf 3440961) (lf 7453250292487068925960) (lf 3440961) (lf 3440961))) (node (node (lf 2885984291) (lf 136349911810072) (lf 2885984291) (lf 2885984291)) (node (lf 4899512329) (lf 1026943872423198772) (lf 4899512329) (lf 4899512329)) (node (lf 69826438291535) (lf 134700107087892) (lf 69826438291535) (lf 69826438291535)) (node (lf 3506553) (lf 909831587729326092) (lf 3506553) (lf 3506553)))) (node (node (node (lf 40133852274697) (lf 136349911810055) (lf 7453232285785140805654) (lf 40133852274697)) (node (lf 1351104630041640972) (lf 1117021358502264856) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14430134467) (lf 123159933616192) (lf 14430134467) (lf 14430134467)) (node (lf 2056381) (lf 134702926528560) (lf 2056381) (lf 2056381))) (node (node (lf 10805715085) (lf 136348770959418) (lf 936836688792567840) (lf 10805715085)) (node (lf 12148170899) (lf 131956428996720) (lf 12148170899) (lf 12148170899)) (node (lf 9224371956382669815962) (lf 1026938371241181270) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178785) (lf 7969660047360073564168) (lf 3178785) (lf 3178785))) (node (node (lf 10330573015638421454856) (lf 15033491582) (lf 1071961176730878000) (lf 10330573015638421454856)) (node (lf 4765294659) (lf 1026915281496997932) (lf 4765294659) (lf 4765294659)) (node (lf 135805726941351) (lf 1103464381204840456) (lf 135805726941351) (lf 135805726941351)) (node (lf 3293521) (lf 7969876220142187741192) (lf 3293521) (lf 3293521))) (node (node (lf 55528894275619) (lf 123157382332440) (lf 55528894275619) (lf 55528894275619)) (node (lf 12175328513094792527882) (lf 9150639001836842729524) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584211025) (lf 1103492969447112726) (lf 7584211025) (lf 7584211025)) (node (lf 10469179399) (lf 7674521155976508391444) (lf 10469179399) (lf 10469179399))))) (node (node (node (node (lf 1335429) (lf 125351036649479) (lf 7453232284685629177876) (lf 1335429)) (node (lf 125906229502117) (lf 119859652853784) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436465227) (lf 109959619084346) (lf 5436465227) (lf 5436465227)) (node (lf 1666396739890462770) (lf 138001461280800) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1206973497100812292) (lf 94567329153068) (lf 7453367393773962166294) (lf 1206973497100812292)) (node (lf 3154468903) (lf 1080962877085319220) (lf 3154468903) (lf 3154468903)) (node (lf 52232641372183) (lf 9150666030031676768320) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227907) (lf 138003609010270) (lf 3227907) (lf 3227907))) (node (node (lf 14161191059) (lf 963880280480464968) (lf 972867685371658276) (lf 14161191059)) (node (lf 170432221462550) (lf 8412526040109193527340) (lf 170432221462550) (lf 170432221462550)) (node (lf 141302345441489) (lf 1080990369036763238) (lf 141302345441489) (lf 141302345441489)) (node (lf 3391789) (lf 6125039683181291503624) (lf 3391789) (lf 3391789))) (node (node (lf 846764701413228692) (lf 1117019159478976523) (lf 1071967774740168778) (lf 846764701413228692)) (node (lf 56629748359235) (lf 1008911881727377460) (lf 56629748359235) (lf 56629748359235)) (node (lf 1621361844068073544) (lf 1130522262853320712) (lf 1621361844068073544) (lf 1621361844068073544)) (node (lf 3424613) (lf 7231790286609372577804) (lf 3424613) (lf 3424613)))) (node (node (node (lf 2483101701) (lf 98966516588596) (lf 909808493555925012) (lf 2483101701)) (node (lf 1450149) (lf 109959619084312) (lf 1450149) (lf 1450149)) (node (lf 1071978771065200842) (lf 1080989262411497530) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 9224480056518695862450) (lf 1103492970386636836) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 385041) (lf 1035926879670681652) (lf 7453250302382673575962) (lf 385041)) (node (lf 35737416605713) (lf 1053947876390813760) (lf 35737416605713) (lf 35737416605713)) (node (lf 1108007568553951382) (lf 1080987069293920328) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3326217) (lf 1103500669920936016) (lf 3326217) (lf 3326217))) (node (node (lf 99516339626117) (lf 1035945568885194759) (lf 7453367402570055188518) (lf 99516339626117)) (node (lf 12684992669) (lf 864785694911365164) (lf 12684992669) (lf 12684992669)) (node (lf 15504023779) (lf 126458870612070) (lf 15504023779) (lf 15504023779)) (node (lf 3359031) (lf 6272640657369000624136) (lf 3359031) (lf 3359031))) (node (node (lf 10625612834976808763408) (lf 136348771008632) (lf 999917870841004102) (lf 10625612834976808763408)) (node (lf 4899528773) (lf 8412679166894570913844) (lf 4899528773) (lf 4899528773)) (node (lf 1126030764498567338) (lf 134699570216972) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3375473) (lf 855774098549407756) (lf 3375473) (lf 3375473)))) (node (node (node (lf 13221666949) (lf 15033663499) (lf 7969714098252183502870) (lf 13221666949)) (node (lf 783720904639398026) (lf 131956428636184) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16174948497) (lf 8486403099391829803072) (lf 16174948497) (lf 16174948497)) (node (lf 16712130775) (lf 1103512761730449446) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187857) (lf 15032860683) (lf 7453250305681208459296) (lf 1187857)) (node (lf 132504104607917) (lf 1117010365802020950) (lf 132504104607917) (lf 132504104607917)) (node (lf 123159866687688) (lf 1080973870188331080) (lf 123159866687688) (lf 123159866687688)) (node (lf 3277079) (lf 7969624018563054534664) (lf 3277079) (lf 3277079))) (node (node (lf 18143619768341) (lf 125359359058020) (lf 7453367404769078444074) (lf 18143619768341)) (node (lf 106115691323553) (lf 1117012565899018284) (lf 106115691323553) (lf 106115691323553)) (node (lf 134155788370084) (lf 1117018060370149476) (lf 134155788370084) (lf 134155788370084)) (node (lf 3162439) (lf 7453277314084833198088) (lf 3162439) (lf 3162439))) (node (node (lf 11208532131) (lf 900814488306286616) (lf 11208532131) (lf 11208532131)) (node (lf 119311039013061) (lf 1117015864970772532) (lf 119311039013061) (lf 119311039013061)) (node (lf 132507192090831) (lf 1103512760522489876) (lf 132507192090831) (lf 132507192090831)) (node (lf 3416479) (lf 936825693676290060) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9740205143286557491204) (lf 10470014987) (lf 6494019608349008805910) (lf 9740205143286557491204)) (node (lf 97318390292621) (lf 136347898544152) (lf 97318390292621) (lf 97318390292621)) (node (lf 981902380672499858) (lf 1026943873228505152) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 140754267570364) (lf 138000521019440) (lf 140754267570364) (lf 140754267570364))) (node (node (lf 11879456905) (lf 963875882702389312) (lf 8191264183819008819232) (lf 11879456905)) (node (lf 169328347856916) (lf 1080989265364385892) (lf 169328347856916) (lf 169328347856916)) (node (lf 1576312102153994270) (lf 8855491115348650704982) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3178789) (lf 6051207670890045292552) (lf 3178789) (lf 3178789))) (node (node (lf 120407060603027) (lf 1080989262411497479) (lf 7674755358550294872112) (lf 120407060603027)) (node (lf 13624713411) (lf 8855491092258906521644) (lf 13624713411) (lf 13624713411)) (node (lf 135255434215590) (lf 1103472077786349576) (lf 135255434215590) (lf 135255434215590)) (node (lf 3473749) (lf 972852292208869384) (lf 3473749) (lf 3473749))) (node (node (lf 10773132750418740527108) (lf 1080962874132037656) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14698504387) (lf 1116991672091082804) (lf 14698504387) (lf 14698504387)) (node (lf 1657386792661942320) (lf 1103500666028621846) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 94560952975367) (lf 7453178241490100633620) (lf 94560952975367) (lf 94560952975367)))))) (node (node (node (node (node (lf 286725) (lf 9060171800) (lf 855771900062990356) (lf 286725)) (node (lf 10773348927599370608644) (lf 117653516009496) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 8634058124478159274122) (lf 1035933474257109050) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140753663541456) (lf 1103478676064174106) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 1138699) (lf 900814488306286603) (lf 7453277321781414592534) (lf 1138699)) (node (lf 103915728511117) (lf 1035922482765021228) (lf 103915728511117) (lf 103915728511117)) (node (lf 729109) (lf 123158188245056) (lf 729109) (lf 729109)) (node (lf 17249018097) (lf 1103500667773452336) (lf 17249018097) (lf 17249018097))) (node (node (lf 7674638256168252833928) (lf 1035933476740448320) (lf 7453232293481722200100) (lf 7674638256168252833928)) (node (lf 12148170901) (lf 126454307209318) (lf 12148170901) (lf 12148170901)) (node (lf 122610245099727) (lf 1117010363788755030) (lf 122610245099727) (lf 122610245099727)) (node (lf 3211559) (lf 7231799291609604079624) (lf 3211559) (lf 3211559))) (node (node (lf 88521223397525) (lf 1117018059967332363) (lf 909834889619652676) (lf 88521223397525)) (node (lf 1613893) (lf 864790088797077556) (lf 1613893) (lf 1613893)) (node (lf 6913040457) (lf 134702926200840) (lf 6913040457) (lf 6913040457)) (node (lf 3424599) (lf 8191291192222633558024) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597575) (lf 128652189450264) (lf 7969759133148945661972) (lf 1597575)) (node (lf 6912598055) (lf 1080969471201902616) (lf 6912598055) (lf 6912598055)) (node (lf 6375989323) (lf 128657491050554) (lf 6375989323) (lf 6375989323)) (node (lf 2007219) (lf 1130517866417356832) (lf 2007219) (lf 2007219))) (node (node (lf 95118293082253) (lf 900818886352863243) (lf 972859988790263830) (lf 95118293082253)) (node (lf 12819243183) (lf 14631010362) (lf 12819243183) (lf 12819243183)) (node (lf 122610110882003) (lf 8486466154184659615816) (lf 122610110882003) (lf 122610110882003)) (node (lf 3318163) (lf 1103496271069052996) (lf 3318163) (lf 3318163))) (node (node (lf 14161240211) (lf 1035937874518523976) (lf 855777398829170726) (lf 14161240211)) (node (lf 16644571316) (lf 810742499382820908) (lf 16644571316) (lf 16644571316)) (node (lf 1013431976446263456) (lf 1117024663613931632) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3211569) (lf 720650711867850760) (lf 3211569) (lf 3211569))) (node (node (lf 2214846487) (lf 1080992560946429963) (lf 1071978769856446558) (lf 2214846487)) (node (lf 56630151012419) (lf 864790092957876276) (lf 56630151012419) (lf 56630151012419)) (node (lf 58830516477995) (lf 1103463281961631756) (lf 58830516477995) (lf 58830516477995)) (node (lf 3342697) (lf 8191020978444014092300) (lf 3342697) (lf 3342697)))) (node (node (node (lf 2483200005) (lf 105563586355264) (lf 7969903248337021779988) (lf 2483200005)) (node (lf 1400875) (lf 1080981565829988376) (lf 1400875) (lf 1400875)) (node (lf 12396716465226540187664) (lf 1117019159478976570) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8523817079) (lf 1130534359360454692) (lf 8523817079) (lf 8523817079))) (node (node (lf 81605370723245044590002182) (lf 1080962874132037643) (lf 7453367395972985421850) (lf 81605370723245044590002182)) (node (lf 11216124835161333661712) (lf 119860190478408) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 48934106505241) (lf 8855464086054305038408) (lf 48934106505241) (lf 48934106505241)) (node (lf 3326221) (lf 5460866824533992112136) (lf 3326221) (lf 3326221))) (node (node (lf 810733704834072708) (lf 1117010364392734806) (lf 7674755353052736733222) (lf 810733704834072708)) (node (lf 12886466734) (lf 8855337969871575646252) (lf 12886466734) (lf 12886466734)) (node (lf 15504007363) (lf 131956428750960) (lf 15504007363) (lf 15504007363)) (node (lf 3391803) (lf 7674593206973476683784) (lf 3391803) (lf 3391803))) (node (node (lf 105563922071696) (lf 117658213859352) (lf 105563922071696) (lf 105563922071696)) (node (lf 5973286983) (lf 123159933517876) (lf 5973286983) (lf 5973286983)) (node (lf 69826572574827) (lf 1103469879568367636) (lf 69826572574827) (lf 69826572574827)) (node (lf 3473779) (lf 7453232280287582666764) (lf 3473779) (lf 3473779)))) (node (node (node (lf 188423) (lf 126454307012619) (lf 6493992586751244533782) (lf 188423)) (node (lf 1417261) (lf 1080989262411497496) (lf 1417261) (lf 1417261)) (node (lf 8855446076609906933904) (lf 1008923977160769600) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 17249018103) (lf 1103489672254357546) (lf 17249018103) (lf 17249018103))) (node (node (lf 2214731785) (lf 128649974464519) (lf 936853186835775520) (lf 2214731785)) (node (lf 8855301943827497320592) (lf 128657491460202) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122610245066955) (lf 119861129756758) (lf 122610245066955) (lf 122610245066955)) (node (lf 3490073) (lf 6272559592575707807752) (lf 3490073) (lf 3490073))) (node (node (lf 48929945346057) (lf 128657893941354) (lf 7674755355251759988778) (lf 48929945346057)) (node (lf 106115557105825) (lf 1080987067414872108) (lf 106115557105825) (lf 106115557105825)) (node (lf 7449927751) (lf 1080990362862747750) (lf 7449927751) (lf 7449927751)) (node (lf 3342663) (lf 909831587460890632) (lf 3342663) (lf 3342663))) (node (node (lf 12013854883) (lf 1035922479140667416) (lf 12013854883) (lf 12013854883)) (node (lf 114362699776136) (lf 9150611980239078457396) (lf 114362699776136) (lf 114362699776136)) (node (lf 131407411994799) (lf 1130494776001740822) (lf 131407411994799) (lf 131407411994799)) (node (lf 3473791) (lf 6051207677487115059220) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 548875) (lf 105562444922904) (lf 7969714097152671875092) (lf 548875)) (node (lf 125905692565667) (lf 126450682773528) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027366541) (lf 105561572507706) (lf 14027366541) (lf 14027366541)) (node (lf 140753663295664) (lf 1130514567479771162) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 614411) (lf 1035922479140667399) (lf 104463671541782) (lf 614411)) (node (lf 846773498580123788) (lf 900818891990171700) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1761367) (lf 9150611986836148224064) (lf 1761367) (lf 1761367)) (node (lf 17248952513) (lf 1130534360165761072) (lf 17248952513) (lf 17248952513))) (node (node (lf 5570207763) (lf 1080969473014235200) (lf 7453277329477995986980) (lf 5570207763)) (node (lf 9002857884217955877012) (lf 131951865348208) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610177982670) (lf 131956429504624) (lf 122610177982670) (lf 122610177982670)) (node (lf 3326247) (lf 7969669054559328321544) (lf 3326247) (lf 3326247))) (node (node (lf 103914386186389) (lf 1053968763756265483) (lf 111063425695814) (lf 103914386186389)) (node (lf 125907571876035) (lf 1035926877187293236) (lf 125907571876035) (lf 125907571876035)) (node (lf 8121098341) (lf 134699301781512) (lf 8121098341) (lf 8121098341)) (node (lf 3211615) (lf 5682263784414951669772) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1335443) (lf 136347495104519) (lf 104463537324052) (lf 1335443)) (node (lf 1035923583015338118) (lf 119860189790232) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449862223) (lf 126458870415418) (lf 7449862223) (lf 7449862223)) (node (lf 2023603) (lf 1103475378200330276) (lf 2023603) (lf 2023603))) (node (node (lf 10537246853) (lf 119858847449099) (lf 7969903249436533407766) (lf 10537246853)) (node (lf 16040452267) (lf 131951865233466) (lf 16040452267) (lf 16040452267)) (node (lf 122609976631447) (lf 963880279876485192) (lf 122609976631447) (lf 122609976631447)) (node (lf 3547567) (lf 134704133701702) (lf 3547567) (lf 3547567))) (node (node (lf 1677893651) (lf 1080973870792310856) (lf 855780697364103206) (lf 1677893651)) (node (lf 172627285327898) (lf 1053936877918699564) (lf 172627285327898) (lf 172627285327898)) (node (lf 1859683) (lf 1053967672163516516) (lf 1859683) (lf 1859683)) (node (lf 3326257) (lf 8191075019440519381000) (lf 3326257) (lf 3326257))) (node (node (lf 6375596055) (lf 128652189614186) (lf 8191291225207982391364) (lf 6375596055)) (node (lf 98531217785703672605851654) (lf 8412616116499787612212) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1630361895557480490) (lf 1103473177566429196) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3457387) (lf 6493929530858903093260) (lf 3457387) (lf 3457387)))) (node (node (node (lf 10000343173) (lf 117658214260822) (lf 7453178242589612261398) (lf 10000343173)) (node (lf 58827831894059) (lf 125358956118040) (lf 58827831894059) (lf 58827831894059)) (node (lf 16174948559) (lf 128651317035066) (lf 16174948559) (lf 16174948559)) (node (lf 8523800679) (lf 1103489671985922086) (lf 8523800679) (lf 8523800679))) (node (node (lf 1695889) (lf 105557411708939) (lf 855774099891585056) (lf 1695889)) (node (lf 12953460911) (lf 1053952274437324872) (lf 12953460911) (lf 12953460911)) (node (lf 8120901657) (lf 8855473093253559795784) (lf 8120901657) (lf 8120901657)) (node (lf 3260687) (lf 6051162634893771505672) (lf 3260687) (lf 3260687))) (node (node (lf 2080579607) (lf 126458468032614) (lf 8781650069469870669862) (lf 2080579607)) (node (lf 21475368992) (lf 8855401020266358947884) (lf 21475368992) (lf 21475368992)) (node (lf 8634112179769926238370) (lf 9150621013826612281444) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3350935) (lf 6494019600652427411464) (lf 3350935) (lf 3350935))) (node (node (lf 123158188531856) (lf 126454307012632) (lf 123158188531856) (lf 123158188531856)) (node (lf 44535120437257) (lf 1080983769416859700) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438324327) (lf 134702926299156) (lf 69826438324327) (lf 69826438324327)) (node (lf 3408249) (lf 855780695619272716) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1237127) (lf 131951865233415) (lf 7969732112650693017622) (lf 1237127)) (node (lf 26941055082509) (lf 1117019159478976536) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839151171) (lf 8855401031261475225664) (lf 5839151171) (lf 5839151171)) (node (lf 2056427) (lf 1103500667370799146) (lf 2056427) (lf 2056427))) (node (node (lf 5436088337) (lf 131950724382778) (lf 7674728328156437577760) (lf 5436088337)) (node (lf 483379) (lf 125359359230052) (lf 483379) (lf 483379)) (node (lf 1126021967331868826) (lf 8486529212276024311894) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3244315) (lf 666607516339306504) (lf 3244315) (lf 3244315))) (node (node (lf 48930482233353) (lf 136354475212807) (lf 104465416372272) (lf 48930482233353)) (node (lf 141300197630113) (lf 8634103141776224976940) (lf 141300197630113) (lf 141300197630113)) (node (lf 56631493189671) (lf 1117024657439916144) (lf 56631493189671) (lf 56631493189671)) (node (lf 3342667) (lf 1071961174046523400) (lf 3342667) (lf 3342667))) (node (node (lf 8338730055520019054755) (lf 864790088797028376) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 9150620987438333214772) (lf 1663051) (lf 1663051)) (node (lf 1080995317645164718) (lf 138001461198870) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 94567060045835) (lf 855766402504769556) (lf 94567060045835) (lf 94567060045835))))) (node (node (node (node (lf 1106053) (lf 117656804573208) (lf 855774099086278676) (lf 1106053)) (node (lf 12148056197) (lf 8456192024) (lf 12148056197) (lf 12148056197)) (node (lf 13557596300) (lf 1035937872303685690) (lf 13557596300) (lf 13557596300)) (node (lf 811091) (lf 1103478676466827296) (lf 811091) (lf 811091))) (node (node (lf 1663115) (lf 1080958477897957420) (lf 999903580947988502) (lf 1663115)) (node (lf 3288719403) (lf 1026919681556774964) (lf 3288719403) (lf 3288719403)) (node (lf 52232641470535) (lf 1035933475868033088) (lf 52232641470535) (lf 52232641470535)) (node (lf 3187075) (lf 138002266832970) (lf 3187075) (lf 3187075))) (node (node (lf 10134659219) (lf 105562176995392) (lf 7453367401470543560740) (lf 10134659219)) (node (lf 170432221560870) (lf 7896017206044386557996) (lf 170432221560870) (lf 170432221560870)) (node (lf 141302345490641) (lf 1117018066544164964) (lf 141302345490641) (lf 141302345490641)) (node (lf 3260715) (lf 693629114103578632) (lf 3260715) (lf 3260715))) (node (node (lf 103914654638221) (lf 1080990361923141643) (lf 936859785918808138) (lf 103914654638221)) (node (lf 125907571875973) (lf 7379562419573154644020) (lf 125907571875973) (lf 125907571875973)) (node (lf 1621361844068073572) (lf 1103496267042521096) (lf 1621361844068073572) (lf 1621361844068073572)) (node (lf 3514795) (lf 6272559594774731063308) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1089541) (lf 9060728856) (lf 999903580813770772) (lf 1089541)) (node (lf 1450151) (lf 1053952271081603096) (lf 1450151) (lf 1450151)) (node (lf 14966972619) (lf 15033417786) (lf 14966972619) (lf 14966972619)) (node (lf 1859795) (lf 138001461313572) (lf 1859795) (lf 1859795))) (node (node (lf 139275) (lf 1026919680415924276) (lf 7453223280784909303834) (lf 139275)) (node (lf 1450033) (lf 119859653607488) (lf 1450033) (lf 1450033)) (node (lf 9076798002144061571222) (lf 1117012567778066504) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3227913) (lf 138004682096710) (lf 3227913) (lf 3227913))) (node (node (lf 3556941829) (lf 119861129830486) (lf 936853187238428710) (lf 3556941829)) (node (lf 12953559197) (lf 8633941012189639344172) (lf 12953559197) (lf 12953559197)) (node (lf 6913024067) (lf 1053968771675144294) (lf 6913024067) (lf 6913024067)) (node (lf 3473717) (lf 738665110377365512) (lf 3473717) (lf 3473717))) (node (node (lf 10625612834976808763408) (lf 131950456062064) (lf 972891874627551302) (lf 10625612834976808763408)) (node (lf 1646665) (lf 9150485879449511854132) (lf 1646665) (lf 1646665)) (node (lf 129207851638955) (lf 1130500272888872972) (lf 129207851638955) (lf 129207851638955)) (node (lf 3285391) (lf 7453178237092054122508) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074117765) (lf 14631010443) (lf 720658408449245206) (lf 11074117765)) (node (lf 129204361732267) (lf 14630764568) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027399313) (lf 7896107289032050409536) (lf 14027399313) (lf 14027399313)) (node (lf 974951) (lf 1130514568285077542) (lf 974951) (lf 974951))) (node (node (lf 1695879) (lf 14630207499) (lf 7674593220167616217120) (lf 1695879)) (node (lf 11879686289) (lf 119861130002518) (lf 11879686289) (lf 11879686289)) (node (lf 136903762043081) (lf 9150639012831959007304) (lf 136903762043081) (lf 136903762043081)) (node (lf 3162391) (lf 630578719320277000) (lf 3162391) (lf 3162391))) (node (node (lf 10134634630) (lf 131956026204272) (lf 909831589742592042) (lf 10134634630)) (node (lf 12953575601) (lf 1026940573351444524) (lf 12953575601) (lf 12953575601)) (node (lf 1603336999258325028) (lf 1053967665586847844) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3522881) (lf 855780695350837256) (lf 3522881) (lf 3522881))) (node (node (lf 2886000675) (lf 10470015000) (lf 2886000675) (lf 2886000675)) (node (lf 5973352521) (lf 1035951071677956148) (lf 5973352521) (lf 5973352521)) (node (lf 69826438291503) (lf 1103496267847827476) (lf 69826438291503) (lf 69826438291503)) (node (lf 3539321) (lf 972881982512627724) (lf 3539321) (lf 3539321)))) (node (node (node (lf 9739988966106397196292) (lf 136349911933048) (lf 7674593214670058078230) (lf 9739988966106397196292)) (node (lf 1351106279510409228) (lf 128651317035032) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14430134419) (lf 1035947773948379200) (lf 14430134419) (lf 14430134419)) (node (lf 2105589) (lf 138001461411888) (lf 2105589) (lf 2105589))) (node (node (lf 11879456909) (lf 8456192011) (lf 972865486348402720) (lf 11879456909)) (node (lf 98968060313746) (lf 136354475507832) (lf 98968060313746) (lf 98968060313746)) (node (lf 1826911) (lf 8855473100950141190230) (lf 1826911) (lf 1826911)) (node (lf 3211553) (lf 8191020976244990836744) (lf 3211553) (lf 3211553))) (node (node (lf 10330573015638421438472) (lf 1035953265466703879) (lf 7453367408067613327408) (lf 10330573015638421438472)) (node (lf 5033730115) (lf 8855473077860397006892) (lf 5033730115) (lf 5033730115)) (node (lf 135255904018658) (lf 1130485978969063432) (lf 135255904018658) (lf 135255904018658)) (node (lf 3342673) (lf 8191237149027105013768) (lf 3342673) (lf 3342673))) (node (node (lf 29140078338053) (lf 1026919677798285336) (lf 29140078338053) (lf 29140078338053)) (node (lf 1486246156383641610) (lf 1053941277307781172) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 7584210993) (lf 1130514567211335702) (lf 7584210993) (lf 7584210993)) (node (lf 10470088728) (lf 7969669061156398088212) (lf 10470088728) (lf 10470088728))))) (node (node (node (node (lf 1597573) (lf 125353386082328) (lf 8191102047635353419796) (lf 1597573)) (node (lf 125906229436549) (lf 123158187737112) (lf 125906229436549) (lf 125906229436549)) (node (lf 5436465223) (lf 123159664312378) (lf 5436465223) (lf 5436465223)) (node (lf 2023669) (lf 1103489671583268896) (lf 2023669) (lf 2023669))) (node (node (lf 9887652990688889487364) (lf 98959939239947) (lf 7674728322658879438870) (lf 9887652990688889487364)) (node (lf 7449468971) (lf 1116991674104348724) (lf 7449468971) (lf 7449468971)) (node (lf 103367511432038939215151174) (lf 1116998269160849472) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3252619) (lf 134706147868782) (lf 3252619) (lf 3252619))) (node (node (lf 10403111059) (lf 963880277192015883) (lf 999889283538534436) (lf 10403111059)) (node (lf 1581237) (lf 8486313016404165951532) (lf 1581237) (lf 1581237)) (node (lf 123709622460577) (lf 1117019166055792742) (lf 123709622460577) (lf 123709622460577)) (node (lf 3440941) (lf 6272613635771236352008) (lf 3440941) (lf 3440941))) (node (node (lf 846764701413228684) (lf 1117019160754192486) (lf 972891881472720976) (lf 846764701413228684)) (node (lf 47834058006599) (lf 8412580087702768582708) (lf 47834058006599) (lf 47834058006599)) (node (lf 1621361844068057160) (lf 1103503963624030216) (lf 1621361844068057160) (lf 1621361844068057160)) (node (lf 3457381) (lf 666609715362562060) (lf 3457381) (lf 3457381)))) (node (node (node (lf 4630585349) (lf 98966515908619) (lf 936830091722801172) (lf 4630585349)) (node (lf 11879620745) (lf 123159664312344) (lf 11879620745) (lf 11879620745)) (node (lf 1712209) (lf 1117018059967332410) (lf 1712209) (lf 1712209)) (node (lf 2040053) (lf 1130514568150859812) (lf 2040053) (lf 2040053))) (node (node (lf 385035) (lf 1053941277911760948) (lf 855780696558796826) (lf 385035)) (node (lf 62126769446957) (lf 1080969474155085888) (lf 62126769446957) (lf 62126769446957)) (node (lf 1777753) (lf 1117015866312949832) (lf 1777753) (lf 1777753)) (node (lf 3178765) (lf 1130525566220091472) (lf 3178765) (lf 3178765))) (node (node (lf 810733704834072708) (lf 1035945571099918422) (lf 909818389160575014) (lf 810733704834072708)) (node (lf 864795044384964764) (lf 7896107278036934131756) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15772459235) (lf 1080992568462671978) (lf 15772459235) (lf 15772459235)) (node (lf 3408183) (lf 855775197792616456) (lf 3408183) (lf 3408183))) (node (node (lf 106113677893777) (lf 94568469331992) (lf 1071975465952673862) (lf 106113677893777)) (node (lf 40136939708425) (lf 8486466143189543338036) (lf 40136939708425) (lf 40136939708425)) (node (lf 1126029114627145898) (lf 1130514566540247052) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 3482023) (lf 7453223273088327909388) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221798021) (lf 15033663627) (lf 8191075027137100775446) (lf 13221798021)) (node (lf 8633859947400709554314) (lf 136354475212824) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 132506252353737) (lf 8855337980866691924032) (lf 132506252353737) (lf 132506252353737)) (node (lf 16577781975) (lf 1130534359494672422) (lf 16577781975) (lf 16577781975))) (node (node (lf 1140957193) (lf 15033524282) (lf 855780696961450016) (lf 1140957193)) (node (lf 12953460881) (lf 117658214187094) (lf 12953460881) (lf 12953460881)) (node (lf 136354476007638) (lf 1117002667207360584) (lf 136354476007638) (lf 136354476007638)) (node (lf 3293463) (lf 5534689829625983565832) (lf 3293463) (lf 3293463))) (node (node (lf 13745439023113) (lf 125359358771211) (lf 909820588183830570) (lf 13745439023113)) (node (lf 141300197744817) (lf 119858311184428) (lf 141300197744817) (lf 141300197744817)) (node (lf 1099004218327990436) (lf 8855491124144743727206) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3211591) (lf 7674638242969750470664) (lf 3211591) (lf 3211591))) (node (node (lf 11476967587) (lf 963864884028997656) (lf 11476967587) (lf 11476967587)) (node (lf 114912455598217) (lf 123157382938676) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507192090799) (lf 1130534358286712852) (lf 132507192090799) (lf 132507192090799)) (node (lf 3359103) (lf 972854491232124940) (lf 3359103) (lf 3359103)))) (node (node (node (lf 9740205143287027277830) (lf 810742494416699403) (lf 855777397755428886) (lf 9740205143287027277830)) (node (lf 103915460059301) (lf 810742501396086828) (lf 103915460059301) (lf 103915460059301)) (node (lf 729171) (lf 1035951072483262528) (lf 729171) (lf 729171)) (node (lf 1720444884563640414) (lf 1103492971191943216) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14026940553) (lf 123158188318784) (lf 8781559994178788212768) (lf 14026940553)) (node (lf 1387137825643986964) (lf 1117018062383415396) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1576329145188204574) (lf 9150639020528540401750) (lf 1576329145188204574) (lf 1576329145188204574)) (node (lf 3195173) (lf 6124994647185017716744) (lf 3195173) (lf 3195173))) (node (node (lf 85772310036618) (lf 1080989263955099748) (lf 8781560002974881234992) (lf 85772310036618)) (node (lf 14161584323) (lf 9150638997438796218412) (lf 14161584323) (lf 14161584323)) (node (lf 135255904018598) (lf 1103473177297993736) (lf 135255904018598) (lf 135255904018598)) (node (lf 3490133) (lf 999873890375745544) (lf 3490133) (lf 3490133))) (node (node (lf 10773348927599370608674) (lf 1116991671687872536) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 15772246211) (lf 900825483422728250) (lf 15772246211) (lf 15772246211)) (node (lf 141303419363537) (lf 1103512760656707606) (lf 141303419363537) (lf 141303419363537)) (node (lf 94567060045848) (lf 6051252713483388846100) (lf 94567060045848) (lf 94567060045848)))))))
set_option maxRecDepth 524288 in
private def p34502 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b43924e539cae15c4756469b8d36493c729526d8fb61b02925d24b0585394e73983a10ace394a927c3a10ad21a6a3ccd1d10f313a3e02b80b49d17023403481d71c1209443838e898fb61c4a742c0691c111aa62e38d208d3739cc31486310b020e8434d86730bee18243544e798122013405a4705950e2a640fc8afa8d5319c468e46a78ece031c35486d28d2f1c1438686970d4e1acc3b28e789d031b34063469f818e1b2436686970d3e1acc3b08e79a4f201ea731c7cb0ec138d638687930ec9386639682c29c13075c114469b9c121a6c6c280e70f6b494c70c469b9ce60e8434d8e8f1c92398c0eb9289054201a433a86730c6218a431082410c1215e471a855d051615a411487090d3e1ed473c8e850bea2ddc2ec824d188939e6337840f081639e474085550b4a352a73ec379093a0ed2704c69b012239cc72483a125163a3c731834901b2382473e926c9c13075c1508069251a4a1c7049289054201a433887090e1a1a7c35386cd0eca031c92781ad1c323a2c8f08e891d094a2e337808b011a38247319245055a49de0178264a4db4a241508069018e1b3434f870906920ab473181d7251939f6048924f24ee37ae6d28e188d370e849448e731c920a84034867124da36dc92c80891cc60d0c945928f018e0d2406880d9249e386434d8deb24ee06bc9318e8b0386142a34dc1d7054201a433892871c1239f40d685711d1608a48f0869b1d09493e0d281a71c12493c6f5528f83ae0a8403486cd0d3e1c24946c56904514a2e1a18db701c20d6470c5289885a39f2943c093249d1a6e04484230e1a1a9c3b287070d361dac74484371d0239f41fac5a506f20fd2744c42300d219c4285850f0a2a123c7448e7d078215c41d94725818e1b2434b87250bee0b0a942c09b05821b04941c7db0e4d4a0604b843101b549fe3e586daa4fb1b6c3e586cc8e5b1a9c396527b8ace176293cc009075d49de70481ab1bd549260488193249149be3ec86d6a4d7019c6ef525180ce00f407381631cbf01dc063872b8e561aca351c7b70de10e8633a866f0d4649bc04883a11c560ac4723828b03ca0992715c3a10d4619d472f92511c560d741458e8f855a0d2272fc6a31cbe3a3c15382d50689397e1d08e5f24de024435182670cea19bc15b828b055a099401792451c26022c935927701da3804715526b855a19bc937809104ca0094935841b01b549de14c8069249a49561a583429ce70ac41a44b5b96b61c126d2c18924c50e8692a8da524de1a8c1408e7306920ac472f81d701aa0a147478297011a0d0c1a583a0a4eb1f64382527386ae0d12938c7db0dd949be351926d054e0d14351835724db19d4337828f05260254156926ca4d71a8c33a866f019203341a282db24d60a3c149926d83be0992935c0ab0d4549a63ec875ca4cf031c37692658fb61b2a1aec2a706ba0d123b6c6f10f6e1db237ac0c70e561bd2931c67124af024c0c046a38d4603541a44e4786ae0d0a700c35906891a8e35183489bbf031c36486970dea06e2351c6a324b239cc046829505620a9c72f8e8f03ae09a4723834306960d6471583a11b4b09046d243a1874205a40b18ddf1c02045c0ab43a181da494403481b70dea1be434b869f0d921c1435b80c7045201fc1d08eb68dbb1b743db870a96b71f643594b298fb61b52351c34306920d2c92c8e730ce22ca43378b5b049e495c1538e8f0d460d6471552598cde025492c51fd812e47f2930c6a70e19497e0e1852aa4bb1f8c3d5c7dd0f55496e38680c70d4e1b42927c671249d49661568260a4af494492ace2b24a70d641a152518ce206940d38e131c02024c927c11f03094936160924b818e1c94395c7d90d911a8e07682c10e561a8c37d81baa493015405a5247819a0d22922c6712487024c0c2524188a6181a3a1c2b506891abe3578742a44b48943a241e783ce07a431e47dfa45a1ac635887dea47f02a420c523d8c8e1a0a910d2210e8948ee17692398cca0bf491bc7cf0e671f7439946ab8fa21aac3aa834c8d631ac43e68664a46b0cec33e52338c7e1a1c33652318c8e1992917c6b10ea148b63298682a4570d3c18c92298ea21cf63f0873c8e6b1cd41a786ab0ea9489e3ef92258fc21cc2911c2eb05f91f160a883188dcf1f1430e46ad8d5a1b9a910c7e10f99487e31f866ca43b070c296521b8d561d0418c47838fc21e0a172c7d30e690b4e17282d301b5486605481c1033d485e0a884a0a42b18c431191d8a4270ab412e52118556097a907c40108211ef63ef87e10f794836329831684ff077c13f825ca417482c7c283c31ef9482e1eb83c71ef5482616192078e0a48163ec8724a4070cd433e520180da03ec04251ff8f6e1b720f1c0d301ae00d20f0c1e103c618f28fec437080d47ee036810307c602128fcc6070c1e0aa48fbc43b01b547d63158637096d47ce07d806d07c202123c6c7d90f1947c628c91ef8866119a8f6c10105cd47ae3ae91e98fb21dc225dc4bb0c5a12d28f3c5230cf9479628b867ca3c71a4433e51e18a3210cc28551df80da03fc1ef8084a3bb0cf433e51db8c6618948ecc3370cf9475e1578260a3ab079412e479b8fba1e6a230c11d024e0672228c45108c2036a8e9c6810f9a47463f087dea39f192c2648664a39b193433251cb85de0caa8e4c1e5055608ba8e3c2bf04e1) (ReplayFast.packedGroup 6 0x22c03286710c6218a4337841f078a4c9495592e30b023a7472683a1035a4c9a1b9c3ad07660dcc1bc93131ca63aea992c3c5083e022c03286710c6218a43378e9d1c9a06b499283a125c61604993c571018e348468d86c925d7171c9755325883e022c21c8e9706f24c8c2b592fca6471d7c990c7db0ed60fca963cdbb258e399298fd2a1074149f6063927d02a94ab615a92aca63b024420a531b818e1b2436687d90f961acc3b0807900120eb298cc6711d32478470e5315878a107c0329315052a0ad41578e651c9a075c98b83ad06e60de49898e96a62f19bc3ae87650fb21e4c3b8870d088e08a42f985630bd14c5620f866f0bda17c42f991eb8ac647aa989c6710cde4c4604b8406a3d70ecc8f58446a61f19cc337843f08463adc986c2b325593aae1e483bf1d554c2e22c860ea61317e422253078ad63822982c2af25a94aae31886290cde0aa495552c785464b1a750c26b013d0e861d08ea0813f00e404f5303a5321c52980c0e9084a1a7a97ec41d00ca0de497e52ff80ca4bf61e283ae9b6f03a406f8db6a5f703a4215856b0d3d4be6337809504ca009433a866f012a098413280db03be03e414952f7812a19bc1578265006619c421c840691d710d431886290cde025447582af25554bc6063803d25e11b4e36980c6a5eb399414f8ea0a5e7031c978c6c90fb21acc03d52ef82be0552976c06502c60552975c7d90ee2111234fc3cb00ca1a7a974c6c9018d4b9e9688e64a5cb492c73282691c6d4b8e75082a11c994b862b88e08a4b7496c11452df8fba1f0c30e52d780ca4b5a96ed2990e514b6e0b180e725b3019403f52d7807a01da96ac5630be14b4e0328e5ea5a30a5c73b52cf80ca00fc1ea8078a59b0f2c1d75265802a031c93286988e331e4c38c52cb855217c2964c11725451d9e3a78766a58f0244337827d04c14b1636580c6a3d3031c22391e90d914b061548606a55f00ec03280e700f24abc09c52bf812a23aa95ecb7d06a14a6e94d81b6a57318c4314857ca5074a643615237854e0d12917c34d17454816151826491d719bc4754ead835e48f41968e8f8fc633a63ee874699231edc38b46c78eee1d3c3634c4b84a2026c621c7190f261b12604c09101ee0a147474b7d8fa21d52475c1e505560992352c7930d491cae063872b00f1224e30185ec8fa31f4c3e846d18da2031a3f4ce0b250e37ba3c4c7890f2e1fa23bdc7dd0ef51c960ae82fc83070bb417e4181830623ac95a92bd250e37bc5be8e1d034e019c73b88930cea19c433781850302008c018811903463024732872518863a84625841b0852101c74b4c4b852e02347564c439bde18a4339866f0c66310c21a843b1d3a14ac74984bd093a33a2621c6730cde036c2f680f90c1d1c9673b8e65052e023407688930ce219bc06c84071d2e1c941598e4d1d16075c2b182510bd21c4c2f992828e4b39dc7328297011a03b475084290e49302605992ba96fb224c9438def00ce39dc338866f030a36940178031023236ec6e8808901c6010404d86c10d7e1f6c3ec86cb0e4e1c445be826501b20a54157840705863a8474b85f908523a6406391e1035e3a725becdbb011239dc732829704a2075c0ea8e4d046638da5b7ce770cea19c4339866f06960dc40c28da5005e04646dd8dd10112038c020809b0d821f6c39382c1052a0a5c1328e64965f1c4490282c0912719d4337809501220a3c44948eb83062cbc47582b705de1d141964b2f8cde18c4310823d0aba2cbc11b8629166e322c16c8c990b0615f46484745869a48bc3a24b2f85aa0c941708b7d16de163c5bf48eb8cde2cbc16c866f189618843188629046e08f42ae8c3b0b0615f46214183a56a060c9608e0b056e1884318866f046e08f42ae8c3b11d6302419282e1189a163c62548eb84ce4aec943834d1bde39947268753053a0c4439992b883074b0495a92bd1cee19bc47586750ce219cc0c18c0906e206040e18c3091cf48dc17d4183857a0ae413392bb250e19bc47488e71bde399495f826904d6393471b8dbb03ae09040c182531b12374438a92b702be1f2c35b8076a5870bb417d52c1a5661d143f0873104ce0bbc95e92b52576399412492b91c9a4afe11982371c6e09a473b52b9a56a099c95d8e65011a4ae4134826d1cee36ec1218d8901ee4a1c6f780930ce219bc0c28da5004600c470e81a724a2106c06d840705523a5c2148ea0a577024c33792baa573024c133866f1c6e0bec120823d1b1239dc95c8dbb04d639940ef8262a57303a495b92871bde060c6e8810b02be49e495792b8a57b4ad470552bb84c600bc92252b9830604e46e84183812619c40c152b7812619c401c803b1b7637440c1c119031a060a95ac349056a0a9c34d52b385de0cb2958c0f524914abe36a87db0d694ab630785eca55715f42f852a9886a036a953c43b0a1539e60798e78a54b046492252a380de055a950c2b506914a7e15b869aa53b0d6407d81c6a52b0bb494a4e318fb21c426d6ce311b5a36ca92cc7cb0e1138fe92c8e3e9c6309bc1358e30a5371be494cc7cb0d6d49e60349278a52f058c0db529585f6489419652938fc21d1292cc26704d24964736529182064a3e28f81cea51b0df420c528b811209bc04f52898e264a0e94182c29b5b09a46d65201809e480293cc03b00ed493e92a82c49d5b)) (q (ReplayFast.packedGroup 6 0x1b343e587091cca1b04367c24125c91b0614c80690cde17cc2f485631c11169e70e81a5011639dc076806905323a7421380c70d9e1edc3c885c30ce619c429586c11846344c27e86510d021f8c3ee87470f86472c2d3832908d618726ddcd5b0b0a359a6dbc5551a99348e0348228984b03c421080c68ed701b43b547b58d9e031a3b5c4d301091d86082872b8866036a360c6710ce619bc2958d0c8d370b3c06d440785a2036a1fac2cd04863622166c407059a1a6c1fa82cc880f391c166c2cd00ca19c4337872b1c1639dc3f48093250e06143da802f0062042408c86c11d2e101c74980d9083610e421884370ed6099497a83a11d3a02340d78c25018d1b0616687e91c1619c40498185023237440af872b0f6a4adc0c0808f0d82393495f8e6525ce16941d086d725a606bc0d38e9d1c3a10ec8f087608daf109474946c1811e0b343f48e0b0ce2024c0c281191ba2057c39587b5256e49e435a87db0d821b5c0d38e1d1b4a02746dd46d78e5639dc16687e91c1619c40498185023237440af87b524f21acc3ec86d70d920a64047810900ca031c0aa841b084e123c2878e9c984b019436486cd0fb21f2c3b886db184a37ec6ec8ebe984b0f1498447b581ce03a46f58db68e570b340c080650ce219bc3da8e0b0fd20e840498185256e00c408c8dd102be3094046829f0b4a3a5c2038e93083610c421b8dc31d323a741e281af0e5530963b582a31cc91ed616686750ce20aa43da8dc31c163a640499263030a008c08c8d23059a1fa470586710126061408c8dd102be4adc032841b087210ec74b8e9d1d260de46124d239a46036a6e1c2cd01ce037c0758e271b8636947084dd9893a4bbc6ec4d2381ee04040d14c25878a127403c83ad112749a435947b5886a224a3b5c2cd0ce219bc7058e65012649dc0c242cd859a039c074876b184a1ed268dc2b51c013096723876b859a03a473b8237184a0b3406f80eb0ed63a646dd83a108163a5c2d28e4d074219c431886290cde160474985711a35309616680e91cee0b3406f92c68ed71dac21a8893059a03a473b476b859a03ac74c43738afa3092166c2cd06e61a6c1fa83739d26348c1b9841b02f219d4338842508563a7474b850b23c2102c204851108a6067c7558ac68d530abc97c4373859a0dcc34d837307eb170c98f43739d2639cc72483731c56022c03286a9059a37bc95f92e7018e1b2c3ed876b0d921f6435f8e9907420fd474b840b1d4236ea739d32b1bdd39261b98e2b01160b346f792bf25ce19bc1598e99086a17c42b1869f1d2537be74983731c56022c0328def25c6031c36687cb0e12392472692e1074139263148def0c62160497183731c561aa404580650ce219bc7268e65074202542b88d1b24b634840e885c704c6099c9254def86e638ac6f78e929c57069498c875c9bdf37bc16692d1011601940638e4d0d9a1f2c3848065260d37be69188eb1cc9348e1b98e988d530b34955869b25424aaa1b9c2cd0ce610fc1b9841b083e4c3c307841f08463adc337841b257217a21b9c2cd0d521a6c1b946a9a5420dce749843f059a19c431886290ce619bc1b9860d1a4639cc71585811bde4c8c72485710d52346a691c43f059a19cc1b9860d1a460f1403286711cee4ab43ae83a10a1e17e46f7848f23d54ab61b992ad257e4bd416693211ced4ab621f82cd0ce60dcc30686310c5216041d08e771bdf17e499143739a4610fc16686730cde4ab4166843f1a461d8433883730eba143c24793148ec319cc337930c86e7348c1e282cd01160194337837325a2031c36486cd0fb21f2c35987611c9a4c9403d807f0ac600242f883ad01aa123c0a8815b1bdd0dce9558373053239321b9cd230116019433780c71cca4bdc15792d506e54aae1668e769a4710fc16686710ce619bc96692bf255639cc3068e77265e1d741d08e65086e17e474b85a51a454cbe16692cd257e4aac7398e7725ea4c861e2808b00ca031c36487d90ee24c241d052ab81b210ec99080d9069210e406c83c5059a022c032866f25564b34995d2bf1cc94bc61bc8b58a59b10fc16686310c5219cc966860d0b020e8499185f925e239da991c6710cde34a469185cf1a394b3606c843b259a4c861a4875ca59b03641a492cca5e303641a452cd81b2034c1e282cd0116019433792cd1cca09940ef8e4d1cee38dc14c92f0a5d7183c2f552cd887203641e282cd0116019433792aba5a2031c36483730fb2158c3b885eb1ca717cc2224b59818e4c84365494f871a0f9a3aec1ad1d390b3611b82cc86e71b343e5876125fa3a5a166ce4706e63a64082875d08360b323aec3731d3204143ae8e9d08660b323aec3731d3204140d6875d059b224c74983a11c9a19c431886290cde15c42c0894f12a6346c6128d2101b6171c1518d1d1cca0b341268b58912719bc15488928ebb0dcc74c8e4d0116019421884351d2e3a4c97183a106f215c406386cd0f961d849664373a656393472986712646143c955848f07423a4c33886310c5219bc1e283730ae216043ae8d2125d6346a991c08b087610dc74983a11d2e15c41bc932325f94cb63af87db0ed54cae20d841f08464aac75b5329812a0a8c06d437380ca0f141b94e539ca63a4a993c10101b53aee0808ebaa64b019406386c90fb21acc03d800724b53aee1b481c69ca7) (q (ReplayFast.packedGroup 6 0x38ae02d81449c4f1ad4936809c9c3b1b0c04e4e118a2a147c8b5842122cd382e6d28e098d660e840bd4dfba3ce119a5b7c05503262dba6f7ce35075d1f860d6926a8d930a5c36447dd81124a123edc06924b51f6604793008fa70a6497d47cb83563ab234bc06b0d2d1f260d392508f8f109c73e47bf821a4aba3ddc1a725d91ee620f92fe813f022404f47b7853a3a2a3d9ce3f030101ee032807a80ef019403b407d80ca01f203cc06500f1028e04480a284a30234128417b811605ea1d8c06b07610ebe03583ae8137022404d43ad80d60eb21dac06b07690ece03583b282ab019c0aa43f3811e0fca1fbc08f07ed0276044809c814302240504253811a094a336c63f0cd91b9e3e986e68f0f1f4c3c347418fa61d02372c7d30dc91e763e9879c8e3b1f7438e469d8f961a72380c7cb0e011e5e3ec92e88d2b1f6434a47698fb21eca3acc7d90ed11d5e3ac87568e9b1d643a6473b8eb21cea391c7590e451ba63ac86e88eff1e5c3bf47af8f7e1eba3cfc7bf0f3d1a863f086a08f531f843d4474f8e9e1eea3d3c74f0f4d1e563a787948eef1d3c3bb47938f261ee23d2c7930f491c0e3c987028f231edc3c846fb8f6e1bea34cc7db0d311d6e3ed875a8dff1f6c37f461d8f9218723e0c7c70c391a863e0861c802b1a8400a469d8d3a005234cc69900291a5634a8014873b039c032839c9bd702549084de7812a484a13fc09504fd368608191f08abb19042ae430f8c860c3a2ddc66f0b7508be038822e84cb0254132425d812a097212fc09504bd098604a82609b3b02548ea4263812a098a277c67109dd16fe33785be89e319c427844f38ce213ca276c67109d9056e037815a810b01b404240b5812202d20acc06f02b1156e320855a8ac319042b0455f8c82157a2dec66f0b79170633785c08b7319bc2dc417f812605fa27ac67109e918861f786208daf025436b4d998cb648ca6cac05323e5364603891c89b1b0b346d04d85859a36726bdc2cd1b3135de1668d94965f0b346c84711859a3632376c2cd1b091bae1668d7a8dab0b346bb46cb856a4aa20abc06d0836036c15a9149085a44fa03fc07f02ae44d2364cb2f04a11ade07681a502d249e4258c6b70f961be40dc4157a59240c486186ed1ece00ec8b880e9021a455c0eb808b05323a54037815702b600bc00d8123024213cc36481ad233612b425891990c7a05b493c86b30d6a1f643ed87110daa0944528813904ce09a429f82f904424442364c03b01d204340eb808b053201a4364816d233212b48c780c723351b26074810d0dd50e7694d8076818f10ac063925b0d921b2c3ec87db0d661a6403d839d002937662a580349ba3103c8ae46eb81161baa6e1c2751b5b1cdc390c7bf0e41369607492789b131a343074c9188a60faa625c36d0cf92dbe07a8091016a071c5b78c25866a0a2a5b7c0f5012202d40e481c70512478a5abc56b22f11c4e19c828a8cdb135c32e866c845301a438a82290e2523ae1208fbe8fd315ac879476f84d609a47df46f1848242dc1348e8b0ad6432203fc07f226a1bb68b891570532090488882691d1615ac8c746db8ad6428a1d3c241220d01fe378913522e2430c8ab8f6700fe42421cfc3a7231d01fe07482990ede43940b181110356022c034817b0dde1bb43e587db0d6e1b6c365807f073e4bb23b7c1ab01d2075c045829900d203d43b7816702be4664818819324921c34133919b04a21c4c3ed86cb0e4e3094160919706961f0e28f81ca8edf04440d580e903ae022c14c80690ede094438a87130f961f6c35b86db0d9601fc0aa839f818e0e7c8c7476f81d2022c13392b120621bae93c86b30fb21bac0bd470d8a2a0722384c3a722f11bc689a91712186455c7b38fd50532022c0eb80e9007209ac62546cf8a16143423984f28d4b324437846738e9e1dba310ce4703010e863ec86ea830f10d420a418187ea0e840c08e96830b0224071826f0086026a0c0c0930cea188433886350eba01b411d82410302369407d9263030a0a4c0c3801b25760c3c0428e771b5a2dbc31086290ce6073c19384d90cd908a63e587db0e021c24393820104520fc62c182c283034a1c36781790fd2393470e8e771c6e069c076924503a60a6404781790302042408c8dd1008e1c3492d822907e21a92386c56b1d251a9600a86a50e191d761668d888e8f024c3b046d78cde4812367c06700d2379a1d0c3a1059a08ec6c446a98972143a1d0c3a11c15169e04a91d687430fd474b85a7074206c47268e77059a362433886a908764c6428585151d361b3c1208e368d9f19c421d850f091e03c420e829900d2074c749837907824c5c1d646a99c9a022c3ae8e9d084e0b346c486210c62090435486cd1d22157c4758e371cee19d43388e65051609a42aa8b568d9b014c8ef46a99cee0b346c482411c6e074c14c80690ce619bc74c80f124b6158c35482af25d51aa673b80f11c6e399413485fb2495169e1fa8e970b4e0e861d08e770c6218a433986090af217dc99145a79cee387472685a70dae0b346c482411c6e074c21d80ed034a0a64034808b0cde496c98286a88d830abc2f846a99cca03b40d2829900d2022c06386a901da0a6403482cd0d9e3622354c6cd0f961c2421d86c08b4f38740d2808b1d3a109c2d384350d520b346c484351cee03b40348299018e) (ReplayFast.packedGroup 6 0x1bc0ad84ad209240f421587db0ae21b2c82546f1a0ea015c0d880f91d5a172a2cdc59b248e01fa2cdcb57009635dc03f84410b363c647118ffd2592413c0b181a723be42dc74b81990de1388e0eb829702d200ec6d291df0d661ad493a8e3116523a141298657252a0bbc196874902721d0408583188b3711045ab804b1aee01fc1ad859b0036015402b92a320ea05a40b18ff28b37166c96481a501da01a414b808d1c46058c85683d90bf647a420f90a29c474b240d280ed23be172c13380b503321bc4890906b07b2382496c46f181da0c340db92d907b20f6c75c90fd238506de07686b90df606dc1a583271d2618fc33e459b834a03b40d881d7052e0234048859b02d2058c7f9806f1c4639dc3ed459b8b96099c05a8eb720e9110603f80c724a642d2025c4410b3644c48a9829d009a03cc04286cd04820edc8bb910f22f21554025856b06ea3a14383875b0715166e220804d01e61bc489582990b3538f614c85690bee1fa69048d228b3702143668241076e0f8c8ae910b22d2457c2aa81d30ad60dd4691870f0ece1e9c1d884c30b351bc65ab87e9052e1bc25abc1572175110603f8e3d226245f4048806d01e63a24860808b22a60a740eb844121c206940778b570fb51106079804d010a0edc8a9829d00da02441ac8b571d0a1c3c3bb8e89088217d43a1917e9d13106c21180db056a45fa71ec07f1c7a44ac8b380f1217a022c14c8069009a03cc0368091010a0edc2fd925321ba06948f4841b0846036c15a916c9c7b1fa485d90cb03ae03c412090b70bf640623f4c07306b51ece01782208e2f289415f8a7286b701fc923807f02ae031c38b835b1b2635dc8f5807f02ae031c38b835b1d2e09121add2c900aa069404282411f7e06641ad87b307c61fa43db826920d6059489147e99fb2059436d47b3876e03b40eb8069052e023471e8e850fd21ecc3684e3d81da0a5c383870f1d121ddc1288269224217ec22447e981da0a5c7428f29083e3a2c88c435b848203b40d281d700d20a5c046835b0da21f6c3d9c71904a209a4755435b852e075c0d287e904a209a43d98e3d223210b433e912506b61d0a3f4c0ed0fd1406613490c89f7f466c73c4ead84ce4062711c41b208a108c756904a8e2f491c0d881d7052e388c38b825104ce09a47df8f3900ae406605a819d066e0d0a7dfc0ed036201347df80851cf2090480c819d02ba05ac19d906b2246056c26b8326a01712b40ad4717852e1c5492c8e850e2e1a8c0d28e771ce704340bd4e23812206c40eb82971c46094413382691ce6402c79c8057016a067433c833706763a844128a25057e29cc304844f1d59402e02680850d9a09041f19117203212248914e7384ce06c47398f3900ae02d475bc19d0cf20cdc19d8ea1144a0afc75b4ea18b7e14fc2a682209ce706c402680851cf20904890819d0bf619e420890ff07c214b452e4e2381da06943f4c7170df649540db40c782ae075c14b87e901d2031c7398fbb04d6094438c86c5013d172e07481d7052e1edc12890c90e2a162c75040c780fe491c739807f011a0a5c0ab81d70fd203a48ea80c720164b2482c816721f64b2482c8e23012203a416690f30332172c13490d1061a43f633e86c986b619ac19345cb8356075c0348297011a1edc12886c921923a241a592c50b9603541a050f380aa03a40eb8297016a3a5c13390d104a200f411440c780d2043401d815f02da416487d815b095a43cc87e81ad018d475673987e900fe47548ef90d1059a388c74b91eb833247aa74bc30d1d2d47ae749867ca3ab39cc3f491df02ae075c0348297011a475480551c9865247228f1c1e10441478694c807aa393472409c51df81d20a5c1348e90a3af190c31f8326a0eb075c0348297011a41d4134901923ab04346d2803b0d661ad493a8e310d2a2ca474282530a6e04e432b832923934b0c23691b18d421cc283ac0e903ae0a5c748825120321c5494c8da49fc30ad42f747e982ae39cc3f44def8ad637bc7424fd98ad646ca794c56b23611fa6794907504d21fa43db41cda3ce07326c4c4531b111dbe0eb876f21920a5c12887b71d5638fc11485fb00963f843668fd89d174954745519b85160ce474b50ff88aa183a864c297251209422e5c41b0b96036c15a90fea0eb09048684fbf811a0d2c36482671cf23afe19b819c9d6f183c5394df7872648542ad4df59bee37d433e4ead856a036a755c56b223139de2b5903c874f0d2c1a041579ce6435407681571e8a39dc7e3826b0072026c3619299074e01dc80e8163259241d2750d29925b13a7694c80769cef0e9c80e92c91cee41d274cc6af0c3939de0b180ed1c1201dc96c803f227a0f6473b4e09822206947044e9780aa0522749c35b06853a460ea803d04a24c0c03b43a781da06940b4810d0076382403b41579ce64354076829700fe055c7e3826b074e38fe02181d51887026c621825082af435407681a51c7e055c80e4e8b811a09a40ea86c882af03cc0488297011a0904964910720ea09a40ea806704a23a240ab92c49c7f03b414b8241220e09a40ea804704a21c5474487010e4e080416185550bf638fa73ec757069d0e061c0837f0c7939de20791469ce7494c03f4e65862e393639e87309c931c0438a4e3fa27a1b348a3407f830201fa71bc0e3008609bc3ee4e35861a)))) (q (q (ReplayFast.packedGroup 6 0x442a03ed0250076074c8af83cb0ad601f4236cb5b1a450a26129804b0ede039c144846d216907369588193050e0d9c0e6446d86ba430a144c2530ede037c073804b051211b47dd4559a5923eca236c35d1fa90a260258e470512094c3b780eb01ce0b3402590e52562064c143919706df0da40e591d723cd0a260258e4704a61dbc07390e504a61dbc0cc828900950d9e1b783670cf90a2607591972062043401d88eb06d2075c05b8069051201648c383d500fa1acc34a8375231d0a2674a82cd017a0374144846d032e19f430280b305cd11b605e80dd016a099c20787150aaa461a144ce95059a036415482c905a2467405a8569032e3a141449261076e1aec03e43a588660f8c233439f822e0502129c04b1c8e455c0258e4704a6430a194c519039d0a161b1867c84a71dbc0cc804b074a052c1cf85590eb60a740eb808d00d20a149589031021a00ec03b86b324ea38c434a8e8504a614dc32b832908da1d8630e86af06310e7e3b7839f0ab315647ea439f809606643b7839f07491806300867c873f0a74142839f21ca052c15b876111d60a740eb92d70d6649d47188e8504a6195c194831916af48a41a64761873a08f401e9110873f0a740eb808d00d24ac4818810d007601dc35992750f2e1a541cf8e84874b42443b08111074a23ae11e9110874b0a740eb808d00d200f496b86b324de1e5c34a8155074a463a142c267050a3a44888476f8096391c3b747d38a7e156a3b7c6f11ecd1d860d590908eb7069487241998de23d140cc8fc701be156601c85588e33181433e435f8a62155a0ccc04b01ee1bc47a280652176022c72b912b1caa1c6486a81a501ce44d4153875b007a00fc01d9107227a40746048285033219f4207835f228e0b9c1ec860125b24524359829f08461e5a3adc1a5074e0e7238cc04b06ba44d238bc2a70ec11c560ea82511c920802384c5ef0bda1bde2a285be8bbb177406d46f18486012a364c74f0e1d1ade08b81588b9706e404e926d0ded167e1c0839a8453348c00983ae836f10ec7f04157853215a42fb85d8818f0ad48fb409f8a7e16fa03fc5450af9012e03f804b013e44c486091531fa2022c92990e1034a03840ab8f5d0b9600e4063902b25921b2484340c78b96031a0abcfd122620a7487080e102420904887412184da38fa063c10d0072037c0eb808b053a01a403b86b30d6a49d4718869516523a1412882530cae14dc13691c8813f012c0ab8299013e03b409090bd1f6e075c13582510e2a4a640638ffd2592413c0db8f190072058c03b41b781da42f40eb82991f6e09ac1288241216e010c11440c781da01040634121836e04847e6859f02d2058c81292c92101167e01c80ed0ab3389c03b444185da0caa090c29903ae110401c812088831adc7d092c901da3ecc0b18e0925b20f2c7ed41b781da11047e681b71ea911060eb80ed053211042ac8ed88883075c07682990882156613582510e321b14050444191d603b40f8876e871715ac7ed412181da031e1358c42813f055c14c804b018e42f47db81d704d6038c12887190d8a048404f8f188243090471f90b6818f055c14c8069009601fc04580c71f9a4374071838b1eaa048422090812592056c812816d22d212b48b5915f035a1f4a220c359011606ac0b3916925223f3401c916708821e5c359807b078a457a220ce6d0836384421086cf22d504861c58f5500720d640718e6d1cd60a6403b86b50d7649b459487a50882420496492a302b64094017801b0212048c090813901360be4133826f064e442c330865d044218f42a885590a7e457438b83d50be6167a220c03900ee1acc9378359011601a40d5811102aa1e5c22091670206073c708851922d2124c8b5444188461d0c8b6438b81c606de14c82412216074c137804301361b0c362870124b21cb410083f11a45055e85d81572255012e03f804b036e44c486091531eba494c87085cb08820e2c8be46db85f61b2e399875306990e2e2e580e7034a0e2c03b86b307421b2c84392c91ce640aa365c08b0d930444364438b807e0e2a364c29d03ae01a403b86b324ea1e5c34a87091d09172e0b4816320564b24843444181ce069404586cb053a01a43cb841f22f10e2e2079176851303d46fd41b7809635dc03f81b7225639ac85e8f5500d20a6404580e90b9640949649081035604445b790dd02c611048b386db22160c3402a92c9210203a414c80691cd61bc435986b524de1e5c3ad815516ae0744009800707160a248af84950d9245a21c5c221081e15448ae83d507152d5e93a8d230756457a378d2cf1ba11b6e0b1806903a64b5c01e86b30d6a1a64937927502aa348c1d4915e88834b2484090bd0356022c22081630f2e1b2e35983d925b1172e85e810d24a643740d281691c15166e06683448883107c8af4289851219f20dbc59b16ae012c22080ed036e3c647118ffd2592413c0b181a7081e172c863435b896201da0dbc59b08822d5c0258d7700fe0d6c36592c9036e05bc0b190af2592015407c86db04ce09a405a906b03320c343648df48db71b6c3db41b7a592069407680f9081e06dc84e85cb89624b3a0dbc5cb00aa099c05a81a50332477c378830d01da06dc74992cf1d4a19f2378c0ed222e382496746cb834a03b407c81d7052e023404886f102d205bc0b190471fe6) (ReplayFast.packedGroup 6 0x116c2955179952e04d44e651778d1a1164296516d826a20f2744c06f02b200a406d47818d22480a3bec3890efa123430b861b0aae442c17e477d8efa1e043cf873b1d1145ae23984bc84ff14fc04f827f0b7145a62008416a2cf14f42ad49418b8a14d42d44397867a02cc147438f871e0e5c01a46f7812e025437b47a192821e828afc091012a0874148446d88da01ea8aec0972639454e04b80950c5616fa8a3c097012613c289ec29d0f2d44c6170860ea257163c43150e58b861a02824c5db0c11211610c855c8ed70c94824876b108a439418f888110060bbc3269125899e448e09a9238a2171e7c39b50c7842a0a32813c091012606823b5c76b10893fae19b80910126442a625c65f097121b606980970126431c28684f0908b211419b90af0386237a3b5d1110ed60c7c19b90af06d20d640e1886d1896024404a915104de3f2a625c31f066e42bc1b48359038621b404a910904ce006401582210c820cdc62590ae90db099c04b809100320254015824d22423ef4110809f12d11dae18f876b06d20d644368029003204fc04891071f3609ac814486d86b200a400c813f012a441c811485785ca4b0a3b5c31f064a41248608097012a21043fd864d05de1dac126886d013e218c0fc92c30e621cf418c815110be21441b788568ed71fec0148019027e032404a910720063fac0b1816502a23b9c81388510ed6217a890c26d04d23f3a88cc7cf0e664b0a7decfbd04d6443288bc0970122116420a511181a2025c887c3490301442e0e1819ea20f1fec09a8840a1fb3bac0b39034a1f719643e2504990f60cdc04880290032024c18f9048a1cb0cd4048809521c943ce3d7874a9c13109470450e585aa0a3a86ec64d21b9438690d87e4a1a3434418c50dd8632435633290d18d5e1f5a7dbc6431f6d432e2338414a18f025c04990c388e613ca860c029254542f632682ef05fa42ee7268318a16f190c91a50b588a614b2859c64d05de48aa857c0910126067a856c6e70fc907ae0f581ed0c7910a621483790ae20ed2213c08f084e1e5a855c0e301da3b32851c1d303f94276327868084f30a8c13c909183be0972843d0f7232645ec91b836906b245ba841c5930b1e333a840c5890b1a1614663507580de12ea835c5330aad416602f859ea09b2df48e650478cba411a6e8cdd107591a5634a904d02be05b485985a52105413682681671fd616947fd504da04e1694826504f9f4a059c7c6504b820603d47d1431da15615a48394315862a185418e4fc1852e0a647e05049828a0682823c4d520314116941809aa07b037c818c039013940ae34c86b4a04b019c93e501d80be00d280cc689243d3a5e06780cd0bd926762168567075d263e08f815892f70ab41a04963849a171c8ad49518166068a472c68b0cf9224623984ee829304640bf41438292006c0a148678b8e1a02391c86712a21c8c4ce863f0ce222444b1867c917718fc74b48918116023c044808d067a0cec44888bb11ca0bb4198874b0e421ebc13a81f103f225ec72a855d131e14bc2d7427f855e09fa4b1c68912c53ece05982929d2f1a1c33e4e8985fe18642ab49a3a43e18ac2ae49418e760bea494c1b10a511c8e391898f12c625444948997098625024cbc40106dd24a64d18fb30f9e48c2391ce9712f6163c4cb8593125238c43d88723011202344b1868d21fe0adc16c8e889d2f3a5c3e78fb399d23eca7fec387241d3f46323853f080213b47e885b89fe71a3c17086089d2f3a5c4b14fe38d2214927edc10123f214927ecc68d0cf93f4e346845f0a593f462e184f70cfd3f3617583189d2f3a5c7e684cb12513f3674b84bf1f7f114c7ddc39307c93ede199867c9f673adc4724f5d880213ca7aac74905ca060a2d6c5c70b593d1605584149e5314fc2dc4eb781164aca756c40109d93aae2a180349d4b19e43034e97a462268a74ac7cf0cc93a4e320867c9d231a3c33e4e8b8a86150401a4e8984e6224273bce6d0a552df65be834e9cdb070406d4e6b857e09ca72bc2730e421d2a72ac53f0ab9392617683309c63023c0468e309c7f1f443d64e318a6616ba711c0690eca398c9308e81001a348a708d28d2621382e07580df01d23f4a704c3790796224e1d7889300f51cae081872a9bf700fc07483d500f537d62a285b89bb300fc1df83af1ba3224c03c4c43823e4a8a283c50716df11cc27648eb823e05fa3b7c5450bd918162fa927a8ab304940bf436f88e61404276412182fe495c09384ec80fb09a40ea90c88097012c03e8e4722ad01f603e804b024203743b780e701d6037c1b78e4721c90dbe4758369059a18141b7855902ce4a3c7f1436fa562064c143836e8c0b073c28f92530c0923ae92991968eb7144438ac4330a191bc6059819e833300f403d41218242012c03e81990edd0d762f7807f0bd9094e2a68dd88333391c0cc92c921ca058c84841999c8e40c40b490e48243012c03e81990ede094c1ae836902020a740e3819302411a5634a815f02da42ba34acff302ce411a302d03102da4662129c369246e0a741298121847a0482129c36904a50a260cb81cc84a7040416681c7039e065c8188e9502da46640e6c5210cf904867ea8121222106660258e47226901f6025819904a6037405e82891cd639b43788f5501ce03ac06f90dd22ce3f340e6807d047a)) (q (ReplayFast.packedGroup 6 0x1fbc33e4d8d8796410c28b83db237906f6258806d037a482a3f7c023002e0c2c0ca813e8deb1bfc39341bd896201b40de86f50fbb468c7be46f5837a1aa6036857f878e0f447b843bb80da366c6c783bb1b1506f61998ef7096215fc1db8409081e35dc0de806d01aa0d0435483c71ed51aa60368f64837b146435486f50fba06f2354c0d700de18cc31486710d511f761868023002e479419b813e8deb01b437a91e506c63d6c1e38f608deb01b431086ec837b0d2c15b81bd066a0a4a0decd8d00da42ac06a806f00c6009412e87ef1d9a3b643ee8f371dfa3cec78d8f39034e06f421286f48fbb010c3ee41bd82ca069c0de4ed980e201b414c82971e793b3603690ab00e201bc0318ed71d9a3b647648fc1034e10949264d8d81aa01b4012826704ba363476782691da13636135826f1e6135de01380170c820e6a2bfc06d1f120f1c7bf44b186663bdc03684b10a2214746c692c4896312c41998ef70afe42c2310c0d700da009c98986211aed15fe03683c31af615fc7c350b189620ccc77b806d165e3dfc2bfc513258912c61998ef70afe0efc1e782cd0962144428e8eb32143495c33e44b180de008c00b91b9214a14540a290f5061a039c0b181a70962446a2bfcef7066615fc28982cd258915fe166857f258a148428e90a08aff15fc0378023002e039c1e590a9034e0514186911f096312c496b457f859a0edc03780270046005c2bf839b028a050432092350a42147428990a102c642a41e290b0a14344041e290f88aff01bc2bf83c5235a426c28a92aa8aff15fc8d7909f0a2a058c877457f8a22147c850816321e10cce199832112e20edc96984da86670ccc190897100da132c96a857f23470ef47ba457f864225c4265806d25aa3e24199920b00da10247c1807100da3d242bf91a2a5ab0f2c19952d38b1a4b4a199c32112e20edc26584e5064225c4199858d12c14a3e3e791b78e66488a821c3d907b646da77bcef700da3bbc82183d9207d49460cd87f6a0873bdc0368eef2086035c1ed90410a220c844b8858d0b2625844ae928f0a193bde1e592d51dee411c1904ef780da494477b52d38b262584947895ca4a30f1c0368ef524a201b49698ef4a5ab01b477b83b725aa0c848b684e31de94b56036806f1dbe4b5477092e124a23bd20ecc1db03b21a82970c165092a205a96ac5150a323bd41e08ef2a4a314449288ef2a5a70edc272497992f2266a968c3bd1ee54b3e29e855c92f316342c98978a59b18dc31584b8a58f01b412252c58046005c0a290b702811f2604787c88667035c8de850d0cbe0cca95dc58d10454ae695890111d214ade39983008aff0de421280d70ac61434247927b076915ee2bf862b0af54ac606581cea55f003c1da52ad89d610340cd52ab82c643b294dc06f20ae057c804528f8cbe47ca946c6470cfd4a2620085b8a50f0d647b2528581661062941c1d323c149f604792f0a4f74cb41f9527986f20fca93bc023248549ae06a8353068d495639a8182a4a301b41e18eee9127004c0038892a423206c0a88938a36301bc03683c31e11468e2b58960a0bf01b41f546db85d61b6a6ecc3751bb13e2e8d882fa9e5f01b47c585711ef90c86797905f06420cce06b806f0a1a0ccc285516d903624e42638924a0bf035c32e850c9e5f0c941908f2f01aa0d1c8d14f2f86423cbc908832522da01bc06581cf20be05bc40d52119e5e0c848b68167103545b6037806d1f123c4424a8f7e8edf15f43b7857e9e5f01bc19084bb12710cce23984b88643206c1908f2f24aa404406b850b0ce21434255806f066645b40b4815f20ae0f2c09a8323114945b640d832101ae3cbc28684ab0a1619c492a901124ae0ccc8b69251201145b6037921112490cce92b807100da009c00b83331dca3bbc2b58925077a3bb41cd91f312c10cce9358333066e45b2935d0110cf218fc06a806d24d60d14791526b80e201bc0368027002e24940ae81351dfe3c242b583bd1e0e0e6c8f988b9917248d4432525b9e1a057477952578046005c1858144a4ab035c28586710c7e19ac33e501181963fe60e7833703913cbe190881b00da363431f8023002e19ac7fc90111e5e050491a8144a023008c00b92552492404292ac06f215249461e58924a023057c0b190109e5f01bc0368f1124a23cba7fcc0cb1ff10c8640d80d70196135c286832124aa3fe619281ce8643035c2868023002e3fe40a2832124ad3fe6037806d1ff23c44928c15d1ded3fe6037925102d23fe292bc0d70a1a03540378023002e0d1c92b925102d249247fc525780da3db292ac06f00da3cbc82f92518196008c00b815f02c60c940e7901124930c8c0a2514fa49245142b3914ea49315ac2b491c0a48f48b491bc34d24571d5c3f54951867a254290dc73305f9484e2b58ff0a423058c0b483cb1fe13fd60b181691fe948268f9839aa40b45b43fb51f79046204c1d18816a3e701c48f8c53d0af91d8e35c8763078a0eb400480788b6f16d42db8576a3d70a6471151e185321f6a34bc6971a45477e0d5922aa3ab074c221c2a11a4503ce22191e10ee5013602680f3010917062a285c0a39317942a28576a387033c06685f089d313a4921519d80ce06bc368519b819603241be805d0069463e1fc8506a30f134c292907508a145fe0548414a2fb1ea439841c5838a) (q (ReplayFast.packedGroup 6 0x4e41bb8f7b091203840768ed71eb63e1c142828708b20b9a244c06d00de3c240d3815d03710dde036806f1e12069c085815d02aa49fc37c8376827301b40378f09037a0b341b18f27034e042c0ae815524fe1be436f872d23fe1b641db81391ef60dde07781b8827301b479380d70196119c2f9813906ee01040248ed7081e3dc21bbd26d00da01bc784810b00e23d0c03183d71dae103c7b8840b09123de47a983770a3512260658017016a099c038806d1e8609f47ad829901da0b0a09ccb2924da01b40378f091e4e057408580711e8604ac06a8063002e00944a884891dae103c2058f711ef201241bb81390a36023c00a82f91ea6074c12f8f370fa6088228dc08d03ae1a62244c04107af038404e436386c64ac4036928686c701b40518f7d0a3e01bc78485151efe06bc2ff40a38c6601b42448f7100de3c240b0810b0256035401283d71dae01041b1851b1e2e06840d5833d02aa097436c8f5324da027405180e31dd90d8e09583630345146e25f806d1b1e2cbc0c5867d06da146c27b9075102d146e065806d1efe146c0e743d780da103c1eb8f7a8c6701b40378f0902c21fda2ffc06d1ef614547bf84210a4201c47a18d8f165e03540658063004a19f41b281c7032e0cf476b825d01120104072809d1ea644f435f436b8d1219f2166c36b00da0b3438c8f6486c701b41b1436b80da363c597867d06c749ac7b242cd876e123c036916d09ba3df20dec3b701ae032c03681bd06d60b341b18ef708ce18cc777806d00e23d0c7ac85ff1f0215a47a04f5980da2cbc9624f4180e24022319cf3d076e035c065846700e201bc036842b0c660ef47a08f07257206bc24e856b1e4a3f047ac8603201315ec4b04fc18ad60a640768e23076a003c00991e09def0dac166897980da24dc7b883cd1ef50d8e166836b06c601b479e89791ee23bdc7774f878a3a19f277bc06d079a3dec28e8b2f21413bb61368f5b047a3cda4bcc36b059a01b44bc83bd1dd925e677b836b06c606f427b83b70046005c0a2830d0ad60c8c2708ed90abe25e47c1c0711ec3197c2be493787864b42319c4f700de01b431986290ce21b5425e849d126d3cf60368023002e190c0a28d729e770ef47834ef7859a0dac038806d1e860ef47a042cd87aa0b321adc16306b50b361e5836b059a3bce1ec91a8859b0dac1e5806f21363a8c16683b701ae032c77984671dee058c95c90ec9def03542e58831064a0d048c24ef386d60f2c1b1903b00de426c01180170a3e43b40b185cb249220c22e5c58d0b26208c8b3881e86d70d8c0de84f7076e009c011801706d60e6c0a2830d0b961572778c06f00da06a40d78efa8b9718c476c92c50cd613821b5cef7037a172c1e58ef0850b0dac1424ef180da10ac038806f00c63bcc76f8ee508123bc41bc856b24f61f1a77bc3c30b9701b42e58ef7207e0f647774f398316071a77bc06d165e0d8c0de84f7076e009c011801707364b140a2866b061a138476c855c9dbb09348e54ed980de18dc31584bc9b1b172484e45cb80da2cbc1b181bd1b1a1474962851f201201b4777806f1fe2058c07381af081e3e7c01c85ca9b1b0edc1b181bd09ee01b45978d8d1dde103c0378ff11aee3b6433e84e50cd21374808916b201249dc0b192509db319ac2724d8d89ca19ac96247ef89e224da3e4c64b0cc90d8e1b1827a89630f6c853442787b645ea1b1c4b1037a0d8c213471981aa1a441a346a981d20a643cb90250d66001403b442787960f6c038806f00c645ec8539143077603a40d782990812103c8d98fdf084e00e435f809c89630d8c0de84f720ea12c435483c700de01b438c46a980e201bc03680631ec23df47878f49085606bc1de856b1eea10242078f831dba1f1c07191ea896306f403684b11efa01bc787849d00e23d246cd8d8509ee1f243f790750ad624fc2bd867d0bfe1a246c644b1837a13dc3e487ef20ea0f1c1db86a91aee01bc0368b2f1e1219f424986890d1a12c2766c0d701aa009c9898e0103011fbe33c87ef0a511f2603687c88c431a4433e83650a510d8e03683630c421f2677783c71de918861b183cb07b641021b1c1bd06c609ec310867909ee0edc06b80cb047a1fbc29484670c060f2c038806f077610241ed911d21ee429c8a191bf236610bc15087c88c4319e427b9075076e035c065806f00da1fbc29484670c0618847be87199e12124c49c462180e215ec27b907500de01b41e38f0f1e923cbc24e893e86c70d8c13d43d380da0f2c9054363837a0d8c1b586770c420edc06b80d501961c64233823d05ce1a24291826707a60f2c6c6c1bd09ee41d4037806d078e3c3c24e84b087a713dc83a806f00da0f4c7be8f09092612c64a28595128d0f4e03783bb081e0f6c88e90f7214e3f7c0738163007a411496b43bb87aa0f6c8d54363876e0d8c6bb83bb07963ac41e98ea286c7188433e427b84f60d4e1e5904284f701b490541bd837a0f2c13d433383ae1f6a13dc4b1037a410c77b8333096206f47668d8d059a01c403785191db2429c8a190f71d62039c0b1867d04f645ec8c983530e8618242bd91bf0ad217dc4ca427b86c608f488e803d00e2450c06a80cb00ee1acc35a92750dfe09ec1738603237e15a48ea427b83a6099c13d820122c6161c742c29d1d093b661ed81bc9d9b36341668eb30a52) (ReplayFast.packedGroup 6 0x381610a855c909701044254e0383ca0aac1324deb85ae0a4a6d2d2b31b3b3a3c3404d858f5e25026bbc2af0bd903ce07580f28fbf194c3ef476381d61d8a661d1211f79181621686048c43192c310451b80d2146a1ddc3cb077525e62c290828f8f01ac3e347bf82d21efa3cac08b011e383c706808d1c0a4afc70192f71c2618c43148794804f19bc06a80270ce2035c988910e926f0ce48af48c18556367245cc0570441224e3ff88e290b715c434b47ff8116023472447ef88760abc06d47958ae21604391476d83f209d23b0ce3111811c6698d8003001e3742375c01b00620e6a36ace3f0cc91afe31c857c8d6303a434bc8930d2d18ce2c785891a951886261846b094517fe4e284cb13a917ae32a864b0ca235a2293c1050202149a2f4c5910b1616546a7451d89d2334c2e28cd889d317242e38ccc86a70d4c90544e38b0616442c78cd0896333248408cc28937049c274439f809e0e7a23ec5490069110e347860c884f07946f543f3886e13ac28543d78a960ffc2dc4377867a3f621b1c1dd045d0a262f480d90bd509ee02c80b483b7022c08881ab24c906f62618938814715c42214041814609ec02083cb00de01b41e38f0e808301bc036827b0daa028c1db8041079635d477d87ff0511010605183cb037a0d8c0d8804103b604ac0d1885a86c701b413d806f01460a24036806f081e3cea020c0a3077a076c808806f00da09ec05181bd07963bec78383631e1a103c2048ec91e160104212837907ae1afc3ac83f286c709ec8d841db81460f2c1b185110a3e01bc036827b0daa028c0de8d751e223bc47c3837708fa076c7644377885601bc036840f06ee3c1c2058ef906ea3c2c08683f30eda05ea0edc06f00da09ec36a83631aea3e1c28f85111e223bc477d81bd0046010407081db04ce0cf404d817f0d7e3be41d08e7283b701b413d806f00e23bfc051856b085635d436a80d50196076c77e81d325061f6c78182a1050a0b9c3018f1283b701b413d806f00e23bfc051856b085608f47818fc123c2126c24b82f103b61d821b1c06f04f601b41b18289a3623c3213dc0a3079612c413d81bd014601b4144815d09c6147428f84268b97189430f84bc8a3b12c44bc44e38b960edc28e84e28b971ac41db806d0c7e24dc3ff84268a3b0edc27286b1076e01b431f866b064224dc27b843f1db23e0c3194289896209ec05183b70a3a0a2427283210b9613dc76c45cb9f06208c2ad8587103d0a2614484e28a3b12c413d80a300da147441884d5126e205c288849d077a3dda28ec5cb096312c41db827b014606f42ff862102be1472370c4ef262114763588d7700da009c00b839b0a3a18cc29e91f31f0619a4270451d8cd6139428e85211e551ac60368ecd0dd518ce038806d0c6615ac7a387ff1e3918ce09a88b885130a24190462184f6188433483b70146009c00b839b23e647dc26a881a8c430edc013801710620e6c31091f32575188641883b704f6138432f92ba8bff06f40ae827b01460edc0138017103617fc33484d5241247da2ffc1bd02ba0edc0d3827b0216028c013801710620e6c270848f02aa1b843ca86210bfe10ac27e46218c8a19248f988228bff09ec0de815d106212fc05180710cca1f348e888370cfe170c2bd85671045148e358867e89630f0c0514489834e03b4812447d8116022404680d500da008c012847d1d963b4412e833d02fd11f6045808f00da0ddc2058f18884f0ef479243d388fa18f213dc36304f60f1c051427b84f601b40de812b07a6028c7b58427077a3dd420787f724d6068a213c81b0e3214b21e9c0a307a609ec0368d9b1b0a028c1db80d70196122423384b10d1e109a258c06d01aa0d047b5448980da146483a82891f1109ee0368d9b1b0a028c0de80cb02ba3cb413d8f7507723e1424481cf038e148c28c90751f12127409a9235115512261b6842786ca19f213dc3b7014601b40de815d1e5a09ec0368d9b1b0a032c20484270a32479c83a8f890c4212740e3818b0fdd109e06b80cb0c650d8e1e580a28513127440b4139835e12740aa40a38272028c0de828906c6109c1b181bd0146122425885ff07b6057c03891431b4a1ad4936903c8bff0f6c7ef44b180de12c21b1c3b706c635dc051813900da2cbc3ff85fe8d8709bc14c8e3725160d2c361870121460be419345ff81aa38041ec919086c704e4051806d165e0edc1b183bb0ffe17fa594c2bf06a11ffe06b80cb0a3e18ce95c846685130d8c14445ff87aa3bca144c2b703620a241ed908685130a241b4806d165e0354065806f004a4ac40e3851f0a4219f419e825d047a0f64852911b1fba45840af826d0ffd0a261b4806d165e0d8c1448489a086103c1dd428981964ac414481c6873b065c33e4363876e35dc1664139814606f409c839d00763ee406f8e1d1f72037c095929b06c50e761ec83d521ea103c8764139891204e21adc1690076069c1ce41398272028c0de806f214a069c073803b06b512261ec80a286ef008c0c8817e827304e40d380a3037a01bc0b480e700760f5484d8077081e1ad47d8926d07ad0d8e01d8e9c859b0f54751428780e24b1a09cc0a3037a05a4073803b02723a7437c4139814606f40b480e70371028e0368b2f037a0354065806f1b1e3c2408582cd01463df41b18f2702ba069c0aa927f0df2))))) (q (q (q (ReplayFast.packedGroup 6 0x48c29e4c24d27514f1e8b9911304d245629e2cb93049a2fd29e1cd6d049a3152255c4a7095607829e0c5bf0bbe09729dfc55d0c7215042a1830f277b04ec01a53bb85e60bd401a51d38c8e474a291c6470a451aa603486a8a77305f4279539d8d063a3c1975397a73a4e5a921d24303414ede0598414a76b367419753b3990a132c62d471980d61c629d8c32b1d1e1a129d7c7410fc94eb608d811d0c794eae32d857ca7533df496153a78a7e38129d2c0a7033d4e8e23d84eea743192467d539f8cde1e029cec4c3099e286a9cdc1b10a59130626084cd098a32b29ccca79098a340a9cbcc71098a28a29bad37508294e060149380a72b130c26789de9493197c2bc44c194761304524539396a213144f55391a54612e29c7c3bf02e54e362c2858f17d94e2e5bc81f917dd4e2629985a8a70f161c6b2538588be0faa880c6470fc644029c1c4d307c942d626990b4a70300640a29026a6ff1f947c4537d970207e45fc537b8ca64de62e39377857e4bba9bac4371c214dce27b925ea6e348ac3404e7d9cfa3e229b7c65b26db1a2426c921ea6d71a2426c90b4a6d3033c287444d88b6113406d53678cbe18f423ec54708f94cb62a4932c890b07e424253658ca205449b1d22d0f1212829b0c45522611e863d0906a9f1707e41758f8aa63f0bac98f535f8416085c01a532f8a8e15f2960c2eb0ca61b9a92ec5c7265e49742d551af842e0c3a74ac64d1d2912168d78485090e4b02231c2e308c6182a9aec4cf098628fa9adc241061d4bc697880daa5cf0bf497384a0a6b30ae49abc7b50f2213f2935c13524d548de15f92369f1719647c55331815e068a845c2bf21153c6678c93311a8d4d56175813505f94d4e17586590dcd1ece0bc819c80b7016c3d95351a6964974342534f8cba135c919534da45a489c8a1531f83f24c7a3f3c7e7269714cc2d552ed83f24bb413a44578896115a9a4c60f268f08fc1f35345833a067c9a1c05502894d06067850ca3a7474c332533f899a2eb2091c12302b14cf610c855e843f04f410f830ea67713dc25e53398b8e3e2299bc64f194d4cd631684f2a6670af415c87b4a663171469e532f8b8e194c33f528da3a24a32996c22b0af900563518014a657014c12253238436158298dd31b14bd4c8626584cf14614c7e6e182faa63b0e4c2ad531b899a32fa98cc2eb0c9a0c5a98bcbdd09962eb298ac57123c14c3e21b850ca197024404b80c901a6432a409c04110254c3698684c30996328a986ccbf098233aa983c5350b8a16aa982c5950b162fba981c57d0aee08b42f653018b2a2ec297fcbf325f716545d952f9975a16545ed50af8192073c85752f7833a068407a81cea5eb0afc1a652f1837e0dc2977d2370d014bb679b871ea5d7171c2d486110d014ba673c83e6a5cf1ccc3c24cc5a5ce163c2ca8cc4a5cf354c2c98cd4a5cb0afc95852e380aa02d2970d2a309794b563eb91cca5a7170c30452d180aa4b2e07b80b4a58f0bac91c52c58a8608342ae52c1a21641aa95fc22b0a9207ba95ec1f916d54aee21c860aa57303b494152b7869e48ac916511b8b9e446c92e909ca2631a3c89852b183f21b6a955c60b0af608e41f5529b9f7a12ca8d5c2b723554a2e88d925d25154a3e02f839aa517173c327867e9d2b0bac96f8e94a50f12fc1f552778c3e188c2bb50a1a3ee4282935c4cd0ef949463d28764a4930bac32b86a0a46b0b8c307520b97ce161c5f74eab8ac215741cc8eaaa4131a3c87f510ba2160c028fbd2c10c1d47ce91b8f88a3d74b2c30751e58cba48ca8dec53305d6194c8a187370e621e7c350848120d546ce09a89c4a36307e4841d0832399239e17588e70cc946be33287cf0f361ccc835848b0601110e1708442a35b116429551ab83620d428d1c4590a4945ee22c8606a2db132c8e6440785c6101a8b5c4550c0d458e2e1860ca2c30adc305515f83f2450e17582faa27b1a1c3035121a59e15ec118860aa23f07c4967511d83f20c0288dc5350b9e16a2887c2370c1144068728606a1f3170c7f950f78872036a878c2dd0c1d43b617590eca1df0adc14543838706153a876c1f105f510c621884390c1942c616c860ea157197c2bb50a387ca014c1f550a1887217c273ece7d0fd5426e323864f1a9d421e0208924a1070bac47350818862119a821c65b0b013b5e19a8ed69e1b3c34332504182a2437281fc58f0b22335a81ec3351dd940ee0208932a023010447c5009805e00c413280d926213f7e018801f02893f7601792429f830bac17f445788ae036a1b5c63f06d53ef631b85769f7311d401a4fb1a57a19927c4c6530d013e16095817903413dfe32f84b29efb4894220494183da077c2ae46d58c921b544a04cbb899632ea7bbc6370c5612ca7bad2270d013d6e1c991669eb3040c2334f418a7a3cee32d85769e6f0b941804f258b8e173c6674f198b8e173c69c4f17826a275a788c5c70b9e2fb2786d2b70f9d3c2e23b863c9e0f04d44e14ef981e247a277bc68d0a553bce30f867c9de30b6c1494eed8c7e2392724ce49244a4b0a2d8c5350b9e16c276bc2d5052513a62748cd49d9b114c26c85249d97115c1ca84189d934a3c8e64e9d8b5a171c3f3c7af0fce1a02739c4551c7f0e4c1f34d2d8b1a34b271bc1351395387667491ca9c2701044524e0f842a1582706c38920d5) (ReplayFast.packedGroup 6 0xa5c0ea803d04d20b0437a81fca5af4b7496b545d8b1e2beaa2dc6710cf94d8e3289362a8b34c4c1be8180a7e715149f954578232047427754558bb637d2a29c095055e506aa28c67b0339513e67c84c514dd51361fe8384a8970a642b58858a893197c996932f0069216e216885aa88f037c03d51b5855e09923a2c745239545263a087870632186c251513f8a4a040c29447038e0644fc2b391488e0715ac2b491b48d8b1c0c3624079807a01e2a22d27102f5510e0888154a88304440bd543f866e067a96ed2dd058150f677583cb205d50ee2b58696a8730de421283aea80f00e403c4f0f9e1e501c7744b5193d605445a85437806600c417b8380a86b014c366808507c214b2a19c33d06d5499e344852c825b272c54a8af9025a2aa2908c04f02893f3607d81ce90bb15a48ea870f0f4e166242cce23075e003e00780130fb504b6177865310ba2164a1a82fd242204b4a198ab90ea20d3c1a681b3036a05747e690750e7e1abc67487eb12ba0cac340817b052e10bc9335435a8661cc2908c34b242150ce175865323a21cf494986810d060c644ae842f035a05440a6878ea863019c034831aa4ff49fc34e846f27a5486e09a921aa85f0acc1b1542d88d63a542a99082a84b017c11050ada15a1a0a9cac6711175278e26789e2a7274e549c9478f89fa05ec938878ea82719bc77653c18ab610249e0521195720c949088ab8a5e71014276521195ee191c90887cd23a24bcc577858f15ea1a3c1709412a5e72bdc90887cf0e664eac57a930903e2086497953ab8b1216545788f5b15914c26170868f259e183c304855d0ac210d429f85f123860acc122805307be0212979caa925862a52908c32515ee48c426789caa3fb0cd416e868f06e143868fe84b2a133017c8074e4d8ca63932358c2990d6141d632990e124592d661bc842500d6023c0d58b58a0df03c4984505d80ca4bca815c0f1058611147f6c7770e5d0d8608681a502f507b6130825d03da16e21aac36106aa19f26bbc5b51aed3c3e0b481631fd925b629f85ba92c325843a948e78c9a25b44734e7381d201ea4bac64b247525c62e1942692db07c412249678cc20c9a4b0cce912bb0bb419649398b86148a492d2df0e7e0c6a47fc1792565236e1d483ab24c91fc6038806f213241c42b8908e892f33a419541bd892e25c40de87f112c106f60de8939092e25c40378f831db24b3427b84bf284922c629f931c837b06f40a8881a8fe30104492806d0b0a16244ae8e7312d906f63f881bd097e125c4b8864b0cca1f343c186210ad62584038857b0b86474c4ba478d807a03ca27fc41f01e506f624b897100de13fc853848f037913fe02087f1092e25c4325806f00da206c2648f0f12ce417477a80e711620c7c18688ff20de473c0d981d3007a1f3403d91d10f061acc93a878d08d6028c2508f89085613fa458c06f00da125c4b8881b0992259c9e8864b116248e417688da92cf01bc06581cf06b242523f8c06f00e2125c4b8848f1036132426f907889af40ac03d449780e201bc0118017092e135c40d83231162051409a8fe8892f125c26bc32109ee0104492921109ae41d224bc81b092e0c8c458449785f222c40118017028a04d419084f70fe2032c038806f00da3b7c7f883cb0ad610ac4b0865b275615f4a13832512ba14bc2a28ed90b8623fc0e7896712723f9424b81a9036a4c949a9829d0f5a4d2aa15c2ef062d50a634782dd0c114eae29e80712755509e038857aa84b01c42bd85c30a4625d2a11c1eb04c91d8e0ae8762a4bf02cc20b421f8676087a8efc69124bd43f634390fe8d87037c3614dd1834a477a3f0c15f21f91eee04587e08ec7069c9e9400582c61d8c1e291ff0f7600440028dd085b70b6c16580daa843013c042541f8ab64b141c7541d867219f2a0dc103255150661549326a3d747ac30348458a7a2112778c0a71de1421e46085809a37190468d833b0432157418f86310c723f6410f90af210e4efaa0bc091012e105aa0ac093012e13ca3eec3bb0fb9346e68d8326a8274394304541185a2178c305540f8c5a18bc094540d87324c8aa05c2d10bbe182a68dc641066e1a3c1708ff3242a19f4307855b081e10249528d1b030150261268440a80f05a40ae8f028aeb15d431e5405866e070c0d1454389ee14a2283c50701b5083e2a1820f0ab9500e2ed85e304c950060d1819f023238aa9d0c05d028917ae2f593a0a7ff470c30653ef8676068c0cf813b27dd3dd67ba92c2a7fb09341974271849a09c29fdc50127ee062c29453f98986132c62b53f78a0222428bed17d0b554fd6134834ca7e7176c2dd53f184d21102785c65f1e154fbe0498034a7db23042bd4fdd9fba09729f5d1c30c15442666191511f9609bc884500f812e403a9f4c6790c114aee22792baa7cf430c38a84f0a7cb0cec09d817d03414f8e5ca8bf117ee2c9c29a824d0b5d4f86316857ca74705f49d153df854609829eec2a3055216ea9edc2a304b94f66126832aa7af017c2ad53d583be098a952c19f254a068a807c37d00693fde2658c129deb4f448078ef502c63fda9e9c10b02a94f467968f0f02d24172796c15d02be3cb29e2d3c516494c4e98981808e6b1cd417d530fa61e13ca9e1d3c317094f3e3298fcca79b0ff420853cb82221222726d1431c9a3f32868c64721a2)) (q (ReplayFast.packedGroup 6 0xd16064876b038e0cec0e7864301a6034404b8091005a10541a2931323cd20664a6858f12ad1d7e04b8091228e21b428c841480430084048802d00520064015814127de05122e0c679215d0f4e136826b2029076e16c860880970f4c3b5804b06462452025c1db01a200ac11783d32182012c1a583410b820c8c32b88350ebe222c44b89bc8ebf0f4c06480910126086418689890b0626d488b81cf033621ea2e0c3d303b60c8c4cf41db87a60c8c2b183d30096024404a88f503b615ec40c889b0ebe17044d6824d113a3f2a2e0c097012a170244ec03901be025c04a91571c12455240cc091012a084411b828c849718bc31c857683b7012c1e98091012a076c19c82110521076e86088f500ca0344064809701220254049876b11361d7c48a8819136a0b9c15f90bf22a245bc7e79171210a092c124842506f2037c01c81da9033170c04a93f3135a26f412691cb0ff73a3c7c44703849a1d121e9c04b07a61dac19346bf866e4e021e9c0910052006404987fb07a61a560a2819a8ccf19640a890ba87a71dac06880c9005200ac0e790470d12056435f889d243e191432d915307a608bc33380190052051440c80d101a617c404b80950d2a26bc4c8870312112276948915c8ff71dac06481c7220e0064014813f064a034401492a30682401c7f781630ff5225e2b4856b26e2058c847488b80ca025c0488087012a024c89390b91f8644d483891332206075406f803902220f2c1bc84d68e0715a42b59371211e05948c946678cb6454c06880d30be2254c04b80950cce1c0c89d85a512a92216865883b8726505a333c6670ad2159c8944667a2ca15ac89640e18ad63e02025c04b01c2199c3e3c23d259d199e3af804b01c2090ca4a80d301a217c433387c71ea503863af80e0849f3b441278ecf04d23b4a127c26b04da3cca070c04b292a025c04880950126038441d89ad218223d47b28f151ea23b547b38f571e0a093c0718b589077012c070949501a603440fe85f10cce20ec420c6870c11199e068804b292a034c2f8802b045e199c7bc483b81a2034c2f88999134a26442e38f6e8f8f012ca4a8f311322199e2b58f3483fb14f432d857d04664b3a070c66703fa210441d949501a6034404880950cf21a24343828f0bda3d0407089b9113a26bc15f87c681c30384442888a81c3025444b899901c226a2442c09512c625a2420c83b0d12237a0fec76b11a21dac0fe884090a308ec2be4841910a525448480d301a2025c04a883b0d0e2464487870912c520ee0648019048202144d183e10ac11f1e126915083fb024404a90c68097012c0fe82430ebe199e04880950482199a35fc0d10681199e1469109113513d631786be83fb0c8c0fe802904860c9427a92110032032404280910126066c6c48fcc89eb0254121809104820a340fe8019019202149a79107003200a409f92a310c6210441d87fb10a207e40a88fe688273e4c2aa8f9c87a7025c049933483fb025c04981fd0c5a0f4c27987c687a707f406480190cce1dac19180851d9a025c316809309ea196c0148fcd242225944ab80910126066c2c1886283fb07f40648019010a0f8c1f080970122104a0fec0d10c7e44440698097005a00a404a802b0126487c191823b21821a24661835d0d9e16f427884bb05ee153c1e940e18b9e456a025c1fd293a3cd42b5804b01c2264406883491e61038604b80950b79012e4d2865301a200ac11780d3012e024404380950126170c2f885a1009610941a4876b120e4dc476a8f151ea20694070829d06653cd6068802b045e0d2479f4f3181a2034c04a85a10be23cc47a885a51edd3cc604b8f669987034c068876e83fb07f43afc0d1069107f6a4e81fd21821d7a3e3c0d30a16411c287475f8ac6025c7b387c71e0a1d7c7b647c7812e024432d802d00321f1c344936f243e0e6c28884128f8f025c069802d2626024c367475f86f2109493d87c683fb158ca4e876b064e025c7b38379084a02547a880911daa0be486088351e0a05441da875f0eca1bfc9308e851e7e08cc11b8f351986010c0ea81fc91df4a4c4ae4897912e26a412688ee9da33b44798826f1e9d527606883491ec93de67c085691e853d4ea4a80951ea6025c7bc8f810b4a26b47a08990a16319e4858549b806600c417b549982fe13ca978c33d25e1525e1fc850309d90b6e16582db089a0fe420a5495812a025c04f5493867208441455371a6e20d3a4b0c961069d3f8621c8fe0a8cb18fc321946517f1524633b860ea91f1614536548da71a2f842c48be4a91703ac0748e82a5e30b6c978548985b243faa35d46b0382461aa43c1c30a51458e8b1867ea30f19dc8c380daa90b074ca41c2991a4552060c28dc0a8ff1084079547d87d2103c1f552498a624922a37c4cf1472163c51951878a0a461aa35d46b0cee11442964fdb897e190426794791fb651bc531947b8b12299aa3cc4cf28ea161452c547793fe07e45345475899e296aa39c135153d51be2c7858528dd51c62678a5ca8df133c536546d805e08baa35c61f0c4a01bc25c4fdb8cee3f6aa34d4190c0d3f6e22f8d891fb63f4aa33c4cf1481519609a8a78a8c729bc09a8bee86630bb41268330a8c3472c1a6824721dd517e0a484f2843b087496754198876506296ec43b086e37d237ac06500ce01ac78442c181d2) (q (ReplayFast.packedGroup 6 0x123c24a850d1f4a14542888237020d25367d1904b01fe3e44763816307964b6248ac2950aeb0d247cd45738ae615d2487c2991f323e6c14a9272920f06a44a648c985524aa242ec5c30af51c360468269249502f607580ef01791b2613c8f968b2f15142da8578875b3e842da826486c703b407480bd9f22014476340058796031405e829500e200841bc85970ac6364411783631f2e00bc7c98297007a3e6403d86b324d20eb424781591f1a127400280c71f4d165e05e8e09007a248a1d9cf9d06ea23221d7c239046a3e62028c23b1f3e3e542b583b31f4a36547ce83bd06ea1c347d3842b075e1d949308e851f2e014412082431f261b247cc43b380a20ecc7d1802100da506c209c2b51f3501460288d951f4a1b347d183b387663e7a028cf951f523e7448780511f4a0f44120885c80a33ea44878f9d1f2a15a40288f93082621748ea83b7079a1c3c7d187a70a3e165c33084e480a301448fd8fa3120e3e7a487c5f711f121767c9841310b91b26157809501f601b4a298fa3121e036a07ec5f901e20a5415882ad1f2a3e5c3648f931d0a481c468407996b601ea002c1051f4624547cf81011f2203f47638163034e023403281051f4603741e28005093a01e47d386b30d7a1e5c3bb829f1f363ea472981b692a7391c7cd43a7852e09a41d392d6929b10848f4492384663e4a44bc2411f250046008801302aa1b7469144298852225c48cc2611f41245620f8f9e87030e0480e470d80da36a407d8d950a2a1c347ce8fcd066e24547cf8fa306ea107c1dc8021120e10ec06d8295055e0acc7cb8def1f2924561f191ef11761392487c1d30532107c078843b08723e9c7d0808f121e3e440d4856b23c1243e047841f00d60f044878e631d0222760d781ad113a3e32487c3790ad60eba484c03d01d601ea45ec8bd075d241e1d98fa51b2a3e741ba8fa9046a17d47cc823f11910ece01080fb00da24241bc8fa1121e241c21c83b30ad63e5415980da876703ec1e0806d083e0ecc2488fa7018e3e6a484c909121f3ea411a88f8921303ec1e0841f120e0ebc1d6856b091e12542488f951f1a3e9c159843b1d11241e73187730782107c46f88f984863e6246fc0f10bf6111a1e0c3c507820ee47638fa51b2a3e72468c269058523262b38f9d08260ef44ce88bda4a21662199c08d066522de4bd8f968d931da436447b78ae210b47319259075e004c051476981e20a841e2885a8e5f09a43db426188123e720e8c5f70ad20a640e8808d001a3e5c71e8d23055a099c38782610e9e16842ec41d1853201a43ed924b03a2075c1338de71f2d1b261208ec688db000c006846c86ab0d541a346058d92348a11ac5670786107c11a83af1cc6181211ac3c3083e08d4302c77320dd08d600980090bf20a6c078872f0586099c2b383c3083e4a6492c807b1a463b1c7ca82351f2609a47cb84270b4218143b4877120dd1cbe1e1841f116e1cba45ccf99053603c41e2885b1f2a08cc7cc83c5083e03c47c9803d00f61af445bc77720dd22a69298f9a913b310c7c748978ae20dd421683b491173d544ae487b867a379a053c33d014e068a439d321263521a616c949290c7059c0b6816f1fc9217e07392968efb1df413682691f5d1df67d5826b20cd1d7e4f18b688d8f26fc09a8a7e89570dd44ce44a7894e15a42b58eb4894f39742b38e5085c71b1c22242d187860f646c7418f939e04d454c41038c7e1a1c33781030cf904b678b8aa08207063c343875f243e0b8c2888323097e040c096418f8d0e0b8c72a853f258a085411e93c10c1104b669a8bdf198204b457c877d067a4af2096ca61026a2f7a081c6870ebe487c17185110206063c09686cd009a45a420b83f303362b820e4c545208504b6343875f243e0b8c2888433039204b408282d110bd04b6343875f243e0b8c28884dd06460c942538103031e13dc337863f0c1209142e185df069212ac431817910d20cf40964869867e066c20787d31171218e34287e319d24acc5058c13171604d4a1e485f8a1621b406d44a78d0e1d7c88782e30d0e487c288866f0bbe176c42f84a709b9217e31f81e7045d040e28881031ff1213607f9420831f1a1c3af921f0616050c0c782e30a22137425384331eba142a41dc46b26c91d7e17184590ebd20669ee85df0c111d7e32e87148d2b194499b42e380421a1c30781c905c647e21a2c01d00660e6a0e4c0410d0e19bc0e483450c1e24d415b863f050a491c47c434588b206f20e4c1bd08b206f482386870082247449a865109ee19bc31f860f0c0e14ac14285c303624dc447c40c983f24f22010c0210ebe1a541a2404b857e1d12010c02103920324025875f1032162442280910126066c4344021819200820e4c75f0192012c04880930042066c8958091012600840e448198122024c0e4475f8192206235fd1cd2442472a34ac0c9012200a400c809305f21afc34a875e90330244049802103361d7e88b885e8d7f0be4064804b0d7e16542c4875f10320244014801901261a5240cc84d1eb621a23afc04b0d7e163c17c80c9012200a400c8093028a066c43146bf81920be404880290032024c0a281c9833621ca064c75f0192255c064875f009616540e4883b12450d1602588c90b1e16542c488b711523d6c45e41c99032012a064c3450192445c0e786bf0391) (ReplayFast.packedGroup 6 0xd5c05d808d116d02ee0848f8d00a204047c881a7020a3e8c06e82291d8e01943cb86b325b20f147cf40a39f26077402880cd019608a4763800f045e158c8078fa10fb23e7a028c0511f3d01f60d38f9080a3003c02880c3017a028c247815880a301f47ca856b04523b1c028829906c603f2051c0bd00de028c21280bb1f41028e028807d1f2a0a641b180a2817702ec7d182291d8e4a0409383bf04c1049e028807d1f2a0a641148ec706c6216c7d482af0ad63e5c742870f24ea1d9c35983b1001239ca05ec0bd0027004c7d440bd84523b1c028807d1f2a3e3405d8fa305320d8c42d842d02720f24247849d1f4a1d6c7d340bb80a201f47ca829904523b1c1b183c5083e50ea03ec051056e08a476380bd05663ea403e8fa311723e7a03ec0bd05563e5c1598fa900a20d8c1148ec70bee08cc7c9807d017616943948fa1253210244b440bd80e202f47d192811f423e7c05e8fa300e2049c7d384330042036a093c0bd1f4601c402882291d8e008406d84351f52159c14d889d0fb102f603880510042036c05e8f9f046a049c11740bd9f3e158c20d82291d8e0f6402882351f5210e47d092fd1cc61dcc46f40bb852e2342028cf9912aa01442b58f9e80f300f403c405180a23e6c06a927280a325540288fa9004208a476382a1017a036c05d8f9f085a03f205ec2a104523b1c20d80bd1f3e03f61e58696817b08a4763810901f9014601082291d8e01441548fa301b602f421c8f9f1f424bf43b292611c1200f47c982311f2a3a1436442a585363a02114c8f904523e8c07f802100da0a947d484350826036a152cf9f04523e8c2fb82410d9a0eca114c9991f3e074614c841f078615ac46f87731cc6496411441279f5210ec7d3806b017a106c0ee81e51f263e5c14b889d0bf61c3208fc53f0abd042600792a281fb03f47c68021017a3e8c03980bb1f3e0f2c0738f9101ba042419481cf25223e9c25d849d102e1144516410986c63e6407383691f2103f60738f9106c63e6405e8fa3209e0da494840bb9d8e0d8c7cc80bd1f460aa415282a31f523e547cb85691d0a1c3c3b38f9f01760de41ba891881770f2c4ce4051820a2322009c4130ae9003e01480231f3e004c7c7800f085a10ac212841f1f523e9c7d08fa307e6104c226400f80263e3c05d8f8d122a04240118029023e3e9c0e880fd001e3ea41d6843b01b601447d1904b0e8e03fc7c88f991d8e058c244405181fa047c7d383b503a2049c7ca8f9f01763e3448a80511f22069c05140519f3e049c7ca83c10052008c0078fa9023e3e9ca0c8f9900a23b1c2b586b0801f03f408f8fa70046004c7c783af1f321d1c7d18f9f024e3e542b883b503a202ec7c68915001e069c7c8805112c90ebe7cf81271f2a15c408f8fa701fa0ed40e880bb1f1a24540118029001e069c7c880510e563b1c3b48fa281fb07440938f951f3e104c7d485711f360a9c1568f991f2e03f47428fa30e1e1d9c21441d1823e3e9c0e880bd06c63e8c38b8f9883a302ec7c68153024e3e547cf8f9b03a20a9c15682b51f323e5c7d4808d03ae4c520e8c48f03a2049c7ca8f9b1f3e15ac0938f9501763e340338915005e0ccc3ed8f9703a6379c4bd8f9304f2099c1a5924d1f31074608f8fa700263e3c0118029011e3e8421b84eb26d2036a093c1d100263e3c0938125005e36a46d38509092a0ebc7638f9f046e22e2284cfa90ae608ba1d7c3af1f3d125608f8fa7076a004c7c78f9f01763e340338915004600a47d1872b08663e4406d81a701fe3b1c0b1869f091e12547d285110a1213ac93e8fa08d3f3e7c05d8f8d122a04248128719011e0efc48c43b5804600a406e80bd01b610cc7d1411f823e3e5405d8f8d035e3e7c24e8915046e3e641b1823b04660ed47638f93007a01ec35e899120ba1d9c2b192ae876b08ec1e58ec6823f047c4a98f98875b00bc046808f075a3e5a09cc571001d047e1b180bb1f1a06bc7cf849d122a028e2b5800f9c46003c1da40139f360d2444b81391f2a02ec7c681ab1f3e24542b8842d002626947cd401380260d8c7cc92731f35004e7cf842d02723e542b880bb1f1a06ac0458067122a1b4436992610ece1a7c7cc811f01463b1c0098007076a054472f469f81763e3409c8f951f3e10b40d589150116019c36892610ae208f48ea8f92827300bc09c869f06c63e64152822e8d3f04e44ab80bb1f1a06ac0458f9f122a25347d4823b1d8e159c34f494d827200bc4a649579f3e00bc2168fa9129b0acc117413982f202ec4d489af1f4605e47cd82b112ae02ec7c681ab1f3e04240118029086a506c06d8f91129a03fc3598ec724de058c09c49af846e3e640bc8f9b0562255c05d8f8d0356022c7cf8067122a107c368872d0bf6493a4abc0bb12ae26a6a07824b0aee18dc094446d88da4c924d2c2a7055a3e647cb83630665266611d8f948e2f008c01487171f35264648a8d911f2e023482e49699bf63e724aac2371f2902ee2ba80bb112f104c7d440bb8aea02ec7cc82a71f3502ee2ba80bb1f2a07461588f9a823f0d8c2b89283112d02ee4aa80bb1f360d8c0e840bb8aea033408f8f8f122a008c01480bb035a06947d38f911f36031c02882b11f523b1c7ca8f9f0796216a4b2c3c110b63b1a4abc0230052037405e80db086a3e8a4aac42d1f3d04e609c81551f4e)))) (q (q (ReplayFast.packedGroup 6 0x17aa260c8d109812666343916a838b1a440e240a5814a3b2a4c8c1ab288525a622989658726104245fc68d234506460c8841490771d0418b460783be46d22fec17909e5129619e88ba86ab2f6445f8bf506aa411c5e04355894a2fdc2fe88bf17ea1a241aa84f7243e12fc41d89fa8bfb2ecc45f8bf50c0e2fcc32d858b17d5129625288bf17ea1a243038bf326de13645f5852d064a4db432b843f17462fdc31585830b922f8c2fe8e05057e2c82252c8bf17ea0d5427b89fb12ca191432e865b17ee2f045f5922d02a21f9483a87410f0e186c18a856b094925961aa8515117e40645fa495785de43ea494c651069a48ac34148c388a6104245fc60712ae2fca3dec43b0bd91ece09587b286ab1ef430383550d124bfc5fa47bd86aa1a245fa860711862fca33fc3931c1d0d563038bf312d20d5433f8bf709aa13641928ba30c0e2fcc45f8bb306d625945e0865115360cf459082bf0bfa17240fe8bea8bfb1a043de85fc86ab0d545d1948715350d564fd8bf70c0e2fcc494835517ea487c32d8beb12f7172473e435597e6191c1aa858f17c601dc59082bf099e3ec24bcc65b243d25a65fa8957a5fe230e1aa858f1eb62f8a33fc43f0a4a27ec3038bf30cfe2f0426a84d325f62fd233fca9b087e14ac0d881c3174619fc5fa863f1186255c59049658b222f8a4abc60717e610fc29581c317462fdc32881b116521d445e691d10ce23634340836b17d6170c0c5865b1f7a13ba461d1dd117f19c45e6467f96fa473a303c6070cfe25945fa467f88b219fc34689571766468c25f895503622fac26a8bc113f622fc5d191df153522fe1d18655117d1e2e25181750dd21e2a45fc15122921d541a746078cfe1a3422c88bf1186181c8fb85e11cee2a6a4b2c9571766198454d8d1b0b262f8a4abc45f0cfe1a3445f88c31b12181c8fb8bcd0ce214ac08080db087213c4276862506ce3ce433e49558d1a46b233fc4590d1a181c33f8bf509ee170c4aa84bf0a462fda4aac68d117e230c4aa467fa08e2f045fb86510d1a255c288860f056e181c2e184f70cfe2f3454d87eb0ce20dac19b8757245d255e34688bf118611644aac8c90a59254e1cd8059082925364a68d650b9e35aa4a6c5c70b9235822e2cd691ade17146b64121824213c2283c5070806036a491d1b50519246629f931d1a352456200945f08f6050402e805522d1243e2df85b911f30abc2f748df8d223eda468c4cb099e130c51648c9a8d2183a3bec05d07351c36386877d1f5922e608081ce916f12e408b93909153054418d489d8446483244bc2ed05fd0ac6158822e90bf48a418b47db85de4b7a3ecc66d14091e5e297861121ca16ea3b9c0a70c6e3d723b4c17912c11d9e88c92308ecb215c3d6442d80d610b23adc2d30d1e00da38cc4cf14650a062c8858f19bd076e0d381b8823f1a1c0ed40a38a7e029c08f916903be015c14080a28e2f0e4c2b0470f80ba3f7c1cd470d81321df4832826f20f91b2600e802f02811aa606681c68d4f00bc0198eab07351a9609e813b08f91a7e02e859e82374dbc32d863f109a0134027823b064648442be811b0c6214f42cf84188d2f01642cf45e98b8e4d2a2eecee71dd209a477145ab833e01540ce45a5849a4c1a08ec11d1f7115d62d590f3065515c634684888a13190c9dd93130c79138e2df840d0521003e00785e90962164c2c68d4c896317a46ac85510bd24e1a255c03304ba098c15783d6892b1534053442d895610b435344898cde19f2214d41f258a3a2c1c793228837450c9138f8888271a3c87843f38bbe17721e4c33927760c3a1e0c5470aed0ed616c930a876704d454e43b1826a2a4a1d3c4cf074d0ebe04b8071056643da1d6c097086e036a1d3c4c519d50de6229841886c74d7452f435597d616245f94333853a0cca152c17909e60fbc88d42618ce208a211acdad05f508a6321941c83cb03b492541dd8632124c91641398d4a05ea093c78f2565042698784ee820f0bbc0a884c921a103f60da81b3085e4d6206ed2310fae474c3ab85c322c20d3205ec65f0c5a02f475640c38a663a5205ed2dd0a1902ee175921b0f9e473a053c4010b7d028e05a80cd01f2483c12f407d81f202d203bc215259d019619b8e9080a303b41524037866e0dc2009c2a90c060b9a007c4b112f2138c66d4005851217bc21c85be80073e6c0078f95046e003c7ca81091f1a08a476388a91f22058c00180c500a203747cc810705360a5c7d48f971f3e364400285631f423764130400f921e000e0018f9f085a004a001cf9b02123e3402880cd04523b1c00181631c023e42001c1091f1a00dc03e8051006e04247c681ab1f1e3e6c0018f9500ee02ec7cc80dd019a08a4763800f00ca3e5c1d3892280cb05fc0df897a806f3e6c0018f9500ee02ec7cc805101ba08a476380651cbe00dc01f803d01463e7203bc051019a003c6d48da7011a022c7cb8f8f03ca05fc6f38355014d000e7cd82291d8e04247c6800302c63e441ac80fc80073e6c0848f8d04523b1c093834b00061ae41ac86fb1f22069c42f400380a203741148ec700ee030c00180bc824f3e6c07ec59b00a1030e02881091f1a069c7c8904b01ba08a476392d907823e7a05ec0bd1f3204247c6805101ba08a476380650f2e3a0472f86a90d66496400392d91a460e8c7cf40bd9f36) (ReplayFast.packedGroup 6 0x207c4c5897f068e25ec48b87f0918b3b2c1a8832301aa0d1c2b180d70bde202c2c189b7118a193c175829f0ad23b52765c0d50ac6035c2f7807100de01b476589171dc60c740b7856b1dfd3b2e2c1882a922f05940b18eca86a307241a88985008224cc48b89b11da73b7c0de49178ac6245a0e4c06d1da60722771c07100de41e42b590a683930d4402080d52076204c19189351c260d1c0e4892f0d0e47944d1891d03e23a020e4c9350ac6035c06a80710be607242f7913b1dab15ac8ca43518b0a0d442c48ed486a30d444098edf10350d46324880b0082133c33281bd0d1a3b7c22c88bf0a5a13dc0d8835112693b7e03693849dab0104036892f12fe3b4e1c983e89d9f4fd48e54ecb80e201b47978f4886a31f343eb91d10eae0d4415b91629d8f0cf41454ceb8d1a4c2a4b8c73325be120c911492b85d61e8248bc58f1223160c4cd490d856e241619e8fb284fb09f417348fb8d1a08a2450c4d90379072603885c30b92171c49381c912551dbe06b80d500e2196c3b74321a6760c82405c80b122d211e94486371d59202e0de88471016228448886470cca1f348e88589120a25c434048a18be6404406b80d500e24dbc26c89050bde17248df856b2299211e25f901100da114c675480b921a211c0de8ec71222191c76588fb1142132440548a19d9623ec76389110cca1f3c3bd901108be01b4405846b1d9e228409a8ed187ce0e1c2464ecf804e3b36321833b1fb13b2e808806d08be134c6754ec7a022117c03684d919d53a460df93a49d13170c20d4e8182a2393273bc2ed0e664b0c731d2df03e214bc2ae4e5f8bea17ec8c14e539c060a2a728cc510b22306a662ccc51aaa40fc6b545258cee1492723c68f0c110e9e39e942a86c70e9c1b14e3d8ce218f471bc47b08f200d25fac6890a022fd2711c53f053b35dc487425188ca18320ebc1d7053a094270cc5f50bee3d7a707c54d04b216ea700cd910b7537ee78c8d3e9bdf47d452447ef812a1fba42dc0df10b5379e0a88a9087670ecc4e94da788f605021e9c3d3000536168e285f72301348e6b48d6f0b063572661cb791702160c5b94beb8a0613c24c8c38d279917164a685c489271a3422c860f082a03dc3e044918922124c847485f8c5e18e42bc47c1882a09ec20840a3867a028c57b84592162028e19e8b0d01462b4c3e0859115fd1f0619e8b0d01462b4c586858b10bd028e19e814715ba11ac19c8a9f15620bb457b8aeb17d6330c57f83931eb626444b480a3160a1f041f78d851615330e19c833d028e2b745588beb08a611ac54f82ed17c6275426281830e621ce4350877f0a6612347fe8b0a97d719445884991867a3d6c58283930a6a2c2c0518aea90bf01dc58246df84b207ba1d8c4011be90a7e42f834e82ff4cfc4fa4147828e05fc19e8ae0828f0ec42438146852b19e40aac5250a5a13dc6f341479a46330c17783b1208e05fc2478339028e2f4417e87310e66474439e92930ea6472c95987ff1a5649547c4922d279e0d34217829f02ca4f2a0a3cd23198605fc33c83b1097e411c0a3848f067a0ce413381551bde2a846fd8ce925660a540d88da7216613dc0a584ba852b008432682ef097e123c294852d09ee114491e8da7248e41d414a80ed02ca264436f8beb1c0137ee33c87530fc60d3c2a1923c9bdf099c24783b11a46330c0aa83391bde16542c4858f176201dc5d74def84ce123c1d88d23198605546f7864d05de19e425f83391bf613442c98e011c1e48f427b852903620d3c85987530eaa33a43a086dd062d383e5f4807717e1380617787e30fca33a43a083170dba0c626fdc267091e0ec46918cc302aa0cf419c8a8e9bdf0ce433c85850b1a2ed45d78923842a0b642b08609041e3954307840f1245055632682ef217a0bf439887330e7a4a4c3a9931925660d3c1a682991ba204440b280ed02aa1b7436f8beb8b1238620a3c3b1067a0ce419a867906862fac0118017028e01bc03692050cda37644094de783624ada6ecceeb02ce3fba6d6c1651dbd36a633c860e9b4f49541a7875123a248f45e84d778bce37d2691c33502fe0cf455b4ceb87d64042661c17f067a2a9a5fbc209042600d21d8c17f067a0ce41d88a9297eb44fc0e3852897e72bfc2c88b0c876305fc19e833915da27241d8904715d5150e0d8854287632a9c32383b1247505fe0bf8beb86720cd41934be3a8e627522acc487030505fe32e8473067a0ce419a867917c6487c823817f15522a5455c8af915e638dc0c187370e621ccc3d791d125261d4c4ae834d02f20adc86184ef07de13dc975868525a62bd20bfc4d5231e19742399415067a19ec33a8ead1eba100427b855902fe0c8431e801b0a7e167c8b4920f050602ac2de83f308cd2f8e33c866c96fb2df491844b58a0212d25ecc501117d2f362e188eb856e182225ac473112223ac25a4bc183e24a525d9c17f27ed12b625688eb11211b76959832b13221b747424ba38c7218bc31a863b03d6380c8da857896b3108c0794b29835a05ea590c3371de11096212927892130f644844a9b8d22521a1e0c65f0781004e0828012945b19bca1949fb81be501a4f1c2dd184926e601c9446935f197c99749a9887235da2f5c6610bd5269619d93be8fc301cc3f0499d8cea4a92468c67927f503a60748e0882c3058479645eb8c8e)) (q (ReplayFast.packedGroup 6 0x32c19080d709a6206a065c32101ae06f426981c902e224fc079812f0196058c06a806d068215ac7b2417182a2032a099d2750d6639ca097c06301ae12fc826880a81e706f406580630642072406b807109a603cc948851108be04bc0b190d302e24362097c07100da3d0c7a5849d026503ce06b80cb0642134c03181c900e201b407981b102c63d0c09784f7093a3bdc099c93f0b122512097c06d00e2032c079816302ba3b9492b8f3d00e201b401380d71e96144c33e40f381ae032c09781d9008201c4011813302e205d40af80f321ae400471a878d219903ce03885152296407c0c980f31f9105d6038806d1e3a14547a5417181ae032c19084d300c6072425f849d127e192433287cd0e7a50ac46a413380e201b48a08f4321a6057c80d81931f8a03ce01c80f2825f01c4036812f0266107c2108f43228a058c28a90d2826701c40368f472282058c21590d70a2a452a097c07125221444097816321a610ac86c412f80e201b47a5842b1e85032e06b807100de032c83981bd025e10ac20f907b0a2241da097c07100de01b40658eff0082202c09981b500460c840de81691fd238d4831803d00f61af43bb8063025e114c83b8589088d04ce03180d7097e04bc32486650faa1ab4038806f00da032c77f9073008241440b89291007613fc83b412f8392032c031832101ae12fc0de84d3127e1f243e6873d0629032e03183210392035c25f812f019606f4269893f0f92192c23587cd0f06188421584a0819706f409780cb0266072440580630642035c25f804109a624fc3e4864b0f9a1e0c31086b11f6104ce40580630642072406b84bf008206d40d981bd08da134c14c893f0d561f22065c12f00c60c840e480d7097e01bc0368f09019606f4269893f0f92192c23587d70f9a1ba43c18173094204ac21581328197018c19081c901ae12fc065806f00da05d477d86e9039e1f5c26987c9127d04ce037806d1aea3c2409781d90082202c01380d5019600940d881b503662164199829905423c047828f031e2621ec300827d034504be037806d025e15ac784412f901604bc0da806f004605a4099803d0ad63fc471a90688267010403d86b50dfe018c0378023002e16142b58ff1028a0be471a906903a6080a097c06301ae12fc32486650faa1ab402080cb00de05c40ba803b0ad6415c3f081ce80c7035c0e4832109221954418880b019601c40368351026604bc3b78063039e0bc40af8f270ad63c72178c07100de0d1a031c80b01ae0c840e484910caa20c41a88133025e1dbc32b87f3008201c4037806d00c6134c4a3846b02a21de483990511dfe0ea4948907701d6135c29c82f112491de606b81c90642124432a883106a2134c4a3815108d6202c099812f0ede195c25f804100de1de482b878b0fc34a4428a90a528fe42a23bcc0d703920c842b584908edf1fcc038806f00da018c0b4815d036a06cc7848eff037a089411384d311b6251a32ac3211142035a248c8a113350d4619080d711420c8406b8831037a134c4a38151064206f4229832101ae0d440de84d3128e11ac32a81b1097e12443bc91d10f06128427b8ef7136236344dd44918642035c269894708d612fc0368ed086a30c8406b84bf00da06f426984d91062251c2358351252205440b886e30ef63b421a8c32101ae06f426c84d3128e20c4038806f0921076619080d706a20c8406b81d9114221da0ecc7f7109e072443280cb038e01c403791cf0f9a1dbc0ec84908edf213c3fb91cf0f9e1dec06b866109be11ac19084bf00da0eae246838708a60f9a0ecc7f7101606cc0da846b0caa1fb4038806f00da018c099812f02d205747848eff07560ea40ec822724c912460a88347a0a215ac82b432190960c84191864301ae0cec1a380271fb213921a3c0d7008207244938321064624cc25f91cd0f9a47444978d8d12690c860e48041124e035c1938e13102601040378023002e19a40a282eb26aa04d4398873d12420d1c0a8891d208e11cc19043478cae01bc909831a839301c40e4857b0b860d1c81d83231c2601044058813126a0d7617586531f121f8c3f28e7d0e661d043928318868f01c40e4857b0b86035c1a388a11062251c4dd8f890fca1d0487d82ef11e10d1e1a880d68393072406b84bf008201c42bd85c3068e3e0c76c84f70a4624d41a8c4d303790d1e038857b0b86474c4a4432989ee148a0e4c0710af6170c06b84bf10161f243eb87570f9a1e0c39e864b0ac6010406a806f00da474c41b834702a243ec7828315211e186c250842b0d620d3206bc351039201c42bd804101ae0354065806f00da0d743b7865f068e1f844998831128e0fac0a890951e0a12440b79097065241523f0c76f01aa01c42bd80d706ba0c9c32f85ed0fc226dc4158945099223123f0c65f0fc2130c26788168fc323142c7898b0b9b086472a41c983920d444ca806d0082245c4d080d501ae17bc411807100de0d1c43291a5227242548c98f6b0b9a058c3f0885b21d2064c7eb49179046133c262899b037a411c49f4351839201041a889171da624d248bc1c9008206f476f903b1026249c26788c580e215ec3f8c5c323a50d460208d991da6249a0e4c0d506a20724343921f068e1974020807100de06f476f8813123a0544838856b211d07260e485631016035c06a85ef118a) (q (ReplayFast.packedGroup 6 0x4caa48bc2d91b1124461a08fd2921b020c06d48f1975a164c5ea48ef9772164c5f448e794d6164c51e48db856e115430548d58e520b0a469c58f15e9232615480da825f04bc55548c597d229ac0978c40915719e429546cb8d964b0a452ca59025e30b2450c3ab07cd21ee91887d70eae474c2fb834c90ef11f43bc472b89ee515a23ac4750e55216608c8140909f084448247ed83e224320dec0f315a603cc65f8831037a03cc664884f18360c7c5db885916921fb48af81790e624fdc39e8cad12ae28ea42cc1c323fa0d2415a9428909f03cc65b483181e632fc19380f315a6190c0de80f3067620ac65b481f8bb63fca37fc68d08b244020a6c2e1261503ce079814d099e17fa0a6c6ff029a03cc0de92310f9e2a948e985c3285233a454092b3239609340bc8247159e1dcc56346dd8d1a14a20a6c0f3037a05345648aa5097e2b2c55984cf09861b740d891768dbb0bbc326834f21660a7c3a9858519d21b7237fc0f315a905360798ad5154a053455944658446170c52440f381e621cc0798cc10dfe1f7c27b881f08ca32c240fca31020e328a37fc0f31825119642c889081e703cc0de876b103e070c3478831097e130454d852d0a0a119437f82d3018e182241bc24713c520c60e18830903f307451e82ef063e2ee405d8135195e32e417e93f70e6205e447740f3837a20dc42780f318b621cc0a6c2ef239a1f7c8e98b7d21ba207c3e7842f0352041c0a68ce90f1e0cb2079c84f037a03cc41b481f85de47343ef91d316fa43743e787d7085e33a43ab91cb065a0d3414b881e824f1ccc8af40f385de21dc50c84cf020e47343ef91d321ba03cc3e7842f029a33a40934877909612fc26784c117b228ba418c8310fbd2196267810710b71f7c8e98b7d036b06a421785d3036a4d5a427c1bd106e213c609485989ca310c25d484f97fe212c2678a04909741343ef81b1106120de60e8837198120f619e86f0906f20dc5dc864d147a04be267812e906f1a3465c8671216d20c627b8954905719c47ec4825849a1f9a40fc0ed0f7517a612685e88f971a440e18036837b1f2c0de8cdf1992336c60d8653104a1d3440f48258fd61a046c688670b8633441d88cd6903f194c95991cb02f2091c65f93f70ee632b466b846b10ce14cc3ed87e28503151405341bd837a51bc140881f001d0cce177864723a6473482687cf0f9a1f5c3ef81a919d21cf43ab842f23960c5c1a680ed0665208e3f18866903f194c17785630cca43743ef87cf0f9a33a439e92b306560c5c0888e850e0e49c459447cb8f9651bc65b48078b8637ba3e5c281037a201c65b848f24621f7c8e987cf085e33a417790d125661f2c088878e8503332c1408cdc903717942f380da900f13040de82ef196e201c2c78cb2902f17ec8cf481383d6098a405c3ef09e5201e66d8cab208228e2402c2c905ae036a3fbc0cf038d1fb660d87ed25291fce3ad81748fdf450c91181f102561fba065c65901951fbe4a891ab12091fb63f68bb682eb0cf40ba41bd837a306a3f6c1f916911f86364830e8c430b7c31047c995a6130c56247bf88b21e3645f87470a591e2e23483ef0bf9005e00b87ee8ef3005c71e476f802e38da3adc01717ed141e00b85068e8f005c4644407802e101a1e4c01707910eb600b83ac8d4f005c353411d802e047223ec01708f91cae00b93668d4b005c3524509802e142237fc0170eb50fce00b83f28703005c1c046b1802e426234dc017230d0b6e00b82da8cab005c978464b802e3a2a324c01728d5188600b869a8a73005ca2444ff802e514a26bc0171fb5124600b941a8853005c214446d802e269222bc017201d114600b93ba889b005c22643ab802e115a1d4c01726bd0e3e00b8eaa86b7005c1c74351802e4ca21a3c017264d0d0600b8e6c8643005c39540c7802e031a178c0170e8d0b4e00b82d281b7005c06d4287802e114201ac01700690a16126857484fb0d3412382b7072d094e39f90fa84073fdc60d41d9866e504a0e7c2d5120907262998cd4837b30542c78c1882eb02cc148417181660682037d3dd01ee0b9a036c4010241018e00b8e3725e600d2020c01704a5009e0c98142804b005c09e93bc80471a34920401780c60c94031802506d20d5c00b8023063e05140368027050a01041a58e1b1b9e0d6c6c3404180de37b2012c1bd0082114c0b8802480e31a3c3074025804a0104038864d02ea1f343c1905f100a06f403186910c9a12fc26988ab08d6054441e9373094101c6020802500e201b482f84bf11cd05d603692870cc900960ba8025130905d6020806d1c7d0096020817100e201b4012855102ea26c4488942707ce0914a128877276e26a41cb417580c601b401283e7050e104ca124171863e018a020d03b00c6010418f8813114a133c32681352476234a097c135247503ce0a790dc81af058c0ae8d728197054417592e680c7032c031880681ab07c472a40638196035440280f3102e11ac03180d7097e072441186490cca1f3c39992c305da07c496f85350a62209472a881e81ab032c079881708d604bc03180d7097e202c0e488230c9219943eb87570f9a1cf43e78ce90082035403682f9100e0d04a1587db25660d3c2b787bf1ec904be06580f3102e018c06b84bf0392208c32486650f9e1dec330832100da11ac1d584de81e7) (ReplayFast.packedGroup 6 0x2ec2c985950b1a1c8c1018d4d1abe264c3208e05099618c469c8b0313c6324c36e8d66840703cc1da855904051aae10a89048ab3198468d80bb1289080e05d858d15e103ce05d82030d5603cc25f8559125e2aca2acc0bb1292229442d858917ee156466a485b999a15645a140f38d5603cc1aa8b1518762e22079c6ab01e602ec326885b258e120c2c48e950a6a3352079c0f30d56239a4adc0bb124b2b342c48ad0914b304c2c48c1681e71aac326866101e62a9496386650f9e120c73b485b999a2d0c61d8c168d57132c355858d01760d5458f8c3b171d1aae2c6859501761aac42d8c1316ee30ec6af485b8cc2346c427c58d0b2602ec5b68d4b187630e2355c58d0b2a02ec58180bb0b1a164c452884f15f5080e33086ab10b62d0498b82031976156612691cb0e920b942ac485b8d562eb4355866101e63b2484181f10aba14bc42d48e78cc2346c07946ab899602ec35589450b1a165405d8d390cc2346a355c58d01762f5c05d86ab0b1a165469c884f114b193484186650f9e1f5c5438aad157633a43ab8ece909f420c0f893088d5716342c98afa892f435498c4391966a322c76e8c048437125c3f1414d8d1e05320dac6470d0102ee05d8077036a02ec10c884e836b06d4452821b0d56198c1c88355162a2e5c5da82bf17721f261a6922b10cd0e463558663017606d4452821b0f92121c473892505d60bf4398873323a21d4c1c892f5168a219c5a543918a7a00849fc8c59072214044ad49258cc232ec9d98b41057e1c0c10148e7899e28e2355c1b5114a086c4af8b15172e2ed415f86ab23991f2633088e7097e2b2456384b50f91239e4738a8e843725f405d81b50b2a249429e802122da1f348e88bcf07224b3c10d93a309ee48b45fd497d8996257e47380ba92b74b3c9d1821a924b2a7426588e691e3050c00148e7a23e420a452c8a5017614f447388f1126643b496748f1899612fc398929311e21a4490e81c30c82156c207899d13c523c63308cbb16823b7410148efa43a103ca0248e7914a133c33085fe914b213c0da80bb0c8222942f188e7175619c44f192f891cf07c484145e383e2178a452c1b50b2a213c0f880bb0c8222948418bcf0ce2278c5ed48a5836a16540f890831539213e96780ba836b02ec03b81b48e171cc439e920c836b02ec42281b48bc7420c54741b58176198468d81b50d1a178c2658ac88bc702ec0da868d0cc2346c96781f121062a520dac6610176346c0da833f06864b3c8b3870b0bc2178a385c609046308c42bd45e3a8b23a4a242c2b70827170c9f441b58d1e3fcc2f185e115a902ee0da8661082606f466285930b2a132c6ad8cf1130225f424282670176323436ed1d3196e1f7a05dc31f17ca02ec53344858cc2104c0de859309962dc2209c1b50cc2104c25f892f2619104e0da86dd0e16104c16c8485109e2c02209c1b50dba1c2c20982670be6193416c86650f9a474445291d3245a170c304868d1a5e257c4ad8cb6914b33ac63e441388260c7c24240c388d6030a38cd1d30dff170c49346dd8e1606d42b187190cc2138424786ff114a1f7c27b8333209a06c436e8c2c914b24940838c048e330c7c33083270e160b84347864d0e324c2c4784719a6162292242ccf511de02ec47341b58e3206d42428147183a08443858ccb0b2a2cb46ad4c1d8cc206f438581b50b2a30746594cb78ba62482659c563187a0c7c1998c8c983b06d4242814704222cb616c8869052601344cace03048924868e687d70eae474c217904d069a06a40f241b5836a23bc47388e18c9a22ce175912488270084a1484130bc6265424891fc90b7120c74a4485890a239c267870b091f2dd46ab8c3b1881121638c8485091e1c2c2b1831f0dff2dc45968c1d1166216c76e8ce90dfd216e602892111c6238442d4b718cc203cc2ca8cc516e230f461dd1cd24423b72596cb3506662cb260ecc8b066630ea459cc7d066630b2242c1b511de121447387f1826a3b22242c6630996332c66c848516951c6638584cb0e311c2e3308593037906d633081bd091e158c2c984cb24621fc43e691d10e1627dc1aa88b511662e7c8e9904d036a48b2385c48f0c8e0bac91c92310f9a1cf43e7873323a61f7c09a870a8fe3164c2ca86470fe22f9460e8a668fe31fc47f94cb18cc203ca62dc0ed26ad1c2e841931905d6488c8ea90dd0e1606bc8ff93d2983b0bac8914c13988a163460c4bff8a820e425fbc58d0b122d1a5bec0cf05cd2b56010840715a90e461c8855a96534eb40a04ad588ba183a567d4750b1251c2565d1d317f52ace559858926012ace5da858d17d92aae3488df6950304d4524c4cf1e1928c6229824107cd278e34891d893774b3c10dd2c5043600d24dbce2b2742157a4d8d3470ac1269626983ea93430d9c295499b816a30249f549958d1e0d5c96991d2927313dc49c438f804215841c8838e88bb117422780da876b1a341da4767a4621f5c3ab87cf19d21d9c9f8834c931716345d749858986519a4bfc4cf0986290a4a4c4bf125d251e346892708b2428424949458b2634b246dc64723a619942e187d70eae236c1a641ed83da16f249fd17903f21b1a34bc4110d2e105249ac68d27360d3a497c021125d24ce26784cb13e124be34687be924f1a348bd49259442164c50c4921940a164c506491d80be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1442c480fd159e1c5c0f8908317ad03f605d8f5b017622cc2478021072619fc4b4855b085218dc315854101fa134c49790e081fb22cc247864101760e4c2ad863113c61c5c0f8864d00a216244bf908306aa2c7c5d0937917e10146028805701fa014402b8a5d043e014402b9471239a1f3c3d588c5063e34fc4b58c831a8e219461940fd86b62972028c663043e015c02880fd0d82197c0358a5281fb03f401080bb00ae198c02884d3043e238438c84530cbe4e0c851932d071a2f3c497803481fb008405d80570cc60144269821f01fa29cc3608a7b0cbe229499685c3124a3e2410887e313d233a476e8a1281fb008405d866300a2134c18f821f08a603f432f89a5265a090449240fd80ae133c8e687cf0f56231442d80fd0b0a357c4c98d6710ca311207ecd531a9a356c2e791d28187197c035c5011269014610f805711b601440358a7314ce291c06189fc80d7014402b88db239a23843e68bc30e7a255c5c8405180ae236c326821f00a229cc5338a470a6611ac8e687cf0fb6284a028c0bb08a6015c46d8663004247343e7877b0f5601441089285276e05d41c38395071a0fbc12383c90256123430b846b0b5e33f2028c057043e236c8e687cd23a20c7c32687d70eae1f3c3d588c500a22d3c6828c6f12860d3c1a6923d01fa1a02028c057239a1f3c3d588c50fae1d5c3e687830e7a474405d83b708d6054425184a112ae10ac0358c5318160d34340904d09f60c543db8050918b269c7188980843f015c46294710cc602ec10f871703e224fc84189fc927f015c1adc8e117b5087e05d802106b6080e10f8202925f05f49fb48c5916619841938663155602ea1adc63905e60bd41ad933c916702ec437c2190e2d216e646858519251b76678858519ed1b06a478a668cc7015c459805715ea1b04348848f16122ba48e682610f9e2a2467486628d83015c326885b116619943e78ce90d82099c02b8b0910e221bc36e8b0e9167133c4e9485b80ae2afa360c05716122a24331cedd155d123e24786c10cc6162454c46c181763d6c24786630b1e2a5a331c48f00ae2a72282c8b30b125172247c0bb091e14142c4858f15f6193438b81f1031e29244e7450580ae193405d88b30e2e07c41d98a4913a5123e2478f5b0175123e360858f22f23b24360858f22f2123c42d80bb004212fc331898507ca269432f838d00a6020c996803508ee3dfc27b850501b608b42bd85c32446231494687308d83015c32686c0922311cc2808f7e91b7130c2678a4691672c0c2c28afc90b702ec229848f80ae02ec42d8af51eb6123a42dcaf50b122bc238cd38d17c91b0645989d2891f163c577446d8c5a18dc98140e9808e03a2147c4350bd9015e02b80bb08da0a3c22a93b705b20e5c30592bb0d810a3e05d846d00ae1154059833d05b20a3c305446d80ae0b6405d84550c16522433c893f10d208443f091b48723474c57c43299ca60912147c2d905260a3c104940284070084194405781760e4402b820308aa1c5c1c9896503e20fbc10c846d097e0f92236c64d0cca1f3c3d5908327c5015e1c882030176015c22f868d004647ac21c89688653086423640578722015c05d845507260f9498e85410c5611544b283930cc212fc26f89b12576182c98885c3065224d21c8c2030722216c1018391091e16145bd8d63187631221c8c39112921c641c8c203017651e4497845524621f5c3ab87cf19d2474c2e1860b056e236c1a6839091b7080c05d858511b631fa42dc85b0b0a24362678a6a90b7133c53840578406251c02b40f3a5d2106202bc0bb0406015c42d84bf121a03ca42dc2030176216c02b8b070b0a34d2486c58515e1216e05d8455125e216a02bc4550e2e0e4c02b841890b7037455c405780ae266a2f0c4cf14b1019632080648407080c05d80210bc212fc42d845f1221216e2f082030176198449f845510b5213e6398c0f12ae28aa2f0c0bb0bc21a340108927109e43fa2f0c2030176198449f890d1a261154a08895b09be178433084df2555256e010865f231e4cb406d923f015202941c693e50069243649f8203017619848e985c3114a137c4ad45e18bc21154a088021121a0faa4adc455255524fe330892f064d24d623993a325c124be9b080ba9223504448885e12555249619d88e7061e04f408e88b691cf18ec17a9390914b197c996857b04660cec01083c104960094187485b8676008425f836307ca0fac32f8053071a4cb4228802526b5080e05d80210406249c6c4884f8bc2101a101caf904062ae457080bb08aa5044330802101ba12fc1b183eb231e2432101c31f0405132660f84c914151f8617987e0840702ec7ad82028f93117c49a420384061f24550871915291f263e49082840712fc26782028f93193449f92c6840724bc4e540f3925e2bba05dc0bb040603cc330800f0432213c101895b0176080c0798661001e08643e4884f80420e662b0839908d91f262ca82030b1a02ec58142038406239c05d80f30ab2251c564820381e602ec2ac82030cc2346c42784bf125e25122acc33910d2084416c8d910526013412242038b1a02ec57880bb128d03ce05d866101e6080c2ac81bd042a249448282b705aa1f242c48cd518be337479291f28f9302ec3268ccf199a31743e48cd28ab3080c47380f3076a2b24101c0f304ce) (ReplayFast.packedGroup 6 0x13d2181c14900620c7c1a1832319962b4c3ae86430772138432f8405198a1bb43ee824d15d611cc25683031026408a202c57f14fa194c4de43b9863e0c8c56983430bfe2bf2181c75d10261f741268cc082930c7c1918ccb0a8a0524148840f081216fc123830304220ce414982b715621d1456043038a8a0974609802a85230c7c1a183231996324c56941498a8a0c7c1918ccb15a60d0c1dc863b0c5e0bcc17a8303060a2b3c37b8c9305221144202814915fd0a4600f805912a60a4414982370b2d2b3e12e840115d50ee63218323063e332c56980cf06a60ee427041498b22349a018c32319960c7c0678ad3068600c4567814927ee2baa665c323037a332c666c5950b26272a665c323037a014406789970b2a164c68a4acf89c213045674013848a004c2bd4cc980fe1382659d02d1ec605a48714aab955635625d9c36f15d50ee61a188310eba197c1dc859f00362ecc5754b09961229e25fac15119fd15fe53a8a790b8e29f2067c323063e2fd4659804d019e0cec7e681a2819f0d0c026804f109a0214067857f19771a4c85b4cb3863e0c8c4188aef197632ca660d07f02be3d4265dc5950b2634c265bc33b155a01649214cb38b2235125fac323063e1a4c321883119660cec244805117e932ce43984e5106214741a181cb159e3dac874803102d240d2306c3f30c19324e6498f6307964612649c3d5077a3d92641c0530109314e02986cd246a0212624d19b0829310604183e10d9a071c29640958a9a025261dc051170a01446b68edd18a930e61f1841885cf4f741734c1d88ae105244dc05101a2034c44d4c1789822bf2609c5451aee42442df4c0f96162ac49fe8a8a980b30fc1268b72951345a4570499ba102105a04ac04103c602544cd49cf834e377a461ca291676273c63843ff871a0ffc46149bd94ea28545348a7d104a27aa4dac57b1d2e2df24d6c8db0b1e261244dc5ed113523d60168a88913702541a189ad113623d44de896313692fde8ca83cb1edd2a966fd8f19154a350a428c21110a12fd66a285911a65081e2b48567226507fe0ff8007040d2eb68c983c3233d2a3e2a584ab89562a3a5d1c0cd019e17ba0f1c289008216cc06881e2870b151c1c24b7d85520b9a41dc6530d0220ec3f24b77a22615548c54b718bb6008a5a7cd591aba36346a74b4580a217147c48d6884bb16fc12e85b896832c44586865310ce2c2a550caa11a4510f61fd843c965b160c53c4b298d261222581c48900a11476581851c961305446814b038b2a164c5334afda33e3dac1e2919295f703645be4aad88a212ac5564ad5a7e6176c9f64acfa3163dac1df9192959b437c87585f921cd2afe86f85fb21cd2ace349867c955b18e45478450955735742e38d54954b172469b4aa19b7616242c78d50952f206c2bd4405880a52620f1c54b1336078c2f74a8f87fe16fa544c11d0a72197c23a83c180d60f02450c38d11412a1e1d583ea94bb014457b47dd96e616445c046ed9ca230fa362c24d156115fea2c8418879f1f2c37692a1253d0eee3ee83bb0afd0ee636283b9077e0f3c8c846c5a3123d8c1e291848bff13342ff44758cde1514102407f8cbe01fa102cf0b08ea00d20c2c5010a55010e021826f030a1b141024a498152119a4e7c1510e19272e61e8d5b14ce041c67843b99eca0ee47b4451d94f2164453444e98a3a13a24d8c4e106a503860708f430ace3d324d3c4570b7d26963478488800b00142dd425d855e09724cdc5bb0b7a025c020499380ba2ca2070c56901c125fe0288b0a8a3b14747928cdc806301743be8031028113a62748cd892fb19c4749496b920a05d4151942292cb0ff40be803492bf24141cb9285276e077c35893a32011256e0f8827482a7054c18c460d880e18324a4c68d124523ee33888fa9287091c8e5493fa50a115c9db45598cfe156249bc725279d24d631788e6924b24942514399926e0e62497d1b3151d24969c7848c84a31a341284911866a3a42353c4d517e9189e3138ba2805700ac35348df8cde237a462c45908311b5e33a82930dae0a420eec65103b9044e089927e8987130ca1646c380721b0a459c65922911e3e0d6878e8d4f0074353464989a61922452c97f289d135e01084d690cb130c2678a06815702ac6f54385a7c20e12132c29304ca0a42428c175120a099616482648f6f46d42bd478d9c061c6611b87128cc7116488b878c8c671d1c45f45af815e01822a0c6430d3e46bc2cf4509871a0e5428444a18996130c657448f897e14b41b1442996aa34341268c2286b721441f3421f9cbe361207ecc450b0a30f2061d3af10cd01ae11680578f7a4b82028c0fd00a2163c10f85e1043e01ac24780fd00a216242c78057130a0d6c0618540843f01ac028858f01fa087c2148a64843f014407e858f11c20d5410f8be886b752344708a6280d703f4028858f00d6178403580fd00a2163c697821f1a6902ee2a3838d08f25132035c35b017603f4028858f130a197c250806b0a83133c52744a1899e273205dc35b00a203f42c7831f0176322c43d8d568177163c05d8429843e29aa05dc58f0c9a19943e6873d23a2219c05d8d19085233d4215c4d3122110a64ab8c4086b7014407e85890b1e0d6c1e4c4cf14c50d6e02880fd0c6616242c78d51043f171c8e940fd81763d6c45980bb00ae)) (q (ReplayFast.packedGroup 6 0x8dc11d805106861d74111889b0292158c3218a5d16222c345a086530fc61f943cd87ab0e822bac229805d019e0f9c1c383950ede15cc58585330b8e41ac2d4903922ea46540748f6e819f0ba418b405d80a22c445868b410fc61eac575845307ce017458588591b4e171c40593888027004c0148031019e39e41f08c388283134c57b40cf863e26d41224013863e0c8c01480510686004c1838627126a13d411b80ce80270c7c191802900a2226c1a18149006205041858013046e08ec116842702ce033e0679393272e01fc15f84872051059e32f804907d60fa46218409051e430c94d8433050e142a067d3c71515004e33c856302ce004c73c80cf06c631041bc40cf80a2197c2be8f7709ee2c2c5458ab1049a033a009c01307d5059e33c805106860edc5bb816704861b346209173233e17ec6a24167848a4f7c0b380592595050618f83230052014444d834300620c3c0e6822b046e08ec21382e70d6e050412d42e78cbe22dc1f4805d023905069c98141272d0736187831f00520c8c01881cd04860b9a179cb77212a45cc366881716110b9e73c805106861b241cf82630092230c12d9393028301fc15f814084b74f1c5a89094839b0c3c18f832300520d0c0188563076e091415b92d127be4b2402481670283014457b9397069a2bac3a9875108a633a48e890a3187648b4395814082cf44e47b58fd722b226e45ad8e84829301445558d5916e6357464792371f11033e5858b0d162214cc92e406180c205bc0b28f0480c33c8c0b390548093312c25d92cd215610ec236402980620c7c01480610676409c0248211061e0d0c31d862f239208442a2890502ea02cc28482370b2e105a052cabf019e0732024c0610646190c052820b060a00a419d9027042e11d40a484df097e08f412085450cde00c41db831f0956097422984890752100429085130346067423080a9081a05e431e881b0c8a16ec123834304b6012417982e71a4d0bce33287cf19d20cbc504848b1965052632180a500c20cec120831f00620c8c2448c910d25033e55f85fb1e1d029601880610052151419d830f05ea0bcc2559027095a00d4040c0810b5d01860308031042200a419c830f0c5e472431d831f06861bdc2a2866f0646190c067814909be3e1c052823b0a120f9a0e6cff51ed10526067806100620ce418f83230c86134c59440cf80c2084401880a5046e08eca3e8148814b0184108802906720f02037c545210e16ea030c0cf097e0ee42f385c3064615140309091014e2bac8e98aec80c300c406783230052018426f80a50dee151425f83b90bca179c2e1831f00de091411188c1014e2bac32691d30cca30ac1d387cc814b39e41f0837880df114c5be91ed00de029420a8aad08020c3c28788aa80c3151432f932d0afa0974119823b039a0e541f3840b00c1073637b8643155a11d2067c3b90bce0c7c1a180290a8a19bc2b18031076e0c8c25586f707fe0ca40678241047a424405381cd026744e481a91731ed6456401d81331d090ca62a2822b047609741f4840907d5033e01880290772179c18f80cf08a6004c73c83df1511033e337854509561bdc1ff831f0646428c228830f0cf20ca404180ce865309148f6806f091e1054200832887ff190c32f88e71e164cb42be83a9006a08ec1ca947d00c10ee62a293ed0b750ca612293dd23da056c2968ef514990b9e1738a54809346347b791a723420124a3f42e7959a05a470c425b9dd640cc81c902d007e2d62014c02906160c1c186854500620c8c18f864309121bdc349845307fe009411581ef04b60ee406782918152486420a84011fb9033e0108a96805300c40678081028200a411d8083152d07364d68aea819f0c8c0e6831f061600c4321866f019d0736185830d0a8a19bc01883230c86073402e89930282197c01482910156138c12b83eb09be08a428980db103610f2148c9150c8619bc2a289930cbe191431686c906460c2c183830d063e097414883fb048a122415b93db05ce1a4c28785bb0a4e170c25f8aeb0cca1f343eb873d0eae474c1a6884e839b0f9c01840cf88a62aca03fc8db273100c6191800f019e00c4120823b00fe0cec19481cd078313d418743298676013419481a3061e409c0e0881b10bd0ca6026804f109a04ec042923f0056312203fc31f064600c41218241047601fc0288bf315a5073602780851d2e15ea03fc04d00fe052619c829280ff013403f88310686332426091731fae444c666826f0fb900c63218031067607341088149061e18ec31a862f12d60734108803106760524187862f204e47244028904839b052419480310676033c191831f0c860d0c418875d0afe07342ff8540839b190c067803106760ca40a486df063e0c8c1a1875d0afe20c4813863b0c5e0bd437684e1039a11441e089ae839b073499846ed926a305a36fc329029200c419d8545095612b48d7839a8bff197c4d84149865200c4191831f0c860c34183813d02761df401588f509c213041a18149106115fe20791e7034512b617a82f30c720cec813825d080232da1dcc54504561b7a194c31f06460d0c649883086071c340af824e8523151433788c10ae616ea018cccb019e0c8c18f829100622b4c2ff8409068605245d984e082933dac1e5919280630524018830304220ce41878329046e) (q (ReplayFast.packedGroup 6 0x1614a158319247a3e240ee8a5b0446052c27b85c31bde28fa074c4cf1415033e3ef91d324621f5c3ab834d05361afc46c88dd124101ae63e8c871806287c323810705de472c63387490e9a1f443a087eb0cca161418c8317247a1a0425f8c7f0296088c27b880680bb04443c7404b8096004c3378323063e42dc2e0805d00d621cc1b1845528160294688406b863e0c8c02e80130686012c33790b70b8201ac688845528160edc2d085f30802033c8cf9199083a0fdc3ac8771088a03ac0788f6b048645ca067c4550802105426f80a90a0d0296200917f0a0d01ae009831f0646017456a88311a66161c69d405d80262b54a3c806b00260c7c56a805d08aa193433287d70eae161463f834d056e182c2e191d31a7901fe12381790ee501ae009831f00ba11542f08c7d01ba34d202ec013063e2b5419189451061012e1918af70096004c02e845515c210043e084630b8651e41c8405d86462bdc18f83231062164c577404b95aa004a024d1c304a1004e191831f002608640248051009635ac53c8c9d1ade314402e85c51f121f8c3f58ce90eae2c3476e833b28c22e0202ecc510ca614f403b8b811dba1d243a687410fd6255ca158f8908ca340a025c01304321c5c18f83230092004c10c806b00ba0e64025405d863e004c10c832300920174035839900a201fc0528d8d0fd61d5c1a682bf0b162d22035c3230092014402e806b0b162b4a03fc051193601fc2e387fa814b01445a2923716f101ae0288b0480bb211400940498b9a004a018d18f0802243a009c323002600c402885c5009235ac6b28d6f18a214d4327909d0fc633a43ed92b308d20a9469340498646004c5508013063e00c402883230b8a0d0c144805d0422445413382f9009202942c180510b8a01ac12381751609029602885c5169e35546a7909b187e29a40ff87e30a6a4dc437e8ce90fb606cc95983a1022a05ea024c323063e012202ec0510b8a052402580a500ba2de46b0824d00d7358432987e680bb160c623404982663252018c01300620c7c19180490422017406780e91a562c440358d4881d30ce433782290d2603a4693806b161903a66c687e30fd633a43ab813328c203a2099c583191d03f62ea924a81d3160c61f40cf960a34ec68f806b8802114c9db40498646004c018831f00920174550806b0c9e029453c8d5918a2349c29882ef1a8a265c68190fb08d63a62052cd8d0fd61d5c2c18b7325ea323a035cc951aca2de462382bf0e8a491c69d8d1f048e13dc22993a3241e211c0538495072a078a02ec32300260c7c550806b00ba16142c489cb132e34c202ec0a50d82216c02e80fc814b163c5318c89099e21ea035c06b0b0a162468a406b98ee34742c783c910f501762678332809314145758af70802114c3e080cd174607b2014c4f70b86211a009c0310052004c02e8049042221440ba8453276e08ac4d4857a80930c8c18f805d00260d0c02486430d26137c1b18e9b23b90176009821100520174313871909e90176009821106720c3c1918031005229743f0805706460ce410887e100a2114c3898265048608dc164805507ce15ec42c840d0bda2fac57540579c061eda024c01306720844014865f265a015c1878049004203a202bc65f0c760bd427a806b0495012601880290026084419c804909a61e34191831f0d26197c2be857b0c6e4b2425e8261254d012632f932d009224d4860830f073e0b9a009c31f0052014401883230292004c1a1804b00ae101418f8323076e158c1868241047a08cc9ea805d0ca607c402884df08a601842e186810fc61f943cd874107ce0e1c2ab906b0c3243ec67f407f80a2326c59d8edd18190186119857a80bb0184099405780ba0c7c1918029002609041a1875d0096226c1828233042e082c0f881490062190c29c82050af611dc29785c300ae134c65d405d863e0c8c014804b1136004c1828233047a090410b820b061a07c40a4803100ba01fc02884050686226c26f8b41161a114c3f18ce915d61dbc05284ef02f2303a052c5152016029203fc31f064600c40148149002607c41058217048208cc182889b0096017411e830d00a210141a18af708a601848b9919f0bf62c32030d393272e01fc15f80cf2051017618f805106460d0c3ae86430a7208142bd84770a5e170c0a080579efe0fa427b83870d0a1e642ab4013863e0c8c01480311136004c02e8061045608ec11680570276137c19d830f05ea18ec229824b07ce3a5c1d787bd09da490c02c88a108a104ee44d802509be114c4a740578676197c074830f0c760bd402b824a81d3190c183813d027623d40124061863e0c8c014804b00ba12fc009833b00a2226c0a4803109ea0c3c4da812b027a04ec35282450a7201cc1f084050ca615ec2e185a70d0207bc030802507de0e12025c051170a31546b78c9f2786012a030c7e30fca1eac372938917ea05ca02ec01306760c7c191802900a2226c1a1803100ba08ac11b823b084e018418782f5126a0564202825b27264e5c03f8dd9057e033e0b68f5680c31d7419d864302760b9c0ac840504b60fac1b191e700c1017618f832300260cec014805111360d0c0a484f5061e04f409d853902b226d412282f327264e5c03f82bf069a443489790850eae154c188831308fe1872009c31f064600a401880130456) (ReplayFast.packedGroup 6 0x114c1c980f2880b19bc4f143ffa58a50345ff803487ef14fc00243f38a7e4f021efc3fd07bd0fa629f928887bf11e49e6871509d90f5e19e939487a7000c1e9826f20410e9e2a283a682430e5c059890524be077c0d0821312c9025628183f9024100c60188095075d0e561ca80af22d10f26547833708020074057825d22d2105431b8323061236847564031806202567ae817d01290f065fc858317dd07b68b481ed1492483a1dccba316f90ebe7569289014e4d0400b43a99d5a100403543a7903615e20b6cf1106a900b612c806280330064016816c812f070404b439f80824a221ccc661050d0c261cd877d2661065e3998ce90611025e33c8197082a025c1fd860c866702cc19e89510666067a1c8c29512cd0e1611081df1d4101ae03585b885d319841438295802606fa031d3a300c508a605986910452070c4ce41bf81ba06fc18880dd037e0c2c06e81bf0d22070c2c9858f0aa232c43268453216a477c4d684f705d22f0c332846b0f9a1e0c14a42e9837e03742c985511962114c8ef84f70d22070c85a89ad0b1e1f7c17441bf80a2008406e8551070a02cc76b8337037e50021c2c38500a2164c2c29361103e4c845a191b117610e162c794710b1e2f6c2c791b11d9204d44f441ed81b20fec0f683fb086a1042199c119274106fe0df80b305aa3b5c1cb825701b60fec92f93b7089612441eb928e8653007413243238d1e4852189c6291de50b6e20092891036243a156c1172689059e0e180b3287e3fac16d84eb072e1f2c1568166862302cc0e1833728023b5a15ac349055a0ad42dd430b88b20b8422192a10f950c260c187b312b9084634783350615037600983090b261544658858f0422014406e8505161e2abc2a28ae905eb012c17a928881bb161422a80dd15ca176c9f9860b048e0adc55b8745154d037622a8585080251545838abb01ba130c25f8adb17b22bc2184c58f0b2616142a8830919610bd63a685c305e90c260288a9d15322dc454a42c79f1200a491642118026163c2c98051042215441848cb111a60cd4133866f06961a44229867d02860ecc6eb82d51b9a03c41638fed08910c2634782dd21fe32c2108c2110b1e2bd49b08593159108461088aed00a2163c2a88309132e2fec4d682e88423164c2a88cb10b0a163c108936115d108460288309132e10041d989ad0422048449c8df4861f07c441b430b8802516c31192890bbe0fcc22e8f448613100424940b181620e548b442318d1a41242ed8230860b474439e81dc85eb1fac7c442f3848e0caa174d1b117050b9e2e19428852b2f0c90b89fc851f1a444d0428780260c9a089c067022509fe00991e284c30ef421640ef81de241a12dc69111dd018e8a3806284a30364711405d885e0172125c33728b5086619e897c842f10e41a0421199ee31144ba8bec841710d421d8fe2840b1004944890f08760482101c69128b507fe325877883df0a1c29641e5880209fa0f1c7d300a107362fb827083673a644ab416d8736505a0b3c44d08290526629824482831e14251413d980a355209dcff524b504ce70e873e823b00d408e8117096d041e78790051e42057c82940e99caa0142067c3d3202501fe1f985ba80d710ec487404ba56601fc8e5401380d6012c00988450ab101ae009804b043239542ae8639108a080c4a3831f0646012c10c8e5500a215841a1886f10e632fc2729193175a0f2c3668f6a8097012c18f834300260c8c074806b11f6033c575406b81d2004c025831f068601ac0678323162101ae025831f0686004c03580cf8d1a3b343ae84590486183a035c10700d60c8c074801300960c7c1a1813315622c2c43a88791516033c57f41338646190c5588a8b0ae20c2418582ef026606c44aa84f7245a41d43f187eb02ba33a43ab8ecf202d04ce32992b726e213dc2e1884715d5041e03580e90096004c1918643142a27ac419882f05de194c083833b0ae229d44de8edd049a174c2e8874919d21d143a08753057a0c644e7834e820f0c8c4ea80e98026012c34680510cde08a4009804b00a219bc7668ad501d22c042c28b0681d3004c025806b00a219bc3218fd908b20a5425f884a80d7012c0098323063e01ac07488fb18f103a60258013020e19bc76680e8820f0c7c191806b191e2cec60682ef0096004c64d8533049a1bfc2ba40e980d60c7c1918ac080d7012c009831f00a219bc7668ac3063e004c02580510cde01ac1918ecd138603a495981792396091c3b98ab681d3191c3a4874d0fa21fac332868109a2170c011883080d73b34551404b8646012c0288d4900d60c8c02580510026350461a896f1a66297c4b9865305de033c5b48869048e472c3a287e70e921d3467485d30ba21d043f5875321f60c64916834f029e316a067c2ef0ca63b7412687490e9a1d143f387410fd60af415c85d121f60c64916814f26ad01ae18f832300960144642404b8026012c434824704ce0c8c18f85f300d6352461a896f190a297c4b9865323960bbc3a287490e9a33a43a087eb0ea650ac18c922d1f120d3c150814f085e0792035c013009621a4123831f00d6033c61b8a610c9a04cc35f40cf863e004c0258869048e01ac13385f30c8e033c07481070267472c177874919d21d043a98319022b05941a74107897e191c52c91cb05de1d243a687410fd6)))) (q (q (ReplayFast.packedGroup 6 0x79c0e48bdb0b062f520f3cbd703931364648417f83d201c201bc013006d057e2c189fc819f01c411b90fd0026033c11b8ceb17b901c6067801300e22edc982920b17f2346c54f40718c7e08dc11d82330446004c0bf81c902be087c0388bf113f22f841c488410b860acc7c4822f0fca00ac3a083bb0e220c543348bcb02a2079c2398bbe80e3004c0e4815f043e1a1c2c3860900262fa432982230b863e243f2874100e1087e11180131772194c42085c31f121f943a0942b171107260e48bb10b062eba0e4c5910b162f820afcbe502be07220bfc2330ac2004c1198e5506aa08dc11d802b045e0ac406680d905660b0434386890cd6119c0bf821f049d0b06119802b045e0acc11b8609046600ac11782b30562004c72a8355046e08ec12782c1120a050c181858b15310c0e274892f20710b0601582b1045e0acc72a83551b220b042c58bb9162a258c5c442c197e22c7c4b18b8e849f2fec5f681c90b9e2fda0f4c2330e2d057e2c8858717d9052e1e08be6819f004c3308037806e0c9a038d42b171900de1198037052a03a425e4037846608ec11b83250026138c0f4803706da01c438b90ff098501f618183d3019d01c60098bb7260a12ea01bcb2513fe36441a5807100fa052c0b1824f00aa00dc1e08be71caa0a24256414ba1be364486d8b2504d2433a03ec14b020e01f40b1815f1ffe0b04801407d8296041c2ee815d1e3e09a478d4071964a27fc6c884eb09ea01c411785030a0e041c77e82691e0101c65928bef0cae088c00e8b9305de0c6c39f87ab006e2fe41e085a517ce39541aa40378d1e01c401b807c8a0f27fc1598503020e141c2fb8e4717f1141e83081691ff5140e0668c432546006c75f80b489eb36443868c4303362a7a275cb251b2213ac964870c89d72fbc27580370d1e2fe41e0858b17ce1c5c5db44eb80aa4b8c09f80cd28d9138e6c8823704663092261c3c1097907a615881e904661574009832517de195c11b8223097a0f0426183170d5e1fac72385c30d022ff2261c013037e0bbc5c944bd864a004c5f38013052a2f8411b948d0b1a1a3c87f8bae8977004c25d829501d2262c5f044bb80262fe45f78bb72612161c5f344ad9ede12ae02885c48217072466d8cb100a239540f886410cde2b44498892d197a278c62f810b099e33740098215176a2d1c175841b269a1b6c39a842f053606a415e8dde8217072466d8cb100a239540f8864d0cca1f3c39991430215125612681d99efa060a0e4ccbd15a207646638c19092a00441778cdd0ca628e487d846b0e7e32d467492df0096072224ac63f0d12135465a837b8ce2234433e42bba08e004210cc653062e4ebc91641d9843207640084219843233740098bb5147205449e78e4d0d5e07c43f58e5509d23e2210cd2cf03b2004c5da81f122861cc439e82eb002243ec51c41d9a08e32f2085c01317690046085837b18ae0aec65280110d1e07641708ff32612183c96281f122861cc49498b3f18223b741f98ca883b30dec62b80110d1e1252008c011195e0dec62b8ca71956172456284ab04322cfc0ec8ca90a6a3044176828484330dec62b84ab0d160aec6528ac504323282255ccab195a00442c48ca6892b0aec4918ca4892709348be818286f732bc60880110d2a0bb41bd8f750d0207c43f187eb19d21d5c195834d158a091c15b82691d8e2cfa1bdc2bb194a004465385c30b9e32a429f896d048e4ea40f8855c857700446538caf0d2a304424a8585195a160c6558687057607e47ba8bcd0d950aee0088ca70b0632ac59f8011194e32bc60884950b0a32b408f85c308363e240f887e30fd633a43ab9461067a2b12008c4ad00220c9462b4011895632ac2498caf194a0dec2e18563123e246c008810b80262ea2008cf890fd61d5c3f287410fc61ccc20d82eb24464f3c1a6834f03ea07ec9068725034e1d8c08582bb0db2004434c44ad892612ac6558ca50b1e32b2255c4ab05b233ac65144ab892632bc652837b0b862cfc0098ba903f2106a24acc57052a0c94656449380ee2cfc2498cab092a32b41928c570a7a157415f8013175207c436d449586f6170c3268013259e2ea40f891430e6247443408cae892714f4702837b195e194c2ed8ca90b862cfc6088d9d1db90dee1bd84931956515424a91210812459a249c493195a12ac2c78ca489570dec4b693ed00ee12562498cb11959124e1bd84918a8a3cea1bdc37b00a232b21bdcca900262ea42b18caf0926329429984911956171c24a81fb05d6194c99c80c30fce1f8c74287330f564b7c383922327120dec087851a892b32bc009841b175112462498ca500262ea408f8b3f03f21242249ccaf0cb6004c5d4853d00ee15e459f822305d6483439f8733228607c40fc92cf1949124659f8ca927923042061c65301860c5a245cadd162224a4560427984f218220f0c63d03c204943584253a436094a23bc1a3033e046490841df83be004c110431184520c42179c61905e61e5a23ac3931a35094604f8251212111b61a1818086bf07e41af416b8d223a4a0b0cef510c611b40b0816b1df511b64318dad1dc111968068f2b02be416a231c1ab02225112230c4350bdd115616a86aa88a351dc4f5444988761602221c8c5001d10f620493e68873489444b442d886a243a208c3332509086e10d868081e7) (ReplayFast.packedGroup 6 0xc600a81e910da006c338863f08e6463c32e8805072e24140f594230426033423392850dd624fa016c65b003600b4701857d0a92015a016c86d0036004c00a802d274600c4a4d87f28063005400d802d274621b432d863f00c600c41098876806305d400a402d805a00c4031c209257d00c6436865b0c7e00c42a3806302fa00d43ad80ad051a0b243de80b1846e15ea031c63709e6083c1cb4031867a19c431e8779093602b410985ab11720a32016c65b00260cf4338863f0c7200b417b817d275a05c2016c65b2659006e00a863f274e21b4018865b0a8a472401680a700260cf4338825704b2018c3bc82130035018e17b8125275a4bda00dc33d003602b417b82930c7a0d1c24d819e805b00c42a2886d002a018c01682d705b500c600a8031016200b4031c2130412018a016c33d05260a2c056802c816321b400a82d7016218dc200884705b610d49db40b189da100c4024031802a0cf4059840122d24edc03584330c6e00c40588f590a960c22187cb5518ea308c19381e7002908be4828607072d006631f80150d0e006411784a50ce2308c00a84a50ce20c3c193c013178d0c3e00a84a50ce2079c63a422fa8b62d5200cc0190b8608bc00a833d06762c6c1878b6116d60c6e5aa8f8906061f8c3f28b6519d21eac299938925661e2c960430f8032170c00a833d06762c6c5aa8b330d0e18fc962830f056e183c0ff81f108362daa0ffd40d0ac2157420486370c7218ac279941502fa07fa187c34d0ea24744158cf8916d500661178015067a0cec58d8b55166600645b0913d27d20adc36d834d03e21d4c2b0855d19d2102431b85fd256508be00a833d165500664cc855100323a949f4844f080d00561178aef01ba2bdc00a85c3061e2bd4158811f15090ac61178aef01ba2bdc1878af515c219c445d80150b862be418d8ab905620b1c57993e9056e0d343a98ce91dba2aa218dc30f15ea43e400a430f802a170c57c8ae10b92171c57883b115e500565708671045e2bbc06e8af7002a2ae457c830f15e640f45428aa9028f194c4124015845e2bbc1878af30a662be47c487e30fca0ac46748a8506360ce40a38a9515522b6417592c1065a05e400a431b95f23e241588a850ca608bc577830f15e61f9c1238013152a106c97781f121dd0c3e57c8ae106062aa2158c7e30e6608bc577915f05610c0e329868105ff1f8c674804a845f2be43298ae10ce208bc17f8af7207a2a1455483030d021f8c67491cb25663b7412381790ee62bca181c22f15c22be42e183e915e6171c7f98af485ff08bc570867127562bd43478e9301d2079402842f1a28607c4074422f95f22b841178af700a214fc17a8aa8845f2ae41788679002608bc19f42f180262a5457c8ae10ce222ec57a82f115e2172420d81f10e2e162c56442f180ee4b3c54282e783e20b0615f86da802b196457084690c2e11bc2388f5d09e62bcc1f785a90f5a1ec417287410eae1d34175833515722aa48a192b324461ffca18834f03f607d400a83608563004c54a427d96aa342463a92b1178d099610f81e90c82004c03b8923042a19fc72a85612406050c144834304ca042c1d9902f07960f0c77586cd206509961a180130286099481c902f0bee13a41e5902904863baa132c18f0b1624ba117c2150cfe08bc0a38e050c5607a472a84dd243e29720c3c3fb030e3ca2117c6410cfa087e3188e04841f0fe44024203a76e0bc427641e9a74e02cc19e8215041e0992014c029188d079e0f3812b03061cc439992930ea609f422041e781660cf44a881a103621da20e4d3a307fd00a610f8029192a072415b81e72752091c69d8b05072e2de415f8ceb1ac9079e0e482b705f200a464a8d3b160a079c5bc938b057e353c6b28d891a35079e3f681c9805232541a686cb0ea633a4220895d02f2091c0f88b0502ea2de41268d610ee6347a03fc0b300fe1d4c3998ce903063e144ae407f869e0d340d882b70de224140bc8bc08053311c03f80290c820cd468f82031a7500a668f821f1ad20be40e486530052518c0f340298fd61a04014868283cf0bbc03f873b0e9a0bfc11791ca8393353c6b0853303920fbc0f38d691aca3584177807f0ca6219c3f192df160a347c69d846902ce13b20f3c21f1ac2079c3d682ef03d201fc16e920883d3353c03f8cd1071250a42e187a1061e4d2a0e4cd4f1ac201fc0e48d6503ce1eb4173938883cf087c172935514dd07266a78d3b0be6358468f81e7039216442358cd119f214042698a9b0969079e6b087ad0b8a4e220e4c53305de1b9c3298d6880ff2c1403f821e81530bbc76e87490e8243ea03fcd3b03861a4419b8b79133e0be40f48d4f05621cdc398872125260b040f39405033a485404c80a902f21db40e4824700fe16fc7f085ba85832de46b09409188d0ac60f4915f1a9d093e3208404845f091c19a81f105aa0a2a10fc01317dd07a619b86410406347a0f3c12b03ce0cdc348866f1d26334418584b083cf1a4446f8bef0386114c85a91df14de33e445280cb89ee11ac06541c997de1f2c15b81c30d220cdc0d1895101322de40e4866f1d26353c9c582770e3e0b949618c4683932de46b08c47049a395c198417fa2f20ba45f141298dee206a002c2890566364400240cf80260d52038c6370c7204a201bc23b002601c4067803702fe)) (q (ReplayFast.packedGroup 6 0x447c6174065802a00640168c23008230cc0288c35272a0cec5c58c3103f246f461b40418082020400c80250082300c15f82eb00ca027c17d81f1259e30bc02b8c36813f00b40208c310e62474499c8c3680cb0064012804118064b9461640418032099c0168065057e1d1412684290082350a032c2ef003200b40128c8701760292025c01300c900b600c8267009602f4200802d021234d429f809f12820972016c0bd10da0054016804b07fe30b205ec04b1a26308c68483270ca6009463a8019017a091c4b685c3083609a497740bd81aa4ea2025c0250032099c2a8804b18ea344c611865305de02f48e592b3011a09246e88013178e09f48af81f90e6a0af4398934d1c9a106c39e842f00ce1eec4ab9356817b00643a482e522be0c9a025c019017a0424025874905ca457c0098bde8213100418185c3108e16f427b8247245a3a3c8e540bd803230dc16380130fc6049c5c5406b88024a241d4806b121e1894278843503221222020c019057e004c1a687530ea21eac8e88d8d021202f41aa824d10ce185402041099862171c97588670d0a0fbc32884f716de307a05ec34d0ea633a400c86cb088207c40fc824d1a5e4b3c69b403180623952052c025190101960128b9c80af195c2e492ee806310041284025804a21b402b80150032099c0328a8f005a26ec012805700ca0ec42e18031052a029469a406580a200c202bc015004a0194018886d00ad01960328025002a0064133803100a210040168251071d02ee126804080cb00c414a876b1a6a029400a80250032099c03240a5804a00646168031036a0c0c3f18d2f19d23b72032c5c3154a00b405d839e80af1a3c8ed80a500a100c6018832500c500c60128671002a0cdc018864100ae239461a4057802a0094338803100ca02f46a48d450212015c6a041098032093401880bd1a920bb402040bd802a00943388641066e2392018c031064a34ca020c5c7065615d43a686110fd6219a018c0250ce2005419b8eed008230d401880188083008400a8025066e19c4776801904ce00b405d80412512170c61a83031a9102ee1ca83c8814b0c8c3478819075e117405240af8b86051a056c27110ae1c7a018c0c91a8100960098025064a34440568d0b259e00c2056c3251a2200942c28d092612162468740918b420142012c025064a3442012c013004a00c60df8d08804b19840f88013178e01443e9839310e6420a00cc091002a006419b8031004a10049db886d0422024c21a80ad0cee188c14e82b50ca902b620093b7066e21b40498435042202cc8b4802d0ce202b4053890f04b202f40578381063e0bda057c21116420b6a056c6390c5615342d9838102e9024e0599169005a100433892891c1e16f431b86390c4618ac12b8f5d04060e0414940318032005404884550062344414a8d08804b006400a809108aa00c40128d35052a3522012c0910062006405682950ca6350461a802502f24acc3a687eb0d02219c2e194291a890096018886d0ce2005404880b300320cdc3788911034204ac04980af01b20b2c367839704aa24141fe824703e2009461a8bdd0872472a057c3ad06424eda056c019002a024422a803100a234ca049c019002a13bc1b691da812300c400c8b5516d22cac14a8b6116d6014402bc3e90b860c0a018c3250033006402b80308103004c5c5405780ae32140098015067a2f7403f8c3480c7004c5ee40358ede4ee401a4057802a015c0f482e91a11015e028801503d20ba469a82c705fe30b2018c01916d22d545958b6b006213dc0288ead0c6e0bd2018c01916d2191c5aa8b2b0d061f8c674804b00a1006e176864f0b9e14d484e87e319d24b7c4ae84690549006600c830f003600c45b1805716562d9c025874d0fd636345b5405780360064187803116c600545b2805716c222141ff817d08f64e8c27984f707de4a2c5b5405780362d94595801900262c6c0318b668063006c00a830f1656004c58d82ed00322d9c599803116c2015c048840116ca018e5b585c70635015e187801b00322d9c00a801316362cac031817925661d243a682e50fd6488c09580ad00ae02040494057803600645b38015061e07b402b409381260054187817d08fa006c595817925661d343f5865b017600d411585790b860ac2056c015061e004c0be80930cb619c431f94370212006c5998b2b00262c6c0bc92b319d21d4c1a682b70e921d04176891d044648345b54091861e006c59984f109ee02440d892b716d50246279847b08f200540098b1b0cb602b439892230256066c04880af02134cb401a40ad89e213dc8e8922d16d5018e0098b1b165607c48a1873123a24a4c025805796ca4ce45b540318cb619c431f8885259e0ffc29e916703e205f423d93a3275a1cd427981b1255900b60be847b1eb9006e187801910da00b400d8015067a19c431f81e9016600c402b8991276e0fe4402890504121d6c4af854f02fa14340d0865d2759015e00a886d08960eac4028397120a095402b843d071a05f43ad4057920a084c3b781e9067a19c431f925f02420ff41c1875b02fa4eb432e810880630054059886d00360cf431f803100ae1c549d1806313360f7c3ad80aa80c702cc0f4833d0ce21024276862d0c764164194859e80af07a419e9285276e1bac1be83f90eb605d448280ab06a1) (q (ReplayFast.packedGroup 6 0x3f62c88040814b0ed482389df13da19446758927056e170c19292ef13b50106020810b014a061409c40a581fa029450c8221146e0104085866f11760cdc4e240fd85d228ea052c01302220ba451d8a3d044228dc020810b102a204406980fd13ba06d451a8531014903f60888a3d04ce28140698221146e0104085881510220bb436592c327524a5439a8731048e0a5c0d280ed23a24fcc51a80fd213904461748a3b147a010408582210026034c0fc81f513ba047c50285c305da194c9b8811125de03b486493b08083057c1148a3b0082163c09c4041844228dc3208229147619bc0208a2f138a265c0f489e3147a281426089dd0ece2862114c3251432004c0698229027208ac2c18a348457158c50c801301a628f4114813925ca08ac32982eb044228142fb841b02224ec439782188457088451b865300ae4bbc1a68a350b861d4c2a285bb19d2250c5024229844228dc9d389dd05ce3952110ca3d0026034c11582210216171c20d81f10aba14bc11842218456004c06982291432088434382490b86173c30487c71469092632982eb08363e2497781f10fca0adc2b08741113a0522115c1390a6628f400980d30456042c118d33905d6194c4b887e2845708c40f88a3d045604e411082d9023e170c32987e7048e3b1c4e24231845628f400980d3044208c40858e89023d08c651e801301a6171c20d422b8272004c06989dd03f24f245024229864a08860488a3a8427442c1af406580720192108c37f073506ae0d59440841f04fc5fc420988b60a42102c6eb134d080e2678d3282a719640a941ff869e48a44ab41d78c7e1a2426a837b0d4d06b663082bf169104e600a8c15037a0bbc823801100262ebc1298a3282233e243f18ce9256606b48e587e50e8250ac18c81d7022204e20f6c65b23e107ae3478922839327ac09a8b24832b07c40fc87171a2d057e00980d2824f136400a4101a08e0052069c10113fa034c08089fd002a049c4f8815f0b2227da0afc15f002901ae035820482bf049c4f881fd13f204042c589fc824f4dbc22984d913f2049c7dd89f6824f04040af40d381a627fa080c195002a040409389fe836b176c248419593ee06160248014824306c4933410180a2163c2c289fd024227e2069c5950b12163c4f889f91eb627da068cf2702ba3c2205ac013176d025e9eb855c809301244aa8459012e1a3405a913d23ee10ec0fe85f0816b116434680b51a3611d49a48716816b03449678459012e1a3406981b51292503405a40d381a20124346845912aa025c9678415086e47aa068c04912aa13dc22c9117012e1a34068841526ea10dc0c28ceb056e0b4c028848a81a311643468c090c1d012634680d10a3e183c11e804881a31a3445f8519222e1d1a024c0970c821a3496780491346157428f85150c62183c14780d10fee47aa068c0490aba18c434689a31176411c28f815b227a4b3c04b8195031601c406883fe809301242b080d3020211d40e340d385c2012602480970c821a341ac83651056116474986310302157c20684311c21034606880d30be101269678d89012e346c02481c6812f1a3422c860f05b20724337864106ce1a3422c84890026025c19f41c98a7e4c74320868d09122554675801305b20b840818919067d06fe13c896c836b03dc9ff419188b200520bac68d002905c65f188f082970aa430083a70bd9051e0268476827f04fc5e741458c821e0209fc0510802051409f83e90b862b2a0a2c13f09962f6c4b4810a827f0ba45f2405580aa04640c6813e824f280482389f30cb233ac15b89270b864bbc17089ee824b4dbc00a41218a8a04842ae82e913ed048611889f48067265c00a401f8066007c11040e5a91a052a06fc2b70b864bba05ec4af024502968af865305d61cc4350873d08361b6c726934d241a0a8415e81af093210bc9ab409f849a0bbc2ba409d886a0f92040c453002901964fd80df1c4d009608b804f0049018e175870b2445012e025947b14d1012e2c28b2c806b51c46a2402d81ca0b8c04e40258026051200cc229038602cc1998378802b01040128063006a012c00c80651dba33a43a9834f036200941268745005a1d343f58081056e0bbc00a86870c12183c2e18f89050a14bc2ad840f133a42dc5ef404b804a012a040c025008200b4040806380262f6a016c02d00a2018a040c0130d0e00d400c8065049a1d1415b8edd0e961ebc0128bd525a64d2a032c025008200b402880151a1a34fc1aa8d410ce21a1c85b402580ca00d401680250032020405280c918f902060408065005a014400c809f1a1a35046a18d2f272a07e436d84850835027e0408065006a00b402880191dba09343a4874d0e8a0b943f582b722be342469a8d33272a104c7c4408180ca00d4020802d003234fc0648d3080cb00d4020802d003201946878d471a7e4f2400d81f1259e34e2032c035002a0064016802500ca31d464380a510da3b743a687eb245a13dc0e44065804a005400c8267005a0d0c320803500a24b1413180651a1a35046a1939510da0ffc9d184f7269a491c0f882b703fe36a2032cedd049a1d243a282e5056e4b0c0f8826f0e2e15847e58d1b081e1a1c3074035808230cc0328c2d005a014400a8c3517fe308c9ca833b171630c461b886d07fe4b14a0693a3006a13dc1f7928b269a) (ReplayFast.packedGroup 6 0x57c00980d313d61d24047940914e9023e4ea808914520cdc0478835002a1a4452a91db242a10047569497014e0a740b3820901b5023e00a8089029a28a2046d2c30249022e0f48be28113295453e815f0026034c04489eb011629e40c28451252a4ea49e48179048e1dcc53a408b93d6004c06982ed01760afc53a86cb03e2395422840898026034c0f389d4810f02cca00400d811623dc051808d0112472c3a482e5010e1d14049864d0e7e50ac05b800d017e023c2c2858f22be1fa2047c08d010e472c3a481111319022e0a2808b011a02240438647276a024c39f808f0b42003406080bf28560aa43a2414581261f3c04391cd0cc2133c0af4093802605140f88092828b33a4399808b0289024e0ee8092828b4acc8a1889e812733a4043801305d2075a047c051010d022604780890126021c14a894a811305140f18013118e021c07481f1042a022444a41e3811e021c8988ff303ba01440f1881f0812103c391942f04f907760748086828b021c0478295012605144a540898112023413c4145811e17cc04382950b2a16243918013028a0144044808d1caa07c403b81dd04ea221a0eec0870b123d6c3914093810e023c14a821d0026024c0a2c8b5010e1984107859503c60e4c453409380260874043808f052a0514043808b011a077439180510b12260447680931ca9077604382730c8e48c40288545051e075c47187490e9a0bbc3a087eb0d0207742e190ab12750a3e043808b0112023403b92cf03e23924441827582221c7c13a4273811602344c688f701264b3a10ec08f043a3fcc898808700a203a40f1881f285e103c391840104f90876043808f052a087409c80510b1a207c391421da6c2023a0a2c08f0f9e051410e801319d2075c14a8086843b087400987cf19d21ffc0438661030a083a10ec18511d9051604787cf010e0a5467481451d6e238a0a2c273043a051400a4273810e0a543e78ce9011609cc147888d27fa238a147c7ab011a4c1c391831f223e1ccc38e82910112023413a42738f9e0a3c0098ce904e50a3e3e78ce9051e004c43f87ff11050a468a1887e851f0a3c0098290851f1f3c67487ff11ae1f3c38e808d011209d40f88ce90ffe021c14a88e30be614fc967828e8523021c14a87cf0e3a022404688b512b614fc2f992cf115e0a3e00a828d8d2201aa139c3550ffe23a210ec66f052e0a420ebc8931169023e15282f9010e023c48181110e92075a047c2e9010f021c009883f051e212404788390112023410e827304f3370c8a14273857e21c40fc818510c10876043808f1072004c41f8089011a09cc38f82e526aa1fe2047c08f010e21520ebc8a30ffe233a047c08f010e21f2051c0131199023e0438843011e022c046832f0e9a1fac163409383e23922047c0870116023c046884310d6024c3a587af1c6216c44308723259e08740f88e49107d024e043808b011a0cbc4214087810e1c6c94981d70116023419788f2810f075c0438899002a0a3c4898089011a39ac4d98049130e1db413c408783ae028c1478087011e0224479828d0e961ebc4ac80b303d2261c71889ab0802024c3a18fd483af075c00a42a982ae15a430242a58026228a0ebc63f0d12075c51691dd052f023c044808d0ce21e540598db3052e36fa0ebc28f0026075a142c4d90d123f4c22f863283af1a2415a81d7114621fc44f82850562231a142c0870f7d075e1548135050a0a940eb88d6856b1354152c08b011a0a9445188ad10fe227c15888c7009222d445788cd0ca20cbc9ce93b50e9613dc2e187af108e1d82158c08b01120234735871b25260cba152c08f011202341548135050a235c44188cf054a23dc02488ed1cd61c6c3d480310b5a23a2154c089011a203440088090ffe1d2c390876d1cd62084024882c854b0224046813525da0a144714297a0124912148d2630f290a3e1928879051e005414889ab273e18944ac81671d590a4600988cb0522261c71887b10e9a1ffc479429183d20a3e44c828f1356004c46582910e624d54419429181164a4c19888f2851f226400a8089011a093c4c38013263e232a146c7ff04f10a167aa87fe84fb023c044838b1f8d09e600988ca84e3004c5c3425d9bae37342fc8ddc84b304ec23242578166050a12ac6530cb2341a128c99505190936009820e849709342c7824a849b09340a88cee849b1624125c1510db909260258013026a0392025c04b14da298c118c58f0051038e70580f101c63b6a110c2eb1cca488a0dfc33d091104961108a13024a28340df8a1102be18fc00a8689141227040f4824b13b2280c9bd8a16844304940c28a0c824b057c1108125142508860df8221142108a648b80148443004c069815f05d61a1c2998325140627041108a070fb20e243d081f914120f5c4ec422185d611ac32c93531f161a843aa89d90e621fba0dfc1bf141a057c1108a130452010400a822b9b12117c26c824307d508a60af8587036a283a110c1bf141a057c092c5910b0601040928a0e837f004c06981bf0442284a0dfce5503e2057c34381bf1d12285a110d3a70be600c4504415f942a08840af8a130b1e2834074801303e2034c432908282bf2854028815f141a16142c98a0f00822dc400a415f8442012450a80e903e21324841815e844328540288015132e2822088c2e505e1))))) (q (q (q (ReplayFast.packedGroup 6 0xac00f823f251e05ba015c02b020a090c06b80110232103c0b7c16f059a363a0b7c3bd0796362a08ccdbd079635c2082c243020a035c0088d9707963aba082c0d70022090c16840f787860042073c3cd002100ae073809904ce00ac06b801103de1904311861f0c7e03dc75183d507a2363c758823909b615f4221402b81ae00441e5809901ae004432083bd078604147538d970dd600ac0298c1c820b035c00883c7077a02640f786410c46187c33d863f0c86041407b8d8b1c723aa411c84db2842147c2be8e4f034615ac38240f781ae00ac9ed40e78132035c00886410c46187c31f80e70dd603dc1e5802b023208e4029857d040a115c0078051082a00a430184a6823336041368d7c81cf035c00880e7077a03de71d826d1cd1039e71c826d1ccd035e01081ef0c8218fc321829504860a5c06b814302fe371c6b9816302b6093a06bc29504860a5c0f7863f0c86039c6bc80f7131e35d40b280d71b3604640c681bb09bd03de121823701ce35fc14a8d79052e07bc311861f0cf619dc31f9451033e0a7407b8d7502ca366c26f816f0a5606742bc8449119106766c7856b02a209e20b7cd7f0c82188c30f863f08be06746c740e7852a039c0b7419d8afa15ac125802882df18fc70d8357050d039e14a829703de19ec0b1816901ce06744c78dc481cf0a5414b816f02c6039c11e83b703de18fc321829d1bfa378c26f81990d721bec0d28119031a06ee9d08378834b039c31f8de1034a06ec1a58286853b19ec321898f05590a5e31f8087046e1904311861f00a2475c17082df009604a42bc42958c7e0da4143428d98aa31442e38c4c84fb1bfc00a41ef83de188c30f82370af9093e320863f0c8605fc6e241ef849e0adc320863f0c8609f401481ef001e039416a824919860a5418087370f3e1c8413b8099051a0d7c1c3837900290a36127827d05190a5612786430c8218fc072827d03de0b5466181f9051b190431f82490c7e00a4321864101ca488c39891d11ab2363455041ef802a09f412780210c8218fc0078aa109a60a341dc81ee851b0b5c164869a83df190431f800f0c4607bc15393dd129a3a7a0f7c67723da07ba13ec02100a2188c9ee824f0c8218fc00780150c921412127c63f05c20a1a106c5870023004c00841dd8ca21f120dec135012f0bac17e873300831d4c0de834e8023077404b8015208e0044020820ba6aa0bac33341dd9772005404b82bb08d6194c5c4804112ae1cfc3578ce90fb61fac8e582f31f12168c1aa41bd8e7e1d4c3f1920d21f6054c1a6922d1f120a8407684f904c102d60fc8e80812f02d404b805082730134a1081a2812f06f40c28096821714fc2ae820d1fe60fcc8984097812e042c09c82bf016a004c07481f103ba1fac36d8bb9058e2eaa0eec75725e904e605a8013012e042c09c80e8835b36340ee413983e2085458a8b4b083617dc36d4097816a004c0d687cf0f9a1ccc8e880150216025c09c8b97228607c49678c5d1b1a318a09cc53f049e178c967828d158d025e25f853f012e09f44cb9289014e04e49fc820b11f20834967427d9756121c91141ad8a7e02d404b80130c9a19949628015126604443f28139158e093c62c4139a92a265c3b78fd1094102d605a8c1b19be2b4c14a829718c2042c0f38b49035a0d34365875103e207e48e881391b1a09f214bcad3002a0a5c12781bc852f335c18f8bb71836070c14a810b066e337c329819710450a560c281bc852333ac00a428f8b520d5213ed2cf005107767c4922d085e0bac3ab873b0d5e0d341a79143241a03b40d481dc84f3290c13c8c6b00262efc9aa87310e6647443a9827c84f30c9413c802884fb24f467d922d069e3e24217834d01da06a414d821c84f333ec6718051021230820f6c23b03d909d67679142801b003477c4273801a2482130c00d1bbd093600692b8846b0034130421d801a4d5a077c00d01dd044e00681128413003493241e3801a4cca0eec00d2505075e006919c839f003436941cd801a1ed20c3c00d0da1059e006869c82bf0034925414d846a471a093c1671a56049c1928c7b02be32e40a68d191f7e0052093c1671a56057c0938cb882d7103c2048187121d057e0af8d2b02cf004c52b88e117a5057e52b816719ce004c5e9813508d6057c175865902a24d5490d87390dc61e143bf892482cf411c689415f94ae13442638d2b1a26411c673414d829a005467582b700260ed45e992b116bd05360a68d2b0b1e34a20a6cd29029a00549b785831a4105366948591197105160a2842f084246ea0a2d1b908464702091c4a902450306060826d04de3982060ce2f04d638ca05fc6770cf60dc48eb405b9c6a0c3402d4035809600d4a3c82030b0600a205bc61b26c5023e4c28cf2811709348ef81c3066e1a44045812b0346102c8ed84ed1a4d022e8ef81c3066e31440c187311a4e4a4c47f819f081613c2044c6531b49021e00a8087011228a40478a750026034c4ea81cf13d6022c0468a688117022451489d5066e1a44320945b14a9021e0448a290116004c4ea83350386021a049c1cd0925022e009808b13d629a40478a7501a6023606481248117024c04687312526057c009808b0026034c176808f14ea4f644f5408d83e2004c04680d2812707c400980d31e6e0224514809301470cd410f816a8127) (ReplayFast.packedGroup 6 0x2612007c005001203ec2e1801f0c8219dc31f84f70042148c00a80510a32183c09484d7001d0086320864300420e444864021803e19ec0028009048203ec00b828b0c82190c0108e871c8639bc134839116e9008600485150029002600f92a1017d001e3218142800b00140c88005003e5242002c007004200b40328005001200e42fd86410c4619dc31f8e2502d217dc12480871ec207bc24791d314d500e6004800700420194320864300f217ec6eb81430822016a004c02d0102019400280210c7e190c01d8e590012375c0a1803d032639043618dc080130024320863f049100260108005007600b404086230c7e158c7b08009007a375c01c84df06c63af201ec01f29161904321814300b6064c13380451b8100ee00385fb00c900e6320863f0c860a1c0e1817e800f026c31f8643041e007c010802d2916020403280050c8200e414c91d706960b1439482eb253249640cc807b000e00ec01f94831f82195c398873d06324b6c70a8dc71c3e050c199805a8073007ca458e5900720d0c7254039869600e403d86bb0d7a1cb43bb82c5018a111a01cc6410c8600ec01c803d1b9636bc716814300aa20f402d409b803e0084016948b0102019400291d706960d647258299058a1ca494c89b900f600ec6e786430286064c6dc4045807241144dc402d8042365c0168da308460112016c0810042365c0028d7f00d2019414c809b1b16028406b8d730c86050c0168d9f0022188c30f835b036e361a022c0a100ca00146bf82990042365c0788081088a1dd439682c50696475a016c42101de35e40c98d71008a00b206bc63f0c86028410780d7097e519406d91d3000a1904311861f0c7e170c075c5790491036e09a8a7a81af026c040801100420fb2050c065004217ec6cb409b8042365c03285fb013600846cb806501e201e46b8805f01ae00146bf829905861c9c93680a081af1904133826b03be360204dc09b0042365c2068d93083a01940028d7f053202042fd902a8137103403c805f0c82190c133838500f207c41c380211b2e0194320863f0c8617ec028820f1ad624ac6ac4081810200840b78d96810300840ce4079800a035a032c021003e3a0c6c183d90042007c7418d832916001404080650256091431f80870c86034c320862303e2012c1c88f610c9a261478640658042007c7418d832916020403c801f00ca36d203cc01f00423a0c6c1948b003e373404086410c7e190c0bf801f00f21ae437d86b30742026c6f4801f03b6385c0c481ab1c0d026e621801f01365142040c0790d6a49b400f80811b9a05a470b809ba4a639d2040c01f010240c46da40818c86050c00f93430326045c70b81631bd101e600f86410c8601e40cc89b900f638cc6da803b1b9a095c02d4079803e0f1473d4009800a008400f8d971cb23a0c720948b00f25212002c0090466026c0408004813700246c88233003e002433d828b0c8218fc0408cc2800b364400f86230c7e00142dd819e801308cc04d801f0012360c0108e8307b2158c71989090d761e94118409b803e00246c180211d060f6400880eb0ac619ec2fa8e8d1cf60f9c1198e33121200f435a8e0924da39fc2068db50526036c060809a81b716d421340098ac6036c00485fb00423abc1e5801107ce007ca4581a5007a066470486b51d7249b420694808013036c2b1802103460edc1198231003e522c2b187a30f4e49a435e807b033200240d287b91c7508c62ce859903df190c1c841a5846639020d1c011033b0f2c1ec8eae81b700846cb80db002205be1e18d8e81b718fc32180211b2e17ec10785630446036c0b7864d092d05be1db80211b2e17ec00f86410cf618fc321859d1ab21e8c93482331afa06949be82931b1e1034a1c8d9281b7008494340818c4601440028e008057160c1184021810205bc0ce802b01b60084543402b8c46187c1598577005505be31f864123ae004428e80db0c3e190c31280f9086a05bc375870f2722068c260815b02fe4f4412d8f5881f3190431f9277001d036e06d8081003e03e412241a39baa0f2c6b940f98c8218fc007822d0042113427240db8042020400f867b033a068c21a82b301f2036c14941bb8aaa38520d2cd7d0aaa362a07cc19d03460694159843507ba187c0dd84270b6e105c01080db81f2036a0ddc19d03460acc21a85c3097e020438481bb081603020ddc6410376474c5ba858f170506ee31f82230c862e1459282eb1075030600f80c11b6a36ac1348db0834b0acc23041a3833a020400f86230c3e19ec2bb81a31b220a2a0d1c081033a187c31185771c02007c320863f00a2109c661819f8b8a067a015c63f0c82007c311867b05560a2c2dd8051198600ac0cfce8d1c8a09a4738419d8102035a0c6c63f09ca138428885ca81af007c12240818c46187c31f8081081208cc2be80d70052129c21a890f046618fc30f86230afa035c0148289094d035e04082330c3e188c2be840900a2188c21685b88103020406b41198ad600a2082cdd50ad6372a06bc16f002100ae311863f1b2216ec2e2401f846e00ac311861f0afa007c1218d8e803f007c06b86410c7e003c301802b00220f0c1218d96803f08dc93b801f01ae0044320863f001e129c16c80290b262db2015c0d7002207bc31f83db07961384758401f81ae0044320864304ce)) (q (ReplayFast.packedGroup 6 0x5c444801f0032411c0de8b4c802f000c00c8689002e06fc19e812705f20d2c8ee807f062618c42368343007e0fbc3ae911b04760dca00fc1270096278400f808d003e012c4f08a4f030a4dec529401f94a219bc02589e1003200541b58125003e07e436582b7057e294c22c8da8803f012c4f08a4f003e06140f882c114a5012e00b8045867a01fc092402f81da087200cc02f0732006201fc017067a309c03f8354807b02441aa403b8b2a00e64588010805f0054001801700320cdc3488b02804f194c91681dd25661a0402e8318803300646938027030a345a013cc29002e00bc63c803916ba079c0134039824e0064693801317a207e420d86ff1a2100be0018c290032349c00b83370d1e26946928533005e2d7476e809f0e92170c3ce916b00220c7c5e881f91c1900be0018337134a0b7411794288033049c00b80191a2e07a40178d2516ba30a40098bd1006b0bb405d402f8032345c72a80030032345c337801703d22d74614801513c607c4009803517a100b62c880108033049c2c8801300222f4400c8b5d032a30a40178d25005a00d663c82bf0d9500be3b285e8805b000c00b866f13c6344200cc591002230a40098bd1002e079c688801918f1009e0098bd080431cc439991d10ea648b42a1834e802f005c4e4401d8712004200bc017026a009c010801d002a19340088ae3009225a47ad84cf15d20fbc5728f0d0daa07c472a8ae6804f037400ec02715d600840938011002a004c5498a83003a2ba4024934f15c602d456b401d8042049c008801526de2b94327801d156e17249bb40278042004400a8aeb26de245c0128ae915c6160c572402589b21a2410a89a2804300840098a9315d6193426886650f9e1dec01281351e1a48e40f8861b091a0e249678ae2804b2b94010858d15d500860108ae5004a2b8c0c2858b15d10096010858715c9008601080150d1225e2010c01509aa2b5c00b81350042214c04b81268043007455b401f949e3954528401d803a0c94575401d803a007c0518014803b007c093801d00262a0c54982eb02221d243f28aa70176472c7c482470b8625b4573401d864a2bac00e801f81ba2b8a00ec325003a349c0248d10803b2ba402881eb0215005e0098a92801f33840c28ce4801b004c5f440098e9e1e4c0e781d700d20c52003c0ed0352057a002c58b0b2a00a2001c6250c7e187c0028003000e12fc0049277001a00140019277000e18fc452823b094d003625c8487004a37746ea84d70041001e001801f0cee18240038003000a1904311861f0c7e003400780251bb608ec075400f800a0904001800524ee0f841f1801f0c8218fc124823b004a129c12e8dc91b6e374a006c00301f1001e001801f0cee18240038dfd003e3a1c0018ec50c82187c31f86250bee3ac425c92770ace00a412586c0800f001c0018005003e190433b863f0c1249dc0078009076e0f8400a84d30a2a012c00e80270bee003400b8e1e804f007c320863f1bd239ec12580218ace00a2006c01d000a00346f98df9047607446f2400d8c7e1904025824b001a00a42b38ea2803b000c002801f1d1a3b046ff8e291d6a03c420f81a70476512c72e4017800a3894710841f06ea159c12081bb1179003603385f7053603b40d382351d5e108c006400f81fe14441d24007800a001c00783e30319003e30f86251bfa12dc76180031d8a3ac493b800e8013000c00f86770c1203e2003c009002e00742e58006803b000c00f83b71cf63ad46f98eb31d5e05142fb829b00ce06bc00640179d62002600185cb24ee00247628dfd1d86003e24e856704f100262e5863f09be172c00386770a56000c93b85cb000a18fc11d84a7005217ac33287d50d5a00e2003c63f09c1000e0028241000e0014004801f0cee0f8c30783e100061904311861f0c7e0d6c1244009801e0014004823b002d00262438003801e0014001823b0012005e72d86230c3e18fc758857d023100260018005000e0f8c1f080170c86050c00481930831005e002823b000e003c311861f0c7e376c1f183e106b604140144003897e001c002801f0cf618fc321801d0526000c0a18477010600841b19393018213fc00b85248043001c002867b0c86020c908802f02864e047ef804f003e0a4c25f861f0c7e047406380170182475c3e5875e8007007c33d801d0526001c00780050c82188c31f80030ebe4e4c11d8d891ec2330a00ec63f001e021c25f8007000a007c32086230476007404e8021004e37246e68555040613146c4808f1ab23d842fd8289121e102c6eb40278c86009c0044021800a190c6e98027004a387c0b28df0803b001411d84bf001e007c32086230c3e19dc31f86430d9a183c2be8035005214b401381048007007c6e48dcd04de000a003c01d0022003c002801f0c8219ec33b863f0c860904026814705262f8c00381711b923734137823b004205243ee401d801e001400f867b0c7e190c07d824124020214026801d00a60a4c01081c901820abc12f85b5082d008600f867b0526190431f8dc91b9a374c001855504de2dca007c0090362003c016800500e619043218391004229ac5f4813502ee1ba496a4039800a365400281b100e6007c32086230c3e19dc31f83e30c1e0d6c1248177009500b62e191d3001e008625f86410c3e190c31283910966) (q (ReplayFast.packedGroup 6 0xc9407740b7816e41d2043d2b5030100661928691010e004c18880ff061602d409a801881af035c87a80bd1e55035e07b80bf1e4d034605f80f701a1033e59780f71af5033645987e48193004c5d040c78052083401940c180c237d2008c3bf002101d603a8010817f0f6400840bd8796004205dc3bd002102ae1ea8010814713340084095898e0042049c3a30021003e279800e80db0fe400740618802003a024c4e7001d00c623d800e80570adc071401b8ce2003a00cc0e9004e083c02780c0800b01240758005006600ac0788019004e02ec05f803105da0ec414085c3048e4ec427b806c8033001400d80be800b0124075801900ee001200dc01501e200c405d801b005200cc29982ed009203ac2c880110856028c23586510dce1f944334049802a0ed400cc0bb01e200640138109017d006600c803301f600c406480be8063004c0554019802a03c402480eb000a4b3c29e80310ab6024c08080bb00c20fbc01380191d3901860788015009203ac00292c50a7a4b3c0188095260618b4131855b017a13b4a2f8061019a1f0428b85190a22021ca1a816080c31c240304031809200c205ec36f131e13cc05e84f0812714040494005802a001438b821501e500160028010812719c423988910cbe024c27640af86a60042041c659036501460be800e804f25fc02880df0106035c0638015004e0adc15f8ceb01b9009e17780af00a2037c1a687530eaa1d44674874123a2009c0434083819e014406f81e7018d006600c80828067006401940538032014a085c0190519041600c8cc28117006404540878032021a080c01904a903fe00c81c881f700645454029803200a207cc019278903c600c8aea81df00645f140eb80322c32074c0191725037e00c8c9a81bb00646b540db80322e0206bc01916fd031e00c8c4c818b006462840c180322ff205fc019156102ee00c8b10815f00646b640ab80322a7a051c01915b9014600c8b0b015e0064585801900a2070c6a0405180320cdc009835516fe014401981f9189a0bb46b6819725861cfc3f187312526009c043405180323134009835512fe00540e180491ad635b4329833705da065c39f87e3062e36347c4822310ba00a2025c01917022dfc2e38b84807b00645fe804b041d00ee277800e80734e8c0074025867a02cc482928501560b644cd401f81da0a6c00f401980a2006407481f10076450c39d87d722da00e200cc03b05d200f400c8025099e028c092401985d2006401d403d807a005434880b500a100f601d82e916022734323812e8077004c01e8013017e04fc01d82e9017502fe1748015009202ee006801301462e3203fc07f002902d619b808e8147003c084805081072a2c3628b0a806700cc68b404796ae43ea019caff00262f9c0418c8f1aba30fc0f38b73008e463c0098be713120bb40198d55017635642038290806700cc023cd5d19e630fc328801317ce011c34180a30fc5011e0098be705da19444c184f709f602d43998ce905fa0bec195832d021a011c0ea817902f613bc27886ef08d2059c96f853b0802355205ac4fb09f2020c647865100262f9c4c187530fc60d3c1a6868101da0a6c13081cd0d4602d409a888a816b06c427b93a309f6004c5f382ed0ca205e40bd836108e2076417e9345048e1cc419e86a10f2e04f202dc68f00b5020e69983370d22020a057c3110029029e053800e814730fc3998183026a29a202ec77d274214fc02e4085923a0914108808481430cf4a00405f80be1bac60e409f89b245e407e83b2813b279407e89e880d707e4109403580d631bc01a8c69013a23f404f80110b0e09e40da8c7318da300400a83b5124e02bc598409f850a0052035c01514360274344806b0022004c5cc803518d249ac0fc8ab51662003c338807280d700d4634809d002a4dbc2c18278806b004c5cc806b156a06146378c6d18e607a45988035180101ae04e81850a7e19bc00a836b0d12003c0f292cf00d502766388a1b05d231a40098b990c9a014472a81f11501026e9b782788007000c0a5409380060782048c0030d2d023e0018488810b000c13f40838006516a040c00306ed01fe0018fd880f7000c34f4079800650da039c00323b90196001839c80bb000c9d6405b800619f202ac6591151014e6b78c5517fa35745c28d6d0a66060c39b872103f2024a012c019004a099c3f891cd0fae1d5c3e6873d23a22074510922d035a4c641a6829904e5009600c91cd0fae1d5c3e691d10fe220744f28a21245a0d348e9904d03520af415c801f885e098200cc8e114d5003e007801f00262e6c1758127143a0064632921b0e7e077200cc01f001e00648238c74803f0c9400c400f8026003c00c801f179207f40078053177611ac012801101a6131c0a88659003e2f240c28bcf17960e8c09384a30f123632029c019208e003c5e3402580320404007801f17921c5c0078bbb003e2f2400c8185179e034c0a884c5002a009426c8b19047a056c845404f85de02ea00fc013003e00640078bcf0b062f2c00a936f0059012e2e38354803f00540938653124e037c67540178b160042007c019002a1a2400f804b002e049c09a935500c61ccc01080690ea6135404b834d057e003a025c017024e007c00c81f9002a1a24935801109b200848af403f85d61cd200bc015024e) (ReplayFast.packedGroup 6 0x166063820680171cfc3a0873319d21d5413a40018b9e17242e18001001604e408f80fe8017061408693a701e5001e09f81850289000617585c90bae193c00380670002002c05c94311c9a1d0410087550e0223541a640078b920bac2ea85d70c9e001c2b4920c800f1abc3a087eb0eaa1a0c1a78007069900ae1f380988007067406480eb02aa000c09781a3030602c40368d95019e00ac2a2808f00b20182032c0e300bf03dc05f8eee80b3019402c8283040900ae0648003031204bc1a481a302aa060c0ce806d22ba1bac6ca819302ce1454058815b00de33ac981802b00b211f2015c05f005501be0018eba8057004c67585ed04a21bd412f814322121b1c81c90372052038c7f7842f0bea0a6c0d7802b02bd01b60aa80c9000604bc0c181a301324a7403680e701764642036d18901ee461201dc03b01ce02ac7b4403ba31202fc7b14003802a031c00180c90a3e14540aa818300da039c01d406d818e01b407b803a80db031c8c24003802a0704064851f02aa060c0ce80eb22ba01b4001881b00dd01b61a280730166017c36b4003819203ac001808700c9000e0aa8015033a060c06480130e1e147c28a800300da068420a80d9045a19d403c857d0c6e1b82001c155002a060c0ce86eb068a03246ca92450006109c12f82a30109000e0c58155002a06740c186eb248a01fc064851f22ba36540e0816702b606c403e823701be000c2bd407d8dd649140098345284a1c3c042822302f2004c07a807d01860d3c3a987510e6647449aa8355164e4ce4591406d82aa00540ce8183068a032428f915d0682004c375870f05ee03c433a806d012103c60bd81a1010f103404340c381f603cc08080f105d6030a07ac0c701a60494884896101f1019607a806504f5044e113829b1075027e298809f03ea07ec076811303f20bac32981a700d250c4110873f09064b7a0d3c0ed013e06a4175815f039a363437d87e30fca06e43998741126d044e0d482eb0ca610bc7c487e30fca1ccc96f874124464f3c0ae81130df2076a04fc53105d6194c9a6922d043241d485692b703ea07e40fd87e3044e069c076873324461c94089872907e1007e01f934d1c9a106c36d81a900ce007a04cc099013d02860ba948913bd00960598333014200920d5c1630a5103260aa8165017b058c00a40b182aa4cb204fc0b11ee602f48d4407b8e1e0c1c03d4005800a0322045c09f011506960da808a834700143e1419f800a09c20cec1fd01150666115808a814b02940454197800a3c1a0cac0051585064e00287f6832350cc045418d8cda022a08fc11f0115062600286a88207040c0454183a6da022a0c0d36b011505fe9b7808a82fb2664045417b86d6022a0bbcd99011505c6919808a82df001419f416d89b2022a0b3c4d50115059690f808a82c71a2404541618cd2022a0aac65b0115052e0028c8a8293001455d4147800a203a01ac005006905160028900827f0014485413d800a2a3209cc005191904ce0028c7c825f00140e54129800a2882093c0051385048e0028a2682430014512411d800a28aa08dc005174104660028ba4822f00145cf4111800a2e9a086c0051931042e0028abc821300145114105800a3222080c005162503fe0028b3481f7001459e40f9800a276a079c005167103c60028b3681df001464b40eb8cd6022a074c005181503960028c068137022c823809a81c700141a1903281bf001457d40dd811604844bd40db83da022a007c013001e0052024c08b0d120552021d0470115003e045904701a6036c051804301ba031c00c9093001e014401d851521ce058c0ae8f69242240ca01dc08b0d120122007c08b01a6036c05180dd018e00648498689218a06ac3798673001e00ec024c0df0a5500ee0249197084a4642007c08b0086034c06d80a301ba031c00c9093003619a4329803b001e13dc28a83ef0d06439c8c887e302c6057405d877b0f563da48199189091a090c0a3811b1fbe017430b8da902da0a3a00ccc4320160062021c0050286036c06980e302b6166c0e3825904860134120823b1906010c6f380d2808742247da906d20ee427c0e9801d0085038e0698a9102a2056c84940dfa32202ec05e91891b2a3da206ec0c7233d036e04580d30d1213644bc83eb0476031c8cf9137098a09e42b59190818f00141a140c5963e09945f040b594d6160c53d40b1815602ec7bd4099817e039c07b8f70800b001400a408b802a0014143408188d61944350406b8e2e0e4c518801480c3018420a405b80c215146fa85bf0b86091c10d4053848e1514053404b89ee00e201ec01500360202019c13312ad00a61758653053d009e030800e8033048c01d400580d6001400c91df066e070c19286910616022c0e2845302720f3c749802d0065006627b800500260c9400c869100d60cdc18880b50f96009c95a805b1d2600cc0298029009600f424a810a8053009c9a8868501f246dc3f14005859e0c94002844d01ba00a419280050c4210ec05840059fd60012035c325000900a6192806b00521a4404c80170e2e0e4c1bc8df71811026617082d501b6004c1078029059e006496280c527b60fdc01384ab0a6a124a035c32505aa0b8415b8013006600a400c80c7020a03940fc911d00d61cdc1c3872104ee02641bc40dda3be001200cc0130032)))) (q (q (ReplayFast.packedGroup 6 0x8e069800d030a05d400c9117124e11643318ceb23ee058412180c70eba00ec03c8953042e001a00cc015001f06640064007808600ac06786eb00f605640144005801a034c0038015001e040400b8117008600d41068005034a0d54054819e800f00540b180d302da06340118011000d005e0c2800c801f003401e813c801b004c006800f002e00540b1802d0032099406989ed057e1b6c0f88e5514ee1c0c0924019802e003400980d3003207c400f4019802600340078017002a010c01680310032034c72a8033137e4dec4e840339caa010c01987fd1006025c1ff815b02561574028807080670afc9bd8929104e015200cc0d313be0b049bd81f1003100c6007801502c60992016c00d002a010c523846b14f61944414801301a6005c00782eb003e398c0204017801e003400b821f024e009e0c88014802f00340a38123023a003c07c8127024a0ffc027803100a2009c090400f802a005c007800d0026034c016803314d600e409289ed05da0afc05a81f9015a29c40a6805314ed00b60948583021205fc016403982c60cf407e8313030500ce006801301a6003c00b82eb0ca6011401c82bf25ca015c0198a6300b6049201cc09d02fe114c0b680dd13cd00ce4f2937b14c9005e007800d0026034c53d8123008a299c09189e903f2007a004d22300c61cc439991d10e7a1d4c7c4922d279e0d341a78001085e0a6c0d780ed049a00248de85d8801f003400980d30fea049c4eb89d3139a005402189c7012e022c01b80fc801b004c00781350019003e0068487001d00462628034801f031c007801502da0044036815b036242540a88023178a2f0c4bd809a802300540c0800f801a00540b180430146003c0088151002e00cc5fd40178022005402180a3001e003401c815b022205445ca80c705de011c2fd8017212500e60088151002a010c051800f02c60034019c0b709ee056c2958017818e4154847816901763c14366908c8023005402180a3001e00340958bc3002e056c13c8035005a2ef406d80770f8e041c15f8b16801f00540218003001e004400b8bf0802300540218003001e06c40088001000a09e40ff8b8e8023000c0d880171cfa0012007cbfb17da2f0c000809302a2033484e400d802a010c008800d0026058c00d815b001e01cc548400f803605440b18073018e050c7f7400d801a00440098b91002200340098b23001e01b45e1400f85de11ac01980a90106091c1aa852f014d0036009800d001e00440248117163a2fa415f801500ae00e2024c583002a00e60b6817f17e2046c01bc453009100360078013002200b40068117163a194c9bd82bf25de0d5402b85c301822f82011c1510069003e009806b0022008c01b80150086003c5938bc5057e054402583551caa00e402c823d01c61adc844404b857e1c0c5ca400f8022008c01b80150086003c02c83550146012a02cc43f0cde1f4c72a8241015e017c0b08fdf00b9012e9bd8881162e29fc1ff8151009602da007c011004600dc00a8163001e00e41aa8551033a4dec00b80c480731f4c29f819d02d500de0088023002e067408d4023802a010c008803702da004c0114037808600440098bfb17862e44051846b018e05449b282ef0106056c27b8a9d0a5e3fbc01c89b6805f01b4129803480230044398935480230044175873d002a010c87d80348023488c39887330e7a1d4c008802f24461cc400884c50146005423f80430306026c924862b263a33d2017c115279d004691187330ea61ce43bf87310e7a0bac00d801502c6010c008848d0c2611aca18802115be341403992f516a5008691187330ea61cc439e91d1279e018c9168f89029e10bc150834d005e0d3a008c0150086488c39891d10e760bac1c38481004205840b6801d002200dc03186531f12088c30e85c3000214bc2bc8278806f005402181631a0a33d401b82e70ac1004639c86ad0e621e0c0a88659094600440b94021802a058c91187310e7a0bac010816502aa18ac87d8015008609e42ad924919e9015627b803907fd00de67a826516a500a6014805f04b100a606b80d10275006672a8a448003004c00c80010b9204640ba85c30c1208dc02c401980da000400980d3005217242b185c304fa2f0c00a8151012a024c05b88b309ee1d541a781b10356006401b831c8053000400985c90b8601b40be801502da008e0698bc302a21314003c15b018e4252000c56900020bac2eb8007241a00a439f87410e661d548a1809f0699001e000853105d6193c18b873f25be11ac03740018ad201a403085c30002172409c85cf029604a40ba8609046e090c11e80070baa175c2b38565220a07dc0f9802302060154037c03500db010c00a405585d6193c02a873f01c2453c96f807509f611bc2388208804704e4011813280d301842e485cf030a04342e1896d048e01a43989293239603a2034c0d5228501862e785c900c201b4175873105ca1cf4034920c80db06148a181f11caa4d5453940698c9e175c2ea800100d215b4112806d279e1d543f2834f069a48b415e81a905d601bc91187310d42126410e406f82ba0982036c2eb0e7e1abc3a0873325be1fac3aa91432446043c916834f069a07dc0d482bd03c608243c8846f09f9018600082eb0b92170c030920d0e82002c3aa8c3d069a05d447540618446) (ReplayFast.packedGroup 4 0x340d28195021614cc0cb82eb0031008e0118003001a0694012401985fa01b400c4025801a00440028025005a001407c808d0241009605e83b529120092016c2eb005d008e000800501ca0bb407781090ca604d49aa888b044207643988e850e7a1c1c2318318802304a40068015000204140aa801102ee001409a800302ce25540658034803300d40408730802312fc0b8400180220834008800500320034011846b0a6200042358f8b045227b2000c00125824dfa011c175031a292c000841b03f2028200cc00d02ea0634002820b006a00640ba818d033233b2008c00d02ea005c0028023031a0044016820b19ea006401a402d8cae0bac5358129103a290400091f31f1220ec089846b0fc61f943f5822525821ccc3a087870eae14dc2b7922302a60d3c24f8137026203b427c820880230bac00684bf002229ac0948a41060a29643a887c88023004400c84c519e9008e01680a3004500b600282eb002e29ac0948001083647cc7c4883b03e20adc3f187eb04461ccc3ab824524460d3c026812b22f206c40cd817901120492011c005002e008c016806d19e900b60028023003201ba011c65705d611ac0a880932436050200cc00106b9001600a80230286010c069800d00320014493845919d6170c0ad8243005201940d88e7d0259)) (q (ReplayFast.packedGroup 3 0x54021800b13da082c5a9400b85d607e43d08c4f14ee340400590fa8037001400880010036008c4bb802114c5008e00d800500220bac011934d0db6106c01f91bd1c9a450c0d4842f053603b40338731030e1cf43c981572419008e00281f903e2004400d8019018e008c01383f51209008e0008005111e279c010c1350041006e00c800500023544538801d26aa028c09a87370e721e7c3bf801b091a185c013855703f22dea00cc0190019008604b80208033005400c8459000233ac121818f0286019200cc003002a11640218ceb0486050c01580cf0dd601fc0ac8029014a099c0b74011802200040118149000a) (q (ReplayFast.packedGroup 2 0x40018007002a05b401b40078006003c69e400582fe0052000c0130001000e0098017002a001400d800d00060554008804308b233ac4aa82b7048613dc0038a6b12522902002c00d003200f4008800b001a001400a85f3003a07e40048135003d00762f980a5026a0022005c01b001a069400e80050022) (ReplayFast.packedGroup 0 0x98001002e0042000c003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34502 : (runProg 6 (evenMask 217) (s34502,get4 s34502 0) p34502).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3981 := (m.poolC true [11, 21] [2] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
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
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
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
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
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
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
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
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h31 h42 h46 h52 h64 h76 h79 h84 h92 h93 h99 h102 h106 h116 h118 h127
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u91 := (R u27 Z1341 27)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have good : Claims4 f s34502 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3983 u76 76),Z7069,(R u1 Z3 1)⟩,⟨(R Z887 u20 20),(R (R Z4798 u76 76) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 Z1905 102),(R Z5512 u93 93),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2913,Z6232,Z2913,Z2913⟩⟩,⟨⟨(R u84 Z183 84),Z4192,Z7232,(R u84 Z183 84)⟩,⟨Z1108,(R Z4925 u14 14),Z1108,Z1108⟩,⟨(R u46 (R u42 Z2141 42) 46),(R Z5634 u48 48),(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),Z6512,(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),Z4445,Z7480,(R u71 Z368 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5046 u14 14) u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2428,(R Z5813 u127 127),Z2428,Z2428⟩,⟨Z3491,Z6752,Z3491,Z3491⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),Z4683,Z7723,(R (R Z649 u79 79) u93 93)⟩,⟨(R u65 Z1695 65),Z5310,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2665 u99 99),Z5982,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3715,(R Z6868 u99 99),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4027 u76 76),Z7107,(R u65 Z24 65)⟩,⟨Z915,(R Z4832 u76 76),Z915,Z915⟩,⟨(R u7 Z1986 7),(R Z5554 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2950 121),(R Z6322 u99 99),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z4262,Z7269,(R (R Z271 u14 14) u38 38)⟩,⟨(R u7 Z1148 7),(R (R Z4951 u14 14) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2212,(R Z5672 u45 45),Z2212,Z2212⟩,⟨Z3323,(R Z6600 u31 31),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z427 65),(R Z4482 u45 45),Z7552,(R u65 Z427 65)⟩,⟨(R u92 Z1433 92),Z5204,(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨Z2499,(R (R Z5831 u45 45) u127 127),Z2499,Z2499⟩,⟨Z3531,Z6782,Z3531,Z3531⟩⟩,⟨⟨(R Z703 u110 110),(R Z4706 u127 127),(R Z7790 u31 31),(R Z703 u110 110)⟩,⟨Z1771,Z5347,Z1771,Z1771⟩,⟨Z2719,Z6020,Z2719,Z2719⟩,⟨Z3783,Z6895,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4060 u14 14),(R Z7154 u99 99),(R u1 Z40 1)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R Z4870 u76 76),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R (R Z2051 u38 38) u48 48),(R (R Z5576 u93 93) u127 127),(R (R Z2051 u38 38) u48 48),(R (R Z2051 u38 38) u48 48)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6382,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z310 7),Z4299,Z7347,(R u7 Z310 7)⟩,⟨(R Z1203 u20 20),(R Z4989 u14 14),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u42 Z2244 42),(R (R Z5692 u48 48) u127 127),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3373,Z6686,Z3373,Z3373⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4603,(R Z7613 u99 99),(R (R Z488 u76 76) u106 106)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u93 93),(R Z5251 u48 48),(R (R (R Z1600 u79 79) u91 91) u93 93),(R (R (R Z1600 u79 79) u91 91) u93 93)⟩,⟨(R u121 Z2541 121),(R Z5848 u48 48),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3575,Z6810,Z3575,Z3575⟩⟩,⟨⟨Z799,(R (R (R Z4737 u14 14) u76 76) u93 93),(R Z7831 u99 99),Z799⟩,⟨Z1823,Z5386,Z1823,Z1823⟩,⟨Z2771,Z6082,Z2771,Z2771⟩,⟨Z3833,Z6959,Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z87,(R Z4099 u14 14),Z7201,Z87⟩,⟨(R Z1073 u93 93),(R (R (R Z4888 u48 48) u76 76) u127 127),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2074,Z5596,Z2074,Z2074⟩,⟨Z3071,Z6450,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z336 7),(R Z4397 u93 93),Z7438,(R u7 Z336 7)⟩,⟨(R u84 Z1226 84),(R (R (R Z5029 u14 14) u45 45) u48 48),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z5790 u45 45),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3430,Z6733,Z3430,Z3430⟩⟩,⟨⟨Z550,(R Z4654 u48 48),(R Z7668 u99 99),Z550⟩,⟨Z1642,(R Z5292 u48 48),Z1642,Z1642⟩,⟨(R (R Z2612 u116 116) u118 118),Z5864,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3645,Z6835,Z3645,Z3645⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4776 u45 45) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1859,Z5403,Z1859,Z1859⟩,⟨Z2857,Z6170,Z2857,Z2857⟩,⟨Z3881,Z7022,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3995 u76 76) u93 93),(R Z7075 u99 99),(R u1 Z7 1)⟩,⟨(R u84 Z891 84),(R (R (R Z4818 u45 45) u76 76) u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u102 Z1951 102),(R Z5517 u93 93),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R (R Z2926 u116 116) u118 118),Z6252,(R (R Z2926 u116 116) u118 118),(R (R Z2926 u116 116) u118 118)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4221 u45 45),Z7243,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1119,(R Z4934 u14 14),Z1119,Z1119⟩,⟨(R u42 Z2151 42),Z5638,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u126 Z3302 126),Z6520,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z387,Z4456,(R Z7503 u31 31),Z387⟩,⟨(R u92 Z1325 92),(R Z5051 u14 14),(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨(R Z2449 u79 79),(R (R Z5817 u45 45) u48 48),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3501,(R Z6757 u99 99),Z3501,Z3501⟩⟩,⟨⟨Z680,Z4688,(R Z7771 u31 31),Z680⟩,⟨(R u42 Z1726 42),(R Z5328 u93 93),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u52 Z2671 52),(R Z5996 u31 31),(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3722,Z6878,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4037 u76 76),(R Z7119 u31 31),(R u65 Z28 65)⟩,⟨(R Z940 u20 20),(R Z4836 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1993 7),(R (R Z5564 u45 45) u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2954 121),Z6346,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u102 Z288 102),Z4268,(R Z7275 u99 99),(R u102 Z288 102)⟩,⟨(R u71 Z1165 71),(R (R (R Z4972 u14 14) u48 48) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2219,Z5676,Z2219,Z2219⟩,⟨Z3328,Z6614,Z3328,Z3328⟩⟩,⟨⟨Z436,Z4495,(R Z7571 u99 99),Z436⟩,⟨Z1464,(R (R Z5227 u45 45) u93 93),Z1464,Z1464⟩,⟨(R Z2503 u110 110),(R (R Z5836 u45 45) u127 127),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3547,Z6787,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z714 7),Z4712,(R Z7798 u99 99),(R u7 Z714 7)⟩,⟨Z1779,Z5354,Z1779,Z1779⟩,⟨(R (R Z2740 u54 54) u61 61),Z6032,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3801,Z6900,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4071 u14 14),Z7160,(R u1 Z44 1)⟩,⟨Z1025,(R Z4874 u76 76),Z1025,Z1025⟩,⟨(R (R Z2056 u38 38) u48 48),(R (R Z5580 u93 93) u127 127),(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,⟨(R u57 Z3020 57),Z6408,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4304,(R Z7377 u99 99),(R u71 Z318 71)⟩,⟨(R u84 Z1209 84),(R (R Z4995 u14 14) u48 48),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2252,Z5696,Z2252,Z2252⟩,⟨Z3382,Z6714,Z3382,Z3382⟩⟩,⟨⟨(R (R Z492 u76 76) u106 106),(R Z4618 u127 127),Z7622,(R (R Z492 u76 76) u106 106)⟩,⟨(R (R (R (R Z1605 u79 79) u91 91) u93 93) u127 127),Z5256,(R (R (R (R Z1605 u79 79) u91 91) u93 93) u127 127),(R (R (R (R Z1605 u79 79) u91 91) u93 93) u127 127)⟩,⟨(R u121 Z2548 121),(R (R Z5852 u48 48) u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3593,Z6814,Z3593,Z3593⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R (R (R Z4743 u14 14) u45 45) u76 76),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1827,(R Z5391 u45 45),Z1827,Z1827⟩,⟨Z2830,Z6114,Z2830,Z2830⟩,⟨Z3841,Z6968,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4104 u14 14),(R Z7208 u99 99),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1077,(R Z4892 u76 76),Z1077,Z1077⟩,⟨Z2083,Z5619,Z2083,Z2083⟩,⟨(R u92 Z3107 92),(R Z6466 u99 99),(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4407 u93 93),(R Z7457 u31 31),(R u7 Z340 7)⟩,⟨Z1235,(R (R Z5033 u14 14) u45 45),Z1235,Z1235⟩,⟨Z2334,(R Z5798 u48 48),Z2334,Z2334⟩,⟨Z3439,Z6737,Z3439,Z3439⟩⟩,⟨⟨Z557,(R Z4660 u48 48),Z7674,Z557⟩,⟨(R u92 Z1649 92),(R Z5296 u48 48),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨(R u52 Z2620 52),(R Z5868 u127 127),(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3661,(R Z6851 u31 31),Z3661,Z3661⟩⟩,⟨⟨(R u65 Z853 65),(R Z4781 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1868 u99 99) u116 116),(R Z5407 u127 127),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R Z2872 u127 127),Z6190,(R Z2872 u127 127),(R Z2872 u127 127)⟩,⟨Z3885,Z7040,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4001 u76 76),Z7079,(R u1 Z16 1)⟩,⟨(R u84 Z901 84),(R (R Z4822 u76 76) u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),(R Z5523 u93 93),(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,⟨(R u57 Z2939 57),Z6276,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4235,(R Z7259 u31 31),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1127 u118 118),(R Z4943 u14 14),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2194,Z5643,Z2194,Z2194⟩,⟨(R u126 Z3306 126),(R Z6572 u31 31),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4462,(R Z7533 u31 31),(R u1 Z398 1)⟩,⟨(R u27 Z1355 27),(R (R Z5056 u14 14) u127 127),(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨Z2485,(R (R Z5821 u45 45) u48 48),Z2485,Z2485⟩,⟨Z3517,Z6761,Z3517,Z3517⟩⟩,⟨⟨Z686,Z4696,(R (R Z7777 u31 31) u99 99),Z686⟩,⟨(R u102 Z1744 102),(R Z5337 u93 93),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u52 Z2678 52),(R Z6004 u99 99),(R u52 Z2678 52),(R u52 Z2678 52)⟩,⟨Z3754,Z6886,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4042 u76 76),(R Z7139 u31 31),(R u65 Z32 65)⟩,⟨(R u84 Z997 84),(R (R Z4842 u48 48) u76 76),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u71 Z2007 71),(R (R Z5568 u48 48) u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2958 121),Z6356,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4286 u48 48),Z7284,(R u102 Z292 102)⟩,⟨(R u71 Z1172 71),(R (R Z4977 u14 14) u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2234,(R (R Z5680 u45 45) u48 48),Z2234,Z2234⟩,⟨Z3341,(R Z6638 u99 99),Z3341,Z3341⟩⟩,⟨⟨(R u42 Z450 42),Z4503,Z7582,(R u42 Z450 42)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5238,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2509 57),(R Z5840 u48 48),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3563,Z6794,Z3563,Z3563⟩⟩,⟨⟨Z758,Z4722,(R Z7818 u99 99),Z758⟩,⟨Z1789,Z5358,Z1789,Z1789⟩,⟨(R Z2745 u61 61),Z6054,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3809,(R Z6910 u99 99),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4088 u14 14),Z7189,(R u65 Z64 65)⟩,⟨Z1046,(R (R Z4879 u45 45) u76 76),Z1046,Z1046⟩,⟨Z2061,(R Z5584 u93 93),Z2061,Z2061⟩,⟨(R u57 Z3030 57),(R Z6422 u99 99),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4372 u93 93),Z7405,(R u71 Z325 71)⟩,⟨(R u84 Z1215 84),(R Z4999 u14 14),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2262,Z5700,Z2262,Z2262⟩,⟨Z3388,Z6719,Z3388,Z3388⟩⟩,⟨⟨(R u27 Z503 27),(R Z4631 u45 45),(R Z7634 u31 31),(R u27 Z503 27)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5283,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2560,(R Z5856 u127 127),Z2560,Z2560⟩,⟨Z3614,(R Z6820 u31 31),Z3614,Z3614⟩⟩,⟨⟨Z811,(R (R Z4747 u14 14) u76 76),Z811,Z811⟩,⟨(R u52 Z1832 52),(R Z5395 u45 45),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2839,(R Z6136 u31 31),Z2839,Z2839⟩,⟨Z3860,Z6986,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4111 u14 14),(R Z7218 u31 31),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4897 u76 76) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u57 Z2099 57),Z5623,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6490,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4414 u93 93),Z7465,(R u7 Z344 7)⟩,⟨(R u57 (R u27 Z1250 27) 57),(R (R Z5037 u14 14) u48 48),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R Z2345 u110 110),Z5804,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3446,Z6742,Z3446,Z3446⟩⟩,⟨⟨(R Z569 u28 28),(R Z4666 u48 48),(R Z7699 u31 31),(R Z569 u28 28)⟩,⟨Z1656,Z5300,Z1656,Z1656⟩,⟨Z2632,Z5954,Z2632,Z2632⟩,⟨Z3689,(R Z6856 u99 99),Z3689,Z3689⟩⟩,⟨⟨Z864,(R Z4787 u76 76),Z864,Z864⟩,⟨Z1883,(R Z5411 u127 127),Z1883,Z1883⟩,⟨(R Z2877 u127 127),Z6202,(R Z2877 u127 127),(R Z2877 u127 127)⟩,⟨(R Z3947 u48 48),(R Z7046 u99 99),(R Z3947 u48 48),(R Z3947 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4020 u45 45) u76 76),Z7089,(R u65 Z20 65)⟩,⟨(R u84 Z905 84),(R Z4826 u76 76),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),(R Z5529 u93 93),(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,⟨(R u57 Z2946 57),Z6308,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z247,Z4247,(R Z7264 u31 31),Z247⟩,⟨(R u7 Z1135 7),(R Z4947 u14 14),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2202,Z5647,Z2202,Z2202⟩,⟨Z3319,(R Z6584 u31 31),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z418 65),(R Z4468 u127 127),(R Z7546 u99 99),(R u65 Z418 65)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u31 31),(R Z5200 u45 45),(R (R (R u27 Z1364 27) u28 28) u31 31),(R (R (R u27 Z1364 27) u28 28) u31 31)⟩,⟨Z2489,(R (R Z5827 u45 45) u127 127),Z2489,Z2489⟩,⟨Z3524,Z6773,Z3524,Z3524⟩⟩,⟨⟨Z695,Z4700,(R Z7783 u31 31),Z695⟩,⟨(R u102 Z1757 102),Z5343,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u52 (R Z2689 u20 20) 52),Z6012,(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩,⟨Z3775,Z6890,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4055 u14 14),(R Z7144 u31 31),(R u1 Z36 1)⟩,⟨(R u84 Z1002 84),(R Z4846 u76 76),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2019 71),(R Z5572 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2962 121),Z6370,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z303 7),Z4294,(R Z7323 u31 31),(R u7 Z303 7)⟩,⟨Z1184,(R (R Z4984 u14 14) u48 48),Z1184,Z1184⟩,⟨(R Z2239 u99 99),(R (R Z5686 u45 45) u127 127),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3355,Z6654,Z3355,Z3355⟩⟩,⟨⟨(R Z461 u14 14),(R Z4594 u48 48),(R Z7601 u31 31),(R Z461 u14 14)⟩,⟨(R u126 Z1544 126),Z5244,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u57 Z2522 57),(R Z5844 u48 48),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3569,Z6800,Z3569,Z3569⟩⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R Z4728 u127 127),(R Z7824 u99 99),(R (R Z780 u14 14) u48 48)⟩,⟨Z1819,(R Z5362 u127 127),Z1819,Z1819⟩,⟨(R Z2766 u118 118),(R Z6066 u31 31),(R Z2766 u118 118),(R Z2766 u118 118)⟩,⟨Z3824,(R Z6939 u99 99),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4093 u14 14) u48 48),Z7196,(R u65 Z68 65)⟩,⟨Z1056,(R (R Z4883 u48 48) u76 76),Z1056,Z1056⟩,⟨(R u102 Z2070 102),(R Z5590 u45 45),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u57 (R u27 Z3034 27) 57),Z6430,(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4393 u48 48) u93 93),Z7420,(R u71 Z332 71)⟩,⟨(R u84 Z1221 84),(R (R Z5022 u14 14) u48 48),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2285,(R Z5704 u127 127),Z2285,Z2285⟩,⟨Z3424,Z6725,Z3424,Z3424⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z4643 u45 45),(R Z7656 u31 31),(R (R Z541 u76 76) u79 79)⟩,⟨(R u92 Z1638 92),(R Z5287 u45 45),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨Z2596,Z5860,Z2596,Z2596⟩,⟨Z3620,Z6831,Z3620,Z3620⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4770 u76 76) u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u52 Z1837 52),(R Z5399 u48 48),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2848,Z6152,Z2848,Z2848⟩,⟨Z3866,Z7010,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z163,(R Z4115 u14 14),Z7223,Z163⟩,⟨Z1103,(R Z4901 u76 76),Z1103,Z1103⟩,⟨(R u121 Z2126 121),(R Z5630 u45 45),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3203 126),Z6504,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4422,(R Z7471 u99 99),(R u71 Z364 71)⟩,⟨Z1288,(R (R (R Z5041 u14 14) u48 48) u127 127),Z1288,Z1288⟩,⟨Z2418,Z5809,Z2418,Z2418⟩,⟨Z3471,Z6748,Z3471,Z3471⟩⟩,⟨⟨Z599,Z4674,(R Z7712 u99 99),Z599⟩,⟨(R u1 Z1672 1),Z5305,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2661 u116 116),Z5970,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3707,(R Z6863 u99 99),Z3707,Z3707⟩⟩,⟨⟨Z882,(R Z4794 u76 76),Z882,Z882⟩,⟨(R u102 Z1899 102),Z5415,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2888,Z6214,Z2888,Z2888⟩,⟨(R (R Z3975 u14 14) u76 76),Z7050,(R (R Z3975 u14 14) u76 76),(R (R Z3975 u14 14) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3984 u76 76),Z7070,(R u1 Z4 1)⟩,⟨(R Z888 u20 20),(R (R Z4813 u76 76) u93 93),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1911,(R (R Z5514 u48 48) u93 93),Z1911,Z1911⟩,⟨Z2914,Z6244,Z2914,Z2914⟩⟩,⟨⟨(R u84 Z186 84),(R Z4199 u93 93),Z7234,(R u84 Z186 84)⟩,⟨Z1110,(R (R Z4929 u14 14) u45 45),Z1110,Z1110⟩,⟨(R u46 (R u42 Z2143 42) 46),(R Z5635 u48 48),(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),Z6514,(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),Z4447,(R Z7492 u31 31),(R u71 Z369 71)⟩,⟨(R u92 Z1315 92),(R Z5048 u14 14),(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨Z2429,Z5814,Z2429,Z2429⟩,⟨Z3495,Z6753,Z3495,Z3495⟩⟩,⟨⟨(R Z650 u93 93),Z4685,Z7729,(R Z650 u93 93)⟩,⟨(R u65 Z1704 65),(R Z5311 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u52 Z2667 52),Z5986,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3716,Z6870,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4030 u76 76),(R Z7109 u31 31),(R u65 Z25 65)⟩,⟨Z917,(R Z4833 u76 76),Z917,Z917⟩,⟨(R u7 Z1987 7),(R (R (R Z5559 u45 45) u48 48) u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2951 121),Z6326,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z4263,(R Z7272 u99 99),(R (R Z272 u14 14) u38 38)⟩,⟨(R u71 Z1158 71),(R (R Z4966 u14 14) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2213,(R Z5673 u48 48),Z2213,Z2213⟩,⟨Z3324,(R Z6602 u99 99),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z428 65),(R Z4484 u45 45),Z7553,(R u65 Z428 65)⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5205,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2500,(R Z5832 u45 45),Z2500,Z2500⟩,⟨Z3534,(R Z6784 u31 31),Z3534,Z3534⟩⟩,⟨⟨(R Z704 u110 110),(R Z4707 u127 127),(R Z7791 u31 31),(R Z704 u110 110)⟩,⟨Z1773,Z5348,Z1773,Z1773⟩,⟨Z2732,Z6026,Z2732,Z2732⟩,⟨Z3793,Z6896,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4067 u14 14) u93 93),(R Z7155 u99 99),(R u1 Z41 1)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R Z4871 u76 76),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R (R Z2052 u38 38) u48 48),(R Z5577 u93 93),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6386,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4300,(R Z7364 u31 31),(R u7 Z315 7)⟩,⟨(R Z1205 u20 20),(R (R Z4990 u14 14) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u42 Z2245 42),Z5693,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3375,Z6690,Z3375,Z3375⟩⟩,⟨⟨(R (R Z489 u76 76) u106 106),Z4609,(R Z7614 u99 99),(R (R Z489 u76 76) u106 106)⟩,⟨(R (R (R (R Z1602 u79 79) u91 91) u93 93) u127 127),Z5253,(R (R (R (R Z1602 u79 79) u91 91) u93 93) u127 127),(R (R (R (R Z1602 u79 79) u91 91) u93 93) u127 127)⟩,⟨(R u121 Z2542 121),(R (R Z5849 u48 48) u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3579,(R Z6811 u99 99),Z3579,Z3579⟩⟩,⟨⟨Z800,(R (R Z4738 u14 14) u76 76),Z7833,Z800⟩,⟨(R u52 Z1824 52),Z5387,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2825,Z6084,Z2825,Z2825⟩,⟨Z3835,(R Z6962 u31 31),Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z88,(R Z4100 u14 14),Z7202,Z88⟩,⟨(R Z1074 u93 93),(R Z4889 u76 76),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2075,(R Z5597 u127 127),Z2075,Z2075⟩,⟨(R u52 Z3079 52),Z6452,(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4399 u93 93),(R Z7453 u31 31),(R u7 Z337 7)⟩,⟨(R u84 Z1227 84),(R (R Z5030 u14 14) u45 45),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2293 u76 76),(R Z5791 u45 45),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3433,Z6734,Z3433,Z3433⟩⟩,⟨⟨Z551,(R Z4655 u48 48),(R Z7669 u99 99),Z551⟩,⟨(R u92 Z1643 92),(R Z5293 u48 48),(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨Z2613,(R Z5865 u127 127),Z2613,Z2613⟩,⟨Z3647,(R Z6848 u31 31),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4777 u48 48) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1862,Z5404,Z1862,Z1862⟩,⟨Z2858,Z6178,Z2858,Z2858⟩,⟨Z3882,Z7023,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3998 u76 76),Z7076,(R u1 Z10 1)⟩,⟨(R u84 Z892 84),(R (R (R Z4819 u48 48) u76 76) u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u102 Z1954 102),(R Z5518 u93 93),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R (R Z2927 u116 116) u118 118),(R Z6260 u31 31),(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4228 u48 48),Z7244,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1124 u118 118),(R Z4935 u14 14),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u46 (R u42 Z2154 42) 46),Z5639,(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨(R u126 Z3303 126),Z6524,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4457,Z7506,(R u1 Z389 1)⟩,⟨(R u92 Z1326 92),(R Z5052 u14 14),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R (R Z2451 u79 79) u127 127),(R (R Z5818 u45 45) u48 48),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3503,Z6758,Z3503,Z3503⟩⟩,⟨⟨Z681,(R Z4690 u127 127),(R Z7772 u31 31),Z681⟩,⟨(R Z1735 u38 38),(R (R Z5333 u48 48) u93 93),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u52 Z2672 52),Z5998,(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨Z3724,Z6880,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4038 u76 76),Z7122,(R u65 Z29 65)⟩,⟨(R u84 Z947 84),(R (R Z4837 u76 76) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1995 7),(R (R (R Z5565 u45 45) u93 93) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2955 121),Z6348,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u102 Z289 102),Z4278,(R Z7277 u99 99),(R u102 Z289 102)⟩,⟨(R u71 Z1167 71),(R (R Z4973 u14 14) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2221,Z5677,Z2221,Z2221⟩,⟨Z3333,Z6616,Z3333,Z3333⟩⟩,⟨⟨Z440,Z4498,Z7572,Z440⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R Z5228 u48 48) u93 93),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R Z2504 u110 110),(R (R Z5837 u45 45) u127 127),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3548,Z6788,Z3548,Z3548⟩⟩,⟨⟨(R u7 Z716 7),Z4715,(R Z7799 u99 99),(R u7 Z716 7)⟩,⟨Z1782,(R Z5355 u45 45),Z1782,Z1782⟩,⟨(R (R Z2741 u54 54) u61 61),Z6046,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3803,Z6903,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4074 u14 14),Z7162,(R u1 Z45 1)⟩,⟨Z1028,(R (R Z4875 u76 76) u127 127),Z1028,Z1028⟩,⟨(R u102 Z2057 102),(R Z5581 u93 93),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u57 Z3021 57),(R Z6414 u31 31),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4307,Z7383,(R u71 Z319 71)⟩,⟨Z1210,(R Z4996 u14 14),Z1210,Z1210⟩,⟨(R u42 Z2256 42),(R Z5697 u127 127),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3384,Z6715,Z3384,Z3384⟩⟩,⟨⟨Z493,(R Z4627 u45 45),Z7624,Z493⟩,⟨Z1606,(R Z5257 u127 127),Z1606,Z1606⟩,⟨(R u121 Z2550 121),Z5853,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3594,Z6815,Z3594,Z3594⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R (R (R Z4744 u14 14) u48 48) u76 76),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨(R u52 Z1828 52),(R Z5392 u45 45),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2831,Z6118,Z2831,Z2831⟩,⟨Z3854,(R Z6973 u31 31),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4107 u14 14),Z7209,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1079,(R (R Z4893 u76 76) u127 127),Z1079,Z1079⟩,⟨(R u57 (R u42 Z2086 42) 57),Z5620,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u92 Z3116 92),Z6470,(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4408 u93 93),(R Z7460 u31 31),(R u7 Z341 7)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z5034 u14 14) u45 45),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2336,(R Z5800 u48 48),Z2336,Z2336⟩,⟨Z3441,(R Z6739 u31 31),Z3441,Z3441⟩⟩,⟨⟨Z559,(R Z4661 u48 48),Z7675,Z559⟩,⟨(R u92 Z1650 92),(R (R Z5297 u48 48) u127 127),(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨(R u52 Z2623 52),Z5869,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3663,(R Z6852 u31 31),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z854 65),(R Z4782 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1869 u99 99) u116 116),Z5408,(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨(R Z2873 u127 127),Z6192,(R Z2873 u127 127),(R Z2873 u127 127)⟩,⟨Z3886,Z7041,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4002 u76 76),Z7083,(R u1 Z17 1)⟩,⟨(R u84 Z902 84),(R (R Z4823 u76 76) u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R u102 Z1972 102) u110 110),(R (R Z5525 u48 48) u93 93),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u57 Z2940 57),Z6292,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4240,(R Z7260 u31 31),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1128 u118 118),(R (R Z4944 u14 14) u45 45),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2196,Z5644,Z2196,Z2196⟩,⟨(R Z3315 u127 127),(R (R Z6576 u31 31) u99 99),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u1 Z402 1),Z4463,(R Z7535 u31 31),(R u1 Z402 1)⟩,⟨(R u27 Z1361 27),Z5195,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨Z2486,(R (R (R Z5822 u45 45) u48 48) u127 127),Z2486,Z2486⟩,⟨Z3519,Z6763,Z3519,Z3519⟩⟩,⟨⟨Z689,Z4697,(R (R Z7778 u31 31) u99 99),Z689⟩,⟨(R u102 Z1750 102),(R Z5338 u93 93),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u52 Z2680 52),Z6006,(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨Z3756,Z6887,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4043 u76 76),(R Z7140 u31 31),(R u65 Z33 65)⟩,⟨(R u92 (R u84 Z998 84) 92),(R Z4843 u76 76),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R u71 Z2012 71),(R (R Z5569 u48 48) u93 93),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2959 121),Z6358,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u102 Z293 102),Z4289,Z7289,(R u102 Z293 102)⟩,⟨(R u71 Z1174 71),(R Z4979 u14 14),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2236 u99 99),(R Z5681 u45 45),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3351,(R Z6642 u99 99),Z3351,Z3351⟩⟩,⟨⟨(R u42 Z455 42),Z4506,(R (R Z7598 u31 31) u99 99),(R u42 Z455 42)⟩,⟨(R u126 Z1539 126),(R Z5240 u48 48),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u57 Z2512 57),(R Z5841 u48 48),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3564,Z6795,Z3564,Z3564⟩⟩,⟨⟨Z764,Z4723,(R Z7819 u99 99),Z764⟩,⟨Z1790,Z5359,Z1790,Z1790⟩,⟨Z2758,Z6056,Z2758,Z2758⟩,⟨Z3818,Z6911,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4089 u14 14) u45 45),Z7191,(R u65 Z65 65)⟩,⟨Z1049,(R (R Z4880 u45 45) u76 76),Z1049,Z1049⟩,⟨(R u102 Z2067 102),(R (R Z5585 u93 93) u127 127),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u57 (R u27 Z3031 27) 57),(R Z6424 u99 99),(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4374 u93 93),(R Z7416 u99 99),(R u71 Z326 71)⟩,⟨Z1217,(R Z5000 u14 14),Z1217,Z1217⟩,⟨Z2273,(R Z5701 u127 127),Z2273,Z2273⟩,⟨Z3390,Z6720,Z3390,Z3390⟩⟩,⟨⟨(R u27 Z512 27),(R Z4632 u45 45),Z7637,(R u27 Z512 27)⟩,⟨(R u92 Z1633 92),(R Z5284 u127 127),(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨(R u52 Z2564 52),Z5857,(R u52 Z2564 52),(R u52 Z2564 52)⟩,⟨Z3615,(R Z6822 u99 99),Z3615,Z3615⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4748 u14 14) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1833,(R (R Z5396 u45 45) u127 127),Z1833,Z1833⟩,⟨Z2840,Z6138,Z2840,Z2840⟩,⟨Z3861,Z6987,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z141,(R Z4112 u14 14),(R Z7220 u99 99),Z141⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4898 u76 76),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u121 Z2121 121),(R Z5624 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3195 126),Z6492,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4415 u93 93),(R Z7468 u99 99),(R u71 Z361 71)⟩,⟨(R u121 Z1270 121),(R (R Z5038 u14 14) u48 48),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2346 u110 110),Z5805,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3449,Z6743,Z3449,Z3449⟩⟩,⟨⟨(R Z570 u28 28),(R Z4667 u48 48),(R Z7701 u31 31),(R Z570 u28 28)⟩,⟨Z1659,Z5301,Z1659,Z1659⟩,⟨Z2652,Z5958,Z2652,Z2652⟩,⟨Z3691,Z6858,Z3691,Z3691⟩⟩,⟨⟨Z869,(R Z4790 u76 76),Z869,Z869⟩,⟨(R (R Z1893 u38 38) u45 45),Z5412,(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨Z2878,(R Z6206 u99 99),Z2878,Z2878⟩,⟨Z3967,Z7047,Z3967,Z3967⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4022 u48 48) u76 76),(R Z7100 u99 99),(R u65 Z21 65)⟩,⟨(R u84 Z906 84),(R Z4829 u76 76),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1977,(R Z5530 u93 93),Z1977,Z1977⟩,⟨(R u57 Z2947 57),(R Z6314 u31 31),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z268 u14 14),Z4248,(R Z7265 u99 99),(R Z268 u14 14)⟩,⟨(R u7 Z1139 7),(R Z4948 u14 14),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2206,Z5648,Z2206,Z2206⟩,⟨Z3320,(R Z6588 u31 31),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z421 65),Z4477,(R Z7547 u99 99),(R u65 Z421 65)⟩,⟨(R (R u27 Z1365 27) u28 28),(R Z5201 u48 48),(R (R u27 Z1365 27) u28 28),(R (R u27 Z1365 27) u28 28)⟩,⟨Z2490,(R Z5828 u45 45),Z2490,Z2490⟩,⟨Z3527,Z6779,Z3527,Z3527⟩⟩,⟨⟨(R Z700 u110 110),Z4702,(R Z7784 u31 31),(R Z700 u110 110)⟩,⟨(R Z1762 u106 106),(R Z5344 u45 45),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u52 (R Z2690 u20 20) 52),Z6014,(R u52 (R Z2690 u20 20) 52),(R u52 (R Z2690 u20 20) 52)⟩,⟨Z3776,(R Z6892 u31 31),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4056 u14 14),(R Z7145 u99 99),(R u1 Z37 1)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R Z4847 u76 76),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u71 Z2023 71),(R Z5573 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2963 121),(R Z6374 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4295,Z7326,(R u7 Z304 7)⟩,⟨Z1191,(R Z4986 u14 14),Z1191,Z1191⟩,⟨(R Z2240 u99 99),(R Z5689 u48 48),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3357,Z6672,Z3357,Z3357⟩⟩,⟨⟨Z472,Z4599,(R Z7604 u31 31),Z472⟩,⟨(R u126 Z1545 126),Z5245,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u57 Z2524 57),(R Z5845 u48 48),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3570,Z6802,Z3570,Z3570⟩⟩,⟨⟨(R (R Z782 u14 14) u48 48),(R Z4730 u127 127),(R Z7826 u99 99),(R (R Z782 u14 14) u48 48)⟩,⟨Z1820,(R Z5382 u45 45),Z1820,Z1820⟩,⟨(R Z2767 u118 118),(R Z6068 u31 31),(R Z2767 u118 118),(R Z2767 u118 118)⟩,⟨Z3825,Z6940,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4094 u14 14) u48 48),Z7197,(R u65 Z69 65)⟩,⟨Z1062,(R (R Z4884 u48 48) u76 76),Z1062,Z1062⟩,⟨(R u102 Z2071 102),(R Z5591 u48 48),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u121 Z3046 121),Z6434,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z4394 u48 48) u93 93),(R Z7425 u31 31),(R (R u71 Z333 71) u79 79)⟩,⟨Z1222,(R Z5024 u14 14),Z1222,Z1222⟩,⟨(R Z2289 u106 106),Z5705,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3425,Z6726,Z3425,Z3425⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u91 91),(R Z4649 u48 48),(R Z7659 u31 31),(R (R (R Z544 u76 76) u79 79) u91 91)⟩,⟨(R u92 Z1639 92),(R Z5288 u45 45),(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z5861 u127 127),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3633,(R Z6832 u99 99),Z3633,Z3633⟩⟩,⟨⟨(R u1 Z827 1),(R Z4771 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u52 Z1838 52),(R Z5400 u48 48),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2852,Z6154,Z2852,Z2852⟩,⟨Z3868,(R Z7016 u99 99),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4116 u14 14),Z7224,(R Z164 u20 20)⟩,⟨Z1104,(R (R Z4902 u76 76) u127 127),Z1104,Z1104⟩,⟨(R u121 Z2128 121),(R (R Z5631 u45 45) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3206 126),(R Z6506 u99 99),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4434,Z7475,(R u71 Z365 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5042 u14 14),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2420,(R Z5810 u127 127),Z2420,Z2420⟩,⟨Z3472,Z6749,Z3472,Z3472⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),Z4675,(R Z7714 u99 99),(R (R Z621 u14 14) u45 45)⟩,⟨(R u1 Z1677 1),(R Z5306 u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2662 u99 99) u116 116),Z5972,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3708,(R Z6864 u99 99),Z3708,Z3708⟩⟩,⟨⟨Z884,(R Z4795 u76 76),Z884,Z884⟩,⟨(R u102 Z1900 102),(R Z5416 u127 127),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u52 Z2897 52),Z6216,(R u52 Z2897 52),(R u52 Z2897 52)⟩,⟨(R (R Z3976 u14 14) u76 76),Z7052,(R (R Z3976 u14 14) u76 76),(R (R Z3976 u14 14) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3986 u76 76),Z7071,(R u1 Z5 1)⟩,⟨Z889,(R (R Z4814 u76 76) u93 93),Z889,Z889⟩,⟨Z1914,(R Z5515 u93 93),Z1914,Z1914⟩,⟨Z2924,Z6248,Z2924,Z2924⟩⟩,⟨⟨(R Z189 u76 76),Z4204,(R Z7239 u31 31),(R Z189 u76 76)⟩,⟨Z1114,(R (R Z4930 u14 14) u48 48),Z1114,Z1114⟩,⟨(R u46 (R u42 Z2147 42) 46),(R Z5636 u48 48),(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨(R (R (R Z3235 u31 31) u61 61) u64 64),Z6516,(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),Z4450,(R Z7494 u99 99),(R u71 Z370 71)⟩,⟨(R u92 Z1316 92),(R Z5049 u14 14),(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨Z2432,(R Z5815 u127 127),Z2432,Z2432⟩,⟨Z3498,(R Z6755 u31 31),Z3498,Z3498⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4686,(R (R Z7769 u31 31) u99 99),(R (R Z651 u79 79) u93 93)⟩,⟨(R Z1706 u99 99),(R Z5312 u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u52 Z2668 52),Z5988,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3718,Z6874,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4034 u76 76),Z7112,(R u65 Z26 65)⟩,⟨(R u27 Z932 27),(R Z4834 u76 76),(R u27 Z932 27),(R u27 Z932 27)⟩,⟨(R u7 Z1990 7),(R (R Z5561 u45 45) u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2952 121),Z6330,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u102 Z286 102),Z4266,(R Z7273 u99 99),(R u102 Z286 102)⟩,⟨(R u71 Z1161 71),(R (R Z4967 u14 14) u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2215,Z5674,Z2215,Z2215⟩,⟨Z3325,Z6606,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z430 65),(R Z4486 u48 48),Z7556,(R u65 Z430 65)⟩,⟨(R u92 (R u84 Z1438 84) 92),Z5206,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R Z2501 u110 110),(R Z5833 u45 45),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3545,Z6785,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z707 7),(R Z4708 u127 127),(R Z7793 u31 31),(R u7 Z707 7)⟩,⟨Z1776,Z5349,Z1776,Z1776⟩,⟨Z2735,Z6028,Z2735,Z2735⟩,⟨Z3799,Z6897,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4068 u14 14) u93 93),Z7158,(R u1 Z42 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4872 u76 76),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z2053 u38 38),(R Z5578 u93 93),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z3018,Z6398,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z316 7),Z4302,(R Z7365 u31 31),(R u7 Z316 7)⟩,⟨(R Z1207 u20 20),(R Z4993 u14 14),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u42 Z2246 42),Z5694,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3378,Z6698,Z3378,Z3378⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),Z4610,(R Z7615 u99 99),(R (R Z490 u76 76) u106 106)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),Z5254,(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R u121 Z2544 121),(R Z5850 u48 48),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3589,Z6812,Z3589,Z3589⟩⟩,⟨⟨Z804,(R (R Z4739 u14 14) u76 76),Z7845,Z804⟩,⟨Z1825,(R Z5389 u127 127),Z1825,Z1825⟩,⟨Z2826,Z6102,Z2826,Z2826⟩,⟨Z3837,(R Z6964 u99 99),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4102 u14 14),Z7203,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1075 u93 93),(R Z4890 u76 76),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2076,(R Z5617 u45 45),Z2076,Z2076⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6460 u31 31),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4403 u93 93),(R Z7455 u31 31),(R u7 Z338 7)⟩,⟨Z1228,(R (R Z5031 u14 14) u45 45),Z1228,Z1228⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z5793 u45 45),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3434,Z6735,Z3434,Z3434⟩⟩,⟨⟨Z553,(R Z4656 u48 48),(R Z7672 u99 99),Z553⟩,⟨(R u92 Z1644 92),(R Z5294 u48 48),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R u52 Z2614 52),Z5866,(R u52 Z2614 52),(R u52 Z2614 52)⟩,⟨Z3649,(R (R Z6849 u31 31) u99 99),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z849 65),(R Z4778 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1865 u99 99) u116 116),Z5405,(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨Z2863,Z6182,Z2863,Z2863⟩,⟨Z3883,Z7038,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3999 u76 76),Z7077,(R u1 Z13 1)⟩,⟨(R u84 Z894 84),(R (R Z4820 u76 76) u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u102 Z1957 102),(R Z5519 u93 93),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2928 u118 118),(R Z6268 u99 99),(R Z2928 u118 118),(R Z2928 u118 118)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4231,(R Z7257 u31 31),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1125 u118 118),(R Z4939 u14 14),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R u42 Z2160 42) u58 58),Z5640,(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨(R u126 Z3304 126),Z6530,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4458,(R Z7513 u31 31),(R u1 Z392 1)⟩,⟨(R u92 Z1328 92),(R Z5054 u14 14),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R (R Z2452 u79 79) u127 127),(R (R Z5819 u45 45) u48 48),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3505,Z6759,Z3505,Z3505⟩⟩,⟨⟨Z683,(R Z4691 u127 127),(R Z7775 u31 31),Z683⟩,⟨(R u102 Z1739 102),(R Z5334 u93 93),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u52 Z2674 52),Z6000,(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨Z3750,Z6884,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4039 u76 76),(R Z7137 u31 31),(R u65 Z30 65)⟩,⟨(R u84 Z950 84),(R Z4840 u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1996 7),(R (R Z5566 u48 48) u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2956 121),Z6350,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z290,Z4279,Z7278,Z290⟩,⟨(R u71 Z1169 71),(R (R Z4974 u14 14) u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2222,Z5678,Z2222,Z2222⟩,⟨Z3337,(R Z6632 u99 99),Z3337,Z3337⟩⟩,⟨⟨Z443,Z4501,Z7577,Z443⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z5229 u93 93),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R Z2506 u110 110),(R Z5838 u48 48),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3550,Z6789,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z720 7),Z4716,(R Z7800 u99 99),(R u7 Z720 7)⟩,⟨Z1787,(R Z5356 u48 48),Z1787,Z1787⟩,⟨(R (R Z2743 u54 54) u61 61),Z6048,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3805,Z6905,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4076 u14 14),Z7169,(R u65 Z62 65)⟩,⟨Z1032,(R (R (R Z4876 u45 45) u48 48) u76 76),Z1032,Z1032⟩,⟨(R u102 Z2058 102),(R Z5582 u93 93),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u57 (R u27 Z3022 27) 57),(R Z6416 u31 31),(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4311 u127 127),Z7398,(R u71 Z321 71)⟩,⟨Z1212,(R Z4997 u14 14),Z1212,Z1212⟩,⟨(R u42 Z2257 42),Z5698,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3385,Z6716,Z3385,Z3385⟩⟩,⟨⟨(R u27 Z496 27),(R Z4628 u45 45),Z7629,(R u27 Z496 27)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R Z5277 u45 45),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u121 Z2551 121),Z5854,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3596,Z6817,Z3596,Z3596⟩⟩,⟨⟨(R Z808 u79 79),(R (R Z4745 u14 14) u76 76),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R u52 Z1830 52),(R Z5393 u45 45),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2834,Z6126,Z2834,Z2834⟩,⟨Z3858,Z6976,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4108 u14 14),Z7210,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1082,(R Z4895 u76 76),Z1082,Z1082⟩,⟨(R u57 (R u42 Z2091 42) 57),Z5621,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R Z3118 u116 116),Z6472,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4411 u93 93),(R Z7461 u99 99),(R u7 Z342 7)⟩,⟨(R u57 Z1242 57),(R (R (R Z5035 u14 14) u45 45) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2342 u110 110),(R (R Z5801 u48 48) u127 127),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3443,Z6740,Z3443,Z3443⟩⟩,⟨⟨Z561,(R Z4662 u48 48),Z7677,Z561⟩,⟨(R u92 Z1651 92),Z5298,(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨Z2626,(R Z5871 u127 127),Z2626,Z2626⟩,⟨Z3666,(R Z6853 u31 31),Z3666,Z3666⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4783 u76 76) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1870 u116 116),Z5409,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R Z2875 u127 127),(R Z6198 u31 31),(R Z2875 u127 127),(R Z2875 u127 127)⟩,⟨(R Z3899 u14 14),Z7042,(R Z3899 u14 14),(R Z3899 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4003 u76 76),Z7084,(R u1 Z18 1)⟩,⟨(R u84 Z903 84),(R (R Z4824 u76 76) u93 93),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),(R Z5526 u93 93),(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,⟨(R u57 Z2941 57),Z6294,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4243,(R Z7261 u31 31),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1129,(R (R Z4945 u14 14) u48 48),Z1129,Z1129⟩,⟨Z2198,Z5645,Z2198,Z2198⟩,⟨Z3317,(R Z6578 u31 31),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z405 1),Z4464,(R Z7538 u31 31),(R u1 Z405 1)⟩,⟨(R (R (R u27 Z1362 27) u28 28) u31 31),Z5196,(R (R (R u27 Z1362 27) u28 28) u31 31),(R (R (R u27 Z1362 27) u28 28) u31 31)⟩,⟨Z2487,(R Z5825 u45 45),Z2487,Z2487⟩,⟨Z3521,(R Z6770 u31 31),Z3521,Z3521⟩⟩,⟨⟨Z690,Z4698,(R (R Z7781 u31 31) u99 99),Z690⟩,⟨(R u102 Z1751 102),(R (R Z5339 u93 93) u127 127),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u52 Z2683 52),Z6008,(R u52 Z2683 52),(R u52 Z2683 52)⟩,⟨Z3757,Z6888,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4044 u76 76),(R Z7141 u31 31),(R u65 Z34 65)⟩,⟨(R u84 Z999 84),(R Z4844 u76 76),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u71 Z2013 71),(R (R Z5570 u48 48) u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2960 121),Z6360,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z294,Z4291,Z7301,Z294⟩,⟨(R u71 Z1175 71),(R Z4982 u14 14),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2237 u99 99),(R Z5684 u45 45),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3352,(R Z6650 u99 99),Z3352,Z3352⟩⟩,⟨⟨(R u42 Z456 42),(R Z4510 u127 127),(R Z7599 u31 31),(R u42 Z456 42)⟩,⟨(R u126 Z1541 126),Z5241,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2518 57),(R (R Z5842 u48 48) u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3566,(R Z6797 u31 31),Z3566,Z3566⟩⟩,⟨⟨Z775,Z4724,(R Z7822 u99 99),Z775⟩,⟨Z1791,Z5360,Z1791,Z1791⟩,⟨Z2761,Z6058,Z2761,Z2761⟩,⟨Z3821,Z6912,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4091 u14 14) u45 45),(R Z7193 u31 31),(R u65 Z66 65)⟩,⟨Z1050,(R (R Z4881 u45 45) u76 76),Z1050,Z1050⟩,⟨(R u102 Z2068 102),(R (R Z5586 u93 93) u127 127),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u57 Z3032 57),Z6426,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4386 u93 93),Z7417,(R u71 Z328 71)⟩,⟨(R u84 Z1219 84),(R (R Z5001 u14 14) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2274,Z5702,Z2274,Z2274⟩,⟨Z3413,(R Z6722 u31 31),Z3413,Z3413⟩⟩,⟨⟨Z515,(R Z4636 u45 45),(R (R Z7653 u31 31) u99 99),Z515⟩,⟨Z1635,(R (R Z5285 u45 45) u48 48),Z1635,Z1635⟩,⟨(R u52 Z2576 52),Z5858,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3616,Z6823,Z3616,Z3616⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4749 u14 14) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u52 Z1834 52),(R Z5397 u48 48),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2842,(R Z6142 u99 99),Z2842,Z2842⟩,⟨Z3863,(R Z7003 u31 31),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z159,(R Z4113 u14 14),Z7221,Z159⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4899 u76 76),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2123 121),(R (R Z5625 u45 45) u48 48),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3199 126),(R Z6498 u31 31),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4416 u93 93),(R Z7469 u99 99),(R u71 Z362 71)⟩,⟨(R u121 Z1271 121),(R (R Z5039 u14 14) u48 48),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2347,(R Z5806 u127 127),Z2347,Z2347⟩,⟨Z3469,Z6744,Z3469,Z3469⟩⟩,⟨⟨(R Z571 u28 28),(R (R Z4670 u48 48) u127 127),(R Z7704 u31 31),(R Z571 u28 28)⟩,⟨(R u1 Z1663 1),(R Z5302 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2657,Z5962,Z2657,Z2657⟩,⟨Z3694,Z6859,Z3694,Z3694⟩⟩,⟨⟨Z873,(R (R Z4792 u48 48) u76 76),Z873,Z873⟩,⟨(R Z1894 u38 38),Z5413,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u52 Z2884 52),Z6210,(R u52 Z2884 52),(R u52 Z2884 52)⟩,⟨(R (R Z3973 u14 14) u76 76),Z7048,(R (R Z3973 u14 14) u76 76),(R (R Z3973 u14 14) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4025 u76 76),Z7101,(R u65 Z22 65)⟩,⟨Z908,(R (R Z4830 u45 45) u76 76),Z908,Z908⟩,⟨(R u7 Z1981 7),(R (R Z5531 u93 93) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6316 u31 31),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R Z4252 u127 127),Z7266,(R (R Z269 u14 14) u38 38)⟩,⟨(R u7 Z1141 7),(R Z4949 u14 14),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2207,Z5650,Z2207,Z2207⟩,⟨Z3321,(R Z6592 u31 31),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z422 65),Z4478,(R Z7548 u99 99),(R u65 Z422 65)⟩,⟨(R (R (R u27 Z1366 27) u28 28) u31 31),Z5202,(R (R (R u27 Z1366 27) u28 28) u31 31),(R (R (R u27 Z1366 27) u28 28) u31 31)⟩,⟨Z2497,(R Z5829 u45 45),Z2497,Z2497⟩,⟨Z3528,Z6780,Z3528,Z3528⟩⟩,⟨⟨(R Z701 u110 110),Z4703,(R Z7786 u31 31),(R Z701 u110 110)⟩,⟨Z1768,(R Z5345 u48 48),Z1768,Z1768⟩,⟨(R u52 (R Z2691 u20 20) 52),Z6016,(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩,⟨Z3778,Z6893,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4058 u14 14),(R Z7152 u99 99),(R u1 Z38 1)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R (R Z4848 u76 76) u127 127),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R Z2024 u99 99),(R Z5574 u93 93),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u121 Z2964 121),Z6378,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4296,Z7337,(R u7 Z305 7)⟩,⟨Z1196,(R Z4987 u14 14),Z1196,Z1196⟩,⟨(R Z2241 u99 99),(R Z5690 u48 48),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3359,Z6674,Z3359,Z3359⟩⟩,⟨⟨Z483,Z4601,Z7606,Z483⟩,⟨(R u126 Z1546 126),(R Z5246 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2535 121),(R (R Z5846 u48 48) u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3572,Z6806,Z3572,Z3572⟩⟩,⟨⟨(R Z783 u48 48),(R Z4732 u127 127),(R Z7827 u99 99),(R Z783 u48 48)⟩,⟨(R u52 Z1821 52),Z5384,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R Z2769 u118 118),(R Z6074 u99 99),(R Z2769 u118 118),(R Z2769 u118 118)⟩,⟨Z3826,(R Z6950 u31 31),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4095 u14 14) u48 48),Z7198,(R u65 Z70 65)⟩,⟨(R Z1070 u93 93),(R (R Z4886 u48 48) u76 76),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u102 Z2072 102),Z5593,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u121 Z3047 121),Z6446,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z334,(R (R Z4395 u48 48) u93 93),Z7428,Z334⟩,⟨Z1223,(R Z5027 u14 14),Z1223,Z1223⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z5706 u127 127),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3427,Z6727,Z3427,Z3427⟩⟩,⟨⟨Z547,(R Z4650 u48 48),Z7661,Z547⟩,⟨Z1640,(R Z5290 u45 45),Z1640,Z1640⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z5862 u127 127),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3642,Z6833,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z840 65),(R Z4772 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1855,(R Z5401 u48 48),Z1855,Z1855⟩,⟨Z2854,Z6166,Z2854,Z2854⟩,⟨Z3875,(R Z7017 u99 99),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4119 u14 14) u127 127),Z7227,(R Z165 u20 20)⟩,⟨Z1105,(R (R Z4903 u76 76) u127 127),Z1105,Z1105⟩,⟨(R Z2131 u106 106),(R Z5632 u48 48),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u126 (R (R Z3210 u110 110) u118 118) 126),(R Z6508 u99 99),(R u126 (R (R Z3210 u110 110) u118 118) 126),(R u126 (R (R Z3210 u110 110) u118 118) 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4436,Z7476,(R u71 Z366 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5044 u14 14),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2423 u45 45) u48 48),Z5811,(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨Z3488,Z6750,Z3488,Z3488⟩⟩,⟨⟨Z632,Z4681,Z7718,Z632⟩,⟨(R u65 Z1692 65),Z5307,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2663 u99 99) u116 116),Z5974,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3712,(R Z6865 u99 99),Z3712,Z3712⟩⟩,⟨⟨(R Z885 u20 20),(R Z4796 u76 76),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u102 Z1902 102),(R Z5417 u127 127),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6218,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,⟨(R Z3981 u76 76),Z7062,(R Z3981 u76 76),(R Z3981 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3994 u76 76) u93 93),(R Z7073 u31 31),(R u1 Z6 1)⟩,⟨(R Z890 u20 20),(R (R Z4817 u76 76) u93 93),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1923,(R Z5516 u93 93),Z1923,Z1923⟩,⟨(R (R Z2925 u116 116) u118 118),Z6250,(R (R Z2925 u116 116) u118 118),(R (R Z2925 u116 116) u118 118)⟩⟩,⟨⟨Z194,Z4207,Z7242,Z194⟩,⟨Z1116,(R Z4932 u14 14),Z1116,Z1116⟩,⟨(R u46 (R u42 Z2149 42) 46),(R (R Z5637 u48 48) u127 127),(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨(R u126 Z3301 126),Z6518,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z386,Z4452,Z7495,Z386⟩,⟨(R u92 Z1317 92),(R (R Z5050 u14 14) u127 127),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2438,(R Z5816 u127 127),Z2438,Z2438⟩,⟨Z3500,Z6756,Z3500,Z3500⟩⟩,⟨⟨Z679,Z4687,(R Z7770 u31 31),Z679⟩,⟨Z1712,(R Z5327 u93 93),Z1712,Z1712⟩,⟨(R u52 Z2669 52),(R Z5994 u31 31),(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3719,Z6875,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4036 u76 76),Z7114,(R u65 Z27 65)⟩,⟨(R u27 Z935 27),(R Z4835 u76 76),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u7 Z1992 7),(R (R Z5562 u45 45) u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2953 121),Z6332,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z287,Z4267,(R Z7274 u99 99),Z287⟩,⟨(R u71 Z1163 71),(R (R (R Z4971 u14 14) u45 45) u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2216,Z5675,Z2216,Z2216⟩,⟨Z3326,Z6610,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z431 65),Z4494,(R Z7569 u31 31),(R u65 Z431 65)⟩,⟨(R u92 (R (R Z1443 u76 76) u91 91) 92),(R Z5207 u127 127),(R u92 (R (R Z1443 u76 76) u91 91) 92),(R u92 (R (R Z1443 u76 76) u91 91) 92)⟩,⟨(R Z2502 u110 110),(R Z5835 u45 45),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3546,(R Z6786 u99 99),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z710 7),Z4711,(R Z7795 u31 31),(R u7 Z710 7)⟩,⟨Z1777,(R Z5351 u127 127),Z1777,Z1777⟩,⟨Z2738,Z6030,Z2738,Z2738⟩,⟨Z3800,Z6898,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4070 u14 14),Z7159,(R u1 Z43 1)⟩,⟨Z1023,(R Z4873 u76 76),Z1023,Z1023⟩,⟨(R Z2055 u48 48),(R Z5579 u93 93),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z3019 57),Z6400,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4303,Z7371,(R u7 Z317 7)⟩,⟨(R Z1208 u20 20),(R (R Z4994 u14 14) u45 45),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2251,Z5695,Z2251,Z2251⟩,⟨Z3380,Z6713,Z3380,Z3380⟩⟩,⟨⟨(R Z491 u106 106),Z4614,Z7618,(R Z491 u106 106)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u127 127),Z5255,(R (R (R Z1604 u79 79) u91 91) u127 127),(R (R (R Z1604 u79 79) u91 91) u127 127)⟩,⟨(R u121 Z2547 121),(R (R Z5851 u48 48) u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3591,Z6813,Z3591,Z3591⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R (R Z4742 u14 14) u76 76),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨(R u52 Z1826 52),(R (R Z5390 u45 45) u48 48),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2827,Z6110,Z2827,Z2827⟩,⟨Z3839,Z6965,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4103 u14 14),Z7204,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,(R Z4891 u76 76),Z1076,Z1076⟩,⟨Z2081,(R Z5618 u48 48),Z2081,Z2081⟩,⟨(R u92 Z3104 92),Z6462,(R u92 Z3104 92),(R u92 Z3104 92)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4405 u93 93),(R Z7456 u31 31),(R u7 Z339 7)⟩,⟨Z1232,(R (R Z5032 u14 14) u45 45),Z1232,Z1232⟩,⟨Z2332,(R (R Z5795 u45 45) u127 127),Z2332,Z2332⟩,⟨Z3437,Z6736,Z3437,Z3437⟩⟩,⟨⟨Z555,(R Z4658 u48 48),Z7673,Z555⟩,⟨Z1646,(R Z5295 u48 48),Z1646,Z1646⟩,⟨(R u52 Z2619 52),(R Z5867 u127 127),(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3651,(R Z6850 u31 31),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z851 65),(R Z4779 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1867 u99 99) u116 116),Z5406,(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨Z2864,Z6184,Z2864,Z2864⟩,⟨Z3884,Z7039,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4000 u76 76),Z7078,(R u1 Z14 1)⟩,⟨Z897,(R (R Z4821 u76 76) u93 93),Z897,Z897⟩,⟨(R u102 Z1963 102),(R (R Z5520 u93 93) u127 127),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R (R Z2930 u116 116) u118 118),Z6272,(R (R Z2930 u116 116) u118 118),(R (R Z2930 u116 116) u118 118)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4233,(R (R Z7258 u31 31) u99 99),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1126 u118 118),(R Z4940 u14 14),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2189,Z5641,Z2189,Z2189⟩,⟨(R u126 Z3305 126),Z6532,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u1 Z396 1),Z4460,Z7516,(R u1 Z396 1)⟩,⟨Z1339,(R (R Z5055 u14 14) u127 127),Z1339,Z1339⟩,⟨(R (R Z2453 u79 79) u127 127),(R (R Z5820 u45 45) u48 48),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3506,Z6760,Z3506,Z3506⟩⟩,⟨⟨Z684,Z4695,(R (R Z7776 u31 31) u99 99),Z684⟩,⟨Z1741,(R Z5335 u93 93),Z1741,Z1741⟩,⟨(R u52 Z2677 52),(R Z6002 u99 99),(R u52 Z2677 52),(R u52 Z2677 52)⟩,⟨Z3752,Z6885,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4041 u76 76),(R (R Z7138 u31 31) u99 99),(R u65 Z31 65)⟩,⟨(R Z969 u91 91),(R (R Z4841 u45 45) u76 76),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u7 Z1997 7),(R (R Z5567 u48 48) u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2957 121),Z6354,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4283 u45 45),Z7279,(R u102 Z291 102)⟩,⟨(R u71 Z1171 71),(R (R Z4976 u14 14) u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2228,(R Z5679 u127 127),Z2228,Z2228⟩,⟨Z3339,(R Z6634 u99 99),Z3339,Z3339⟩⟩,⟨⟨(R u42 Z444 42),Z4502,(R Z7579 u31 31),(R u42 Z444 42)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z5231 u93 93),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨Z2507,(R Z5839 u48 48),Z2507,Z2507⟩,⟨Z3551,Z6790,Z3551,Z3551⟩⟩,⟨⟨(R u7 Z723 7),(R Z4720 u127 127),Z7809,(R u7 Z723 7)⟩,⟨Z1788,Z5357,Z1788,Z1788⟩,⟨(R (R Z2744 u54 54) u61 61),Z6050,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3806,Z6906,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4086 u14 14),Z7182,(R u65 Z63 65)⟩,⟨Z1038,(R (R Z4877 u45 45) u76 76),Z1038,Z1038⟩,⟨(R u102 Z2059 102),(R (R Z5583 u93 93) u127 127),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u57 Z3029 57),Z6418,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4371 u93 93),(R Z7402 u31 31),(R u71 Z322 71)⟩,⟨(R u84 Z1213 84),(R Z4998 u14 14),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u42 Z2258 42),Z5699,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3386,Z6717,Z3386,Z3386⟩⟩,⟨⟨(R u27 Z499 27),(R Z4630 u45 45),Z7631,(R u27 Z499 27)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z5282,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2556,Z5855,Z2556,Z2556⟩,⟨Z3613,Z6818,Z3613,Z3613⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R (R Z4746 u14 14) u76 76),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨Z1831,(R Z5394 u45 45),Z1831,Z1831⟩,⟨Z2836,(R Z6134 u31 31),Z2836,Z2836⟩,⟨Z3859,(R Z6983 u31 31),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4109 u14 14),Z7211,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1088,(R Z4896 u76 76),Z1088,Z1088⟩,⟨(R u57 Z2097 57),Z5622,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6478,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4412 u93 93),Z7463,(R u7 Z343 7)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z5036 u14 14) u48 48),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R Z2344 u110 110),Z5802,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3445,(R Z6741 u99 99),Z3445,Z3445⟩⟩,⟨⟨Z564,(R Z4665 u48 48),(R (R Z7698 u31 31) u99 99),Z564⟩,⟨Z1652,Z5299,Z1652,Z1652⟩,⟨Z2629,(R Z5872 u127 127),Z2629,Z2629⟩,⟨Z3670,(R Z6855 u31 31),Z3670,Z3670⟩⟩,⟨⟨Z859,(R Z4786 u76 76),Z859,Z859⟩,⟨Z1871,Z5410,Z1871,Z1871⟩,⟨(R Z2876 u127 127),(R Z6200 u31 31),(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨Z3907,(R Z7044 u31 31),Z3907,Z3907⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4014 u76 76),(R Z7086 u31 31),(R u65 Z19 65)⟩,⟨(R u84 Z904 84),(R (R (R Z4825 u76 76) u93 93) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R Z5527 u93 93),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R u57 Z2945 57),Z6306,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4244,(R Z7262 u31 31),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1132 7),(R Z4946 u14 14),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2200,(R Z5646 u127 127),Z2200,Z2200⟩,⟨Z3318,(R Z6580 u31 31),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z415 65),(R Z4466 u127 127),Z7540,(R u65 Z415 65)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u31 31),Z5199,(R (R (R u27 Z1363 27) u28 28) u31 31),(R (R (R u27 Z1363 27) u28 28) u31 31)⟩,⟨Z2488,(R Z5826 u45 45),Z2488,Z2488⟩,⟨Z3522,(R Z6772 u99 99),Z3522,Z3522⟩⟩,⟨⟨Z692,Z4699,(R Z7782 u31 31),Z692⟩,⟨Z1754,Z5340,Z1754,Z1754⟩,⟨(R u52 (R Z2688 u20 20) 52),Z6010,(R u52 (R Z2688 u20 20) 52),(R u52 (R Z2688 u20 20) 52)⟩,⟨Z3763,Z6889,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4046 u76 76) u127 127),(R Z7142 u31 31),Z35⟩,⟨(R u92 (R u84 Z1001 84) 92),(R Z4845 u76 76),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R u71 Z2018 71),(R (R (R Z5571 u48 48) u93 93) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2961 121),(R Z6368 u31 31),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z302 7),Z4292,Z7314,(R u7 Z302 7)⟩,⟨Z1182,(R (R Z4983 u14 14) u45 45),Z1182,Z1182⟩,⟨Z2238,(R Z5685 u45 45),Z2238,Z2238⟩,⟨Z3353,(R Z6652 u99 99),Z3353,Z3353⟩⟩,⟨⟨(R u42 Z460 42),(R Z4590 u45 45),(R Z7600 u31 31),(R u42 Z460 42)⟩,⟨(R u126 Z1542 126),Z5243,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2521 57),(R Z5843 u48 48),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3568,(R Z6799 u99 99),Z3568,Z3568⟩⟩,⟨⟨(R Z779 u14 14),(R Z4726 u127 127),(R Z7823 u99 99),(R Z779 u14 14)⟩,⟨Z1818,Z5361,Z1818,Z1818⟩,⟨Z2764,Z6060,Z2764,Z2764⟩,⟨Z3823,Z6926,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4092 u14 14) u45 45),(R Z7195 u99 99),(R u65 Z67 65)⟩,⟨Z1053,(R (R (R Z4882 u45 45) u76 76) u127 127),Z1053,Z1053⟩,⟨(R u102 Z2069 102),Z5589,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u57 (R u27 Z3033 27) 57),Z6428,(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4391 u45 45) u93 93),Z7418,(R u71 Z329 71)⟩,⟨(R u84 Z1220 84),(R (R Z5021 u14 14) u45 45),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2276,Z5703,Z2276,Z2276⟩,⟨Z3422,(R Z6724 u99 99),Z3422,Z3422⟩⟩,⟨⟨(R (R (R Z540 u76 76) u79 79) u91 91),(R Z4640 u45 45),(R Z7654 u31 31),(R (R (R Z540 u76 76) u79 79) u91 91)⟩,⟨(R u92 Z1637 92),(R Z5286 u45 45),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5859 u127 127),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3619,(R Z6830 u31 31),Z3619,Z3619⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4750 u14 14) u76 76) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u52 Z1835 52),(R Z5398 u48 48),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨Z2843,Z6150,Z2843,Z2843⟩,⟨Z3864,(R Z7005 u31 31),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4114 u14 14),Z7222,(R Z162 u20 20)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z4900 u76 76) u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2125 121),(R Z5627 u45 45),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3200 126),(R Z6500 u31 31),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4419 u93 93) u127 127),(R Z7470 u99 99),(R u71 Z363 71)⟩,⟨(R (R Z1282 u91 91) u93 93),(R (R Z5040 u14 14) u48 48),(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨Z2401,Z5808,Z2401,Z2401⟩,⟨Z3470,Z6745,Z3470,Z3470⟩⟩,⟨⟨(R Z572 u28 28),Z4673,Z7706,(R Z572 u28 28)⟩,⟨(R u1 Z1666 1),Z5304,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2660 u99 99) u116 116),Z5964,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3696,Z6860,Z3696,Z3696⟩⟩,⟨⟨Z881,(R Z4793 u76 76),Z881,Z881⟩,⟨(R (R Z1895 u38 38) u45 45),(R Z5414 u127 127),(R (R Z1895 u38 38) u45 45),(R (R Z1895 u38 38) u45 45)⟩,⟨(R u52 Z2885 52),Z6212,(R u52 Z2885 52),(R u52 Z2885 52)⟩,⟨(R (R Z3974 u14 14) u76 76),Z7049,(R (R Z3974 u14 14) u76 76),(R (R Z3974 u14 14) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4026 u76 76),Z7104,(R u65 Z23 65)⟩,⟨Z910,(R (R Z4831 u48 48) u76 76),Z910,Z910⟩,⟨(R u7 Z1984 7),(R (R Z5552 u48 48) u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2949 121),Z6318,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4259 u93 93),Z7267,(R Z270 u38 38)⟩,⟨(R u7 Z1145 7),(R Z4950 u14 14),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2210,(R Z5652 u127 127),Z2210,Z2210⟩,⟨Z3322,(R Z6598 u31 31),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z424 65),Z4479,(R Z7549 u99 99),(R u65 Z424 65)⟩,⟨(R u92 (R u84 Z1431 84) 92),Z5203,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2498,(R Z5830 u45 45),Z2498,Z2498⟩,⟨Z3530,Z6781,Z3530,Z3530⟩⟩,⟨⟨(R Z702 u110 110),Z4704,(R Z7787 u31 31),(R Z702 u110 110)⟩,⟨Z1770,Z5346,Z1770,Z1770⟩,⟨(R u52 (R Z2692 u20 20) 52),Z6018,(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩,⟨Z3780,(R Z6894 u99 99),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4059 u14 14),(R Z7153 u99 99),(R u1 Z39 1)⟩,⟨(R u84 Z1008 84),(R (R Z4869 u48 48) u76 76),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2030,(R Z5575 u93 93),Z2030,Z2030⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6380,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z309 7),Z4298,(R Z7344 u31 31),(R u7 Z309 7)⟩,⟨Z1197,(R Z4988 u14 14),Z1197,Z1197⟩,⟨Z2242,(R Z5691 u48 48),Z2242,Z2242⟩,⟨Z3372,Z6680,Z3372,Z3372⟩⟩,⟨⟨(R Z487 u76 76),Z4602,(R Z7612 u99 99),(R Z487 u76 76)⟩,⟨(R Z1547 u93 93),Z5249,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u121 Z2538 121),(R Z5847 u48 48),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3574,(R Z6809 u31 31),Z3574,Z3574⟩⟩,⟨⟨Z798,(R (R Z4734 u14 14) u76 76),(R Z7829 u99 99),Z798⟩,⟨Z1822,Z5385,Z1822,Z1822⟩,⟨(R Z2770 u118 118),Z6080,(R Z2770 u118 118),(R Z2770 u118 118)⟩,⟨Z3830,Z6953,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4096 u14 14) u48 48),Z7199,(R u65 Z71 65)⟩,⟨Z1072,(R (R Z4887 u48 48) u76 76),Z1072,Z1072⟩,⟨Z2073,Z5595,Z2073,Z2073⟩,⟨(R u121 Z3058 121),Z6448,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4396 u48 48) u93 93),(R Z7435 u31 31),(R u7 Z335 7)⟩,⟨(R u84 Z1225 84),(R (R Z5028 u14 14) u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z5707 u127 127),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3428,Z6731,Z3428,Z3428⟩⟩,⟨⟨Z548,(R Z4651 u48 48),(R Z7667 u99 99),Z548⟩,⟨Z1641,(R (R Z5291 u45 45) u127 127),Z1641,Z1641⟩,⟨(R Z2611 u118 118),Z5863,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3644,Z6834,Z3644,Z3644⟩⟩,⟨⟨(R u65 Z843 65),(R Z4775 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1857,(R (R Z5402 u48 48) u127 127),Z1857,Z1857⟩,⟨Z2855,Z6168,Z2855,Z2855⟩,⟨Z3880,(R Z7018 u99 99),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4191,(R Z7229 u31 31),(R Z166 u20 20)⟩,⟨Z1107,(R Z4921 u14 14),Z1107,Z1107⟩,⟨(R u46 (R u42 Z2137 42) 46),(R Z5633 u48 48),(R u46 (R u42 Z2137 42) 46),(R u46 (R u42 Z2137 42) 46)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6510,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4442 u48 48),Z7478,(R u71 Z367 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5045 u14 14),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2425 u45 45) u48 48),Z5812,(R (R Z2425 u45 45) u48 48),(R (R Z2425 u45 45) u48 48)⟩,⟨Z3489,Z6751,Z3489,Z3489⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),Z4682,Z7722,(R (R Z646 u79 79) u93 93)⟩,⟨(R u65 Z1694 65),Z5308,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2664 u99 99) u116 116),Z5978,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3713,(R Z6866 u99 99),Z3713,Z3713⟩⟩,⟨⟨(R Z886 u20 20),(R Z4797 u76 76),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u102 Z1903 102),(R Z5509 u93 93),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2912,Z6230,Z2912,Z2912⟩,⟨(R Z3982 u76 76),Z7068,(R Z3982 u76 76),(R Z3982 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34502 ok34502)
