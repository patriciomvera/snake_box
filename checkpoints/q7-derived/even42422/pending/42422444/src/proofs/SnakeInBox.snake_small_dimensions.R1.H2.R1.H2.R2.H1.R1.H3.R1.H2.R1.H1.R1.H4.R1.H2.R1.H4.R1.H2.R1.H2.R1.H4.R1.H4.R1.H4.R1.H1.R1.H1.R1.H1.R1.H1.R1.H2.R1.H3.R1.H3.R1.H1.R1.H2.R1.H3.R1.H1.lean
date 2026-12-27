import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s35065 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391869) (lf 7453250302382673575962) (lf 57349)) (node (lf 3422871587) (lf 14630469672) (lf 3422871587) (lf 3422871587)) (node (lf 113263053914246) (lf 981896874993221676) (lf 113263053914246) (lf 113263053914246)) (node (lf 24696963152) (lf 6493884492663606050824) (lf 24696963152) (lf 24696963152))) (node (node (lf 9195012228) (lf 864776894657298443) (lf 1044949473765752868) (lf 9195012228)) (node (lf 24741897609229) (lf 16643981384) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 837769591081353270) (lf 1712209) (lf 1712209)) (node (lf 2105583) (lf 7305658325498614562824) (lf 2105583) (lf 2105583))) (node (node (lf 11879587985) (lf 105557411659787) (lf 7969885257028256448574) (lf 11879587985)) (node (lf 65424633159703) (lf 864776895194464284) (lf 65424633159703) (lf 65424633159703)) (node (lf 1843419) (lf 1116998268757917760) (lf 1843419) (lf 1843419)) (node (lf 3162407) (lf 7969687071156861091852) (lf 3162407) (lf 3162407))) (node (node (lf 51129505521685) (lf 981896878281670732) (lf 51129505521685) (lf 51129505521685)) (node (lf 12953575607) (lf 1053947873035026472) (lf 12953575607) (lf 12953575607)) (node (lf 135805726957799) (lf 9150621011627589025888) (lf 135805726957799) (lf 135805726957799)) (node (lf 3457357) (lf 7969885233938512265236) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597573) (lf 1105960) (lf 6493992592248802672672) (lf 1597573)) (node (lf 55528894308389) (lf 15435874348) (lf 55528894308389) (lf 55528894308389)) (node (lf 99740291179273090748661770) (lf 1053965465221333036) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 679987) (lf 7305577260705321746440) (lf 679987) (lf 679987))) (node (node (lf 81000834017453136196747268) (lf 9328558120) (lf 127555698212902) (lf 81000834017453136196747268)) (node (lf 4228243495) (lf 136354072559706) (lf 4228243495) (lf 4228243495)) (node (lf 123159329734800) (lf 1008906378532159542) (lf 123159329734800) (lf 123159329734800)) (node (lf 3318163) (lf 1044931879700398088) (lf 3318163) (lf 3318163))) (node (node (lf 10403111059) (lf 837769590141796363) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925158) (lf 8265123215508996046876) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17248821465) (lf 126450683002952) (lf 17248821465) (lf 17248821465)) (node (lf 3457325) (lf 7453250294686092181516) (lf 3457325) (lf 3457325))) (node (node (lf 720662262378037388) (lf 1026940570868416602) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115691421873) (lf 125351037157416) (lf 106115691421873) (lf 106115691421873)) (node (lf 9076843046387410583718) (lf 936830094608564244) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3342685) (lf 7305649325995941199894) (lf 3342685) (lf 3342685)))) (node (node (node (lf 1409392645) (lf 12483387450) (lf 1044953871543894048) (lf 1409392645)) (node (lf 88859811084653856798556166) (lf 105565330604086) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132458688525) (lf 981890277923356724) (lf 51132458688525) (lf 51132458688525)) (node (lf 7986798679) (lf 7969669054559328321544) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187975) (lf 126450682626059) (lf 1044931881982099498) (lf 1187975)) (node (lf 3288703017) (lf 1053928081825529884) (lf 3288703017) (lf 3288703017)) (node (lf 47834326425623) (lf 8412697182392592056374) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293453) (lf 1044946173351772168) (lf 3293453) (lf 3293453))) (node (node (lf 10256777031044682629126) (lf 981886982677020730) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 94905178124557991190806554) (lf 5771722792) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15772475619) (lf 8265123241897275113548) (lf 15772475619) (lf 15772475619)) (node (lf 3440955) (lf 7969930265536739541004) (lf 3440955) (lf 3440955))) (node (node (lf 10671579287) (lf 1035953265466703883) (lf 10671579287) (lf 10671579287)) (node (lf 9445602264933595545776) (lf 112155286732844) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 131407546245291) (lf 909817292937314340) (lf 131407546245291) (lf 131407546245291)) (node (lf 3359083) (lf 972878684648833046) (lf 3359083) (lf 3359083)))) (node (node (node (lf 319495) (lf 15301640203) (lf 7010555471708161441828) (lf 319495)) (node (lf 1333091880732491784) (lf 128655343566906) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 5436465227) (lf 123151745466420) (lf 5436465227) (lf 5436465227)) (node (lf 136905775325369) (lf 7969714090555602108424) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 2214731789) (lf 119852807585803) (lf 1044953872617635888) (lf 2214731789)) (node (lf 3959873587) (lf 85767678754844) (lf 3959873587) (lf 3959873587)) (node (lf 12765696388745191374922) (lf 1035930175722405946) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3162395) (lf 7674512144379207122956) (lf 3162395) (lf 3162395))) (node (node (lf 87421711769747) (lf 1035933474257109003) (lf 87421711769747) (lf 87421711769747)) (node (lf 105565801365660) (lf 100060390408232) (lf 105565801365660) (lf 105565801365660)) (node (lf 15638241445) (lf 1035953265466703958) (lf 15638241445) (lf 15638241445)) (node (lf 3162439) (lf 7305649324896429572116) (lf 3162439) (lf 3162439))) (node (node (lf 123708011454623) (lf 10469572636) (lf 123708011454623) (lf 123708011454623)) (node (lf 15235342531) (lf 981886979388424236) (lf 15235342531) (lf 15235342531)) (node (lf 1957999) (lf 127556100513854) (lf 1957999) (lf 1957999)) (node (lf 3391859) (lf 7969714100451206758426) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 548869) (lf 3506557) (lf 7453277323980437848090) (lf 548869)) (node (lf 12013838499) (lf 15704342568) (lf 12013838499) (lf 12013838499)) (node (lf 1035941177349128326) (lf 123151745466412) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 24696717360) (lf 7674476113383164837896) (lf 24696717360) (lf 24696717360))) (node (node (lf 221195) (lf 85767678558219) (lf 828759099599880230) (lf 221195)) (node (lf 11068262641749675245580) (lf 125358016593996) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6510223437) (lf 8412553067204515938358) (lf 6510223437) (lf 6510223437)) (node (lf 1958079) (lf 8781397851398063046664) (lf 1958079) (lf 1958079))) (node (node (lf 1204243) (lf 5771788299) (lf 7969903275824812474438) (lf 1204243)) (node (lf 101717107957927) (lf 981870486714122268) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794207) (lf 8412724209487914467392) (lf 1794207) (lf 1794207)) (node (lf 3309863) (lf 828750301761896460) (lf 3309863) (lf 3309863))) (node (node (lf 10478164980977407000588) (lf 1026932871938015243) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12819325103) (lf 119852807815208) (lf 12819325103) (lf 12819325103)) (node (lf 135805324288167) (lf 666607519896076296) (lf 135805324288167) (lf 135805324288167)) (node (lf 3244369) (lf 8781587009179482718228) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597575) (lf 360459) (lf 7969741125347505913888) (lf 1597575)) (node (lf 15302172834) (lf 12482723892) (lf 15302172834) (lf 15302172834)) (node (lf 120410282221763) (lf 1117021358502264876) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023603) (lf 1044916486537379848) (lf 2023603) (lf 2023603))) (node (node (lf 918813498284261508) (lf 105562176487464) (lf 7453376409769309945894) (lf 918813498284261508)) (node (lf 11879702695) (lf 128658162139236) (lf 11879702695) (lf 11879702695)) (node (lf 5839151123) (lf 8265060179407863906358) (lf 5839151123) (lf 5839151123)) (node (lf 3547567) (lf 972878683709308936) (lf 3547567) (lf 3547567))) (node (node (lf 14161240211) (lf 918834388870463542) (lf 14161240211) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 9150566931048665137180) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17248821409) (lf 1026940568519524424) (lf 17248821409) (lf 17248821409)) (node (lf 3211569) (lf 7305703363693911605260) (lf 3211569) (lf 3211569))) (node (node (lf 846764701413179532) (lf 1053962166686400523) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 141300197744825) (lf 1026940568519524392) (lf 141300197744825) (lf 141300197744825)) (node (lf 136355080093924) (lf 765696606900404250) (lf 136355080093924) (lf 136355080093924)) (node (lf 3473761) (lf 828753600967917590) (lf 3473761) (lf 3473761)))) (node (node (node (lf 10000343173) (lf 13691314252) (lf 7010510435711887654948) (lf 10000343173)) (node (lf 127005875298467) (lf 123157516910646) (lf 127005875298467) (lf 127005875298467)) (node (lf 1495245658989871116) (lf 112155286896692) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 16712130791) (lf 6493947543058389352456) (lf 16712130791) (lf 16712130791))) (node (node (lf 1302667) (lf 136347495235595) (lf 1044953872214982698) (lf 1302667)) (node (lf 3288670225) (lf 864776894657429532) (lf 3288670225) (lf 3288670225)) (node (lf 1777753) (lf 8412724203990356328502) (lf 1777753) (lf 1777753)) (node (lf 3244303) (lf 8781623031379431981064) (lf 3244303) (lf 3244303))) (node (node (lf 819742003734659206) (lf 1035930175722176523) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015911276715) (lf 136347495268392) (lf 105015911276715) (lf 105015911276715)) (node (lf 15772442787) (lf 9150566957436944203852) (lf 15772442787) (lf 15772442787)) (node (lf 3244351) (lf 7969669061156398088212) (lf 3244351) (lf 3244351))) (node (node (lf 1302679) (lf 1117018061242564708) (lf 1302679) (lf 1302679)) (node (lf 9445602263833815416992) (lf 125351036878892) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 131407411962027) (lf 101166210834470) (lf 131407411962027) (lf 131407411962027)) (node (lf 3506539) (lf 7969885235038023893014) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1368199) (lf 16644104312) (lf 7969786163542802956324) (lf 1368199)) (node (lf 90068884478223274941366282) (lf 119859653066816) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731147) (lf 1008926169741606964) (lf 7449731147) (lf 7449731147)) (node (lf 1153058410315186392) (lf 6493992579054663139336) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 3288473609) (lf 123154631229484) (lf 127556101013566) (lf 3288473609)) (node (lf 12550824099) (lf 1035913683047710748) (lf 12550824099) (lf 12550824099)) (node (lf 12765696388194831515674) (lf 8486511182484352008250) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3293467) (lf 6051207673089068548108) (lf 3293467) (lf 3293467))) (node (node (lf 120407060603027) (lf 5771952135) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356211759) (lf 1008906378532012072) (lf 35738356211759) (lf 35738356211759)) (node (lf 61029808365639) (lf 1117021358502264918) (lf 61029808365639) (lf 61029808365639)) (node (lf 3293511) (lf 7305658332095684329492) (lf 3293511) (lf 3293511))) (node (node (lf 123708011454609) (lf 125354795368476) (lf 123708011454609) (lf 123708011454609)) (node (lf 1876163) (lf 1053944574500093996) (lf 1876163) (lf 1876163)) (node (lf 7449927759) (lf 127556637384774) (lf 7449927759) (lf 7449927759)) (node (lf 3539315) (lf 7305649328194964455450) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 286739) (lf 9060024331) (lf 972878684917268506) (lf 286739)) (node (lf 15235080355) (lf 12482723884) (lf 15235080355) (lf 15235080355)) (node (lf 48933703852041) (lf 136347495612460) (lf 48933703852041) (lf 48933703852041)) (node (lf 974947) (lf 5534689829625983565832) (lf 974947) (lf 974947))) (node (node (lf 1269899) (lf 1026906486276390940) (lf 7969786164642314584102) (lf 1269899)) (node (lf 1433647) (lf 15301640278) (lf 1433647) (lf 1433647)) (node (lf 101553310987325458780586000) (lf 7527136373262611120182) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2105537) (lf 7674611221371986198536) (lf 2105537) (lf 2105537))) (node (node (lf 5570207763) (lf 125351036878855) (lf 8781623065464292442182) (lf 5570207763)) (node (lf 101717107859607) (lf 8265060165114212745244) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555735073) (lf 9150611986836148224064) (lf 53332555735073) (lf 53332555735073)) (node (lf 3162411) (lf 7969732107153134878732) (lf 3162411) (lf 3162411))) (node (node (lf 103914654638235) (lf 1117004867103031372) (lf 103914654638235) (lf 103914654638235)) (node (lf 7084410014100092207262) (lf 981896874993221672) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 127008828350631) (lf 666609718516678668) (lf 127008828350631) (lf 127008828350631)) (node (lf 3277145) (lf 828747003898052630) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1335443) (lf 425995) (lf 936849888300892192) (lf 1335443)) (node (lf 15302172804) (lf 704564) (lf 15302172804) (lf 15302172804)) (node (lf 8043708269824413548682) (lf 100061329932340) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 135255098540210) (lf 6051207670890045292552) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 253969) (lf 112159246352424) (lf 7969930279830390702118) (lf 253969)) (node (lf 12819226795) (lf 136355146301546) (lf 12819226795) (lf 12819226795)) (node (lf 14698569923) (lf 9150503894947532996662) (lf 14698569923) (lf 14698569923)) (node (lf 3227913) (lf 7969849198544423469064) (lf 3227913) (lf 3227913))) (node (node (lf 1243008891726479364) (lf 1008906378532012043) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 16644513974) (lf 8486529180390187106332) (lf 16644513974) (lf 16644513974)) (node (lf 6913040483) (lf 1026943867054456904) (lf 6913040483) (lf 6913040483)) (node (lf 3391797) (lf 936849886958714892) (lf 3391797) (lf 3391797))) (node (node (lf 4228128799) (lf 1026943869403299936) (lf 4228128799) (lf 4228128799)) (node (lf 106115557171377) (lf 1026943867054456872) (lf 106115557171377) (lf 106115557171377)) (node (lf 16644907236) (lf 738678308073668640) (lf 16644907236) (lf 16644907236)) (node (lf 3391845) (lf 6494019608349008805910) (lf 3391845) (lf 3391845)))) (node (node (node (lf 11074117765) (lf 1138774) (lf 1044926384021225508) (lf 11074117765)) (node (lf 1035927981061849222) (lf 105565599039546) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15906480331) (lf 125351037042740) (lf 15906480331) (lf 15906480331)) (node (lf 16577781943) (lf 7969687068957837836296) (lf 16577781943) (lf 16577781943))) (node (node (lf 1433735) (lf 102258474057739) (lf 972878686393663536) (lf 1433735)) (node (lf 11879694480) (lf 1008892084880769052) (lf 11879694480) (lf 11879694480)) (node (lf 66526963769417) (lf 8486529194683838267446) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195157) (lf 6051198665889813790732) (lf 3195157) (lf 3195157))) (node (node (lf 819742003734659206) (lf 1116994970222805003) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 855787295844221098) (lf 4832264232) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1603345245797105700) (lf 9150611993433217990732) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3375425) (lf 828747003763834900) (lf 3375425) (lf 3375425))) (node (node (lf 35736342732817) (lf 1117021358502264843) (lf 35736342732817) (lf 35736342732817)) (node (lf 6644359235) (lf 918834384642424876) (lf 6644359235) (lf 6644359235)) (node (lf 1071986469458690218) (lf 891809491497566256) (lf 1071986469458690218) (lf 1071986469458690218)) (node (lf 3342703) (lf 1044949472826228758) (lf 3342703) (lf 3342703)))) (node (node (node (lf 40134926016521) (lf 85764859985931) (lf 972878685588357156) (lf 40134926016521)) (node (lf 129205167022243) (lf 136352327729216) (lf 129205167022243) (lf 129205167022243)) (node (lf 1712335) (lf 1117012562409111604) (lf 1712335) (lf 1712335)) (node (lf 1007707) (lf 7453223270889304653832) (lf 1007707) (lf 1007707))) (node (node (lf 5436219409) (lf 128649974349835) (lf 936859785516154954) (lf 5436219409)) (node (lf 1387172460461703188) (lf 8264961085922410414108) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 120410617757850) (lf 1008911876090298432) (lf 120410617757850) (lf 120410617757850)) (node (lf 3522845) (lf 7674521151578461880332) (lf 3522845) (lf 3522845))) (node (node (lf 8043492070650799079562) (lf 119856096297032) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11732417495893935505438) (lf 102259413696552) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 65427854647335) (lf 8486529214475047567450) (lf 65427854647335) (lf 65427854647335)) (node (lf 3490121) (lf 7453250299084138692628) (lf 3490121) (lf 3490121))) (node (node (lf 8265006124671624773776) (lf 360488) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125358017364100) (lf 1116998268757737516) (lf 125358017364100) (lf 125358017364100)) (node (lf 16040943847) (lf 127557845344344) (lf 16040943847) (lf 16040943847)) (node (lf 3424633) (lf 828753601236353050) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1106053) (lf 10470088732) (lf 7969885237237047148570) (lf 1106053)) (node (lf 1351717) (lf 704556) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 1053962166686400556) (lf 1663051) (lf 1663051)) (node (lf 1007699) (lf 6124985639985762959368) (lf 1007699) (lf 1007699))) (node (node (lf 42334217805837) (lf 9060057128) (lf 891813892429758502) (lf 42334217805837)) (node (lf 7449485359) (lf 123159932829786) (lf 7449485359) (lf 7449485359)) (node (lf 1008921229322190992) (lf 8633941017687197483062) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3162371) (lf 7305703361494888349704) (lf 3162371) (lf 3162371))) (node (node (lf 10134659219) (lf 128649974415371) (lf 1071984268622544976) (lf 10134659219)) (node (lf 105015642841239) (lf 9150503880653881835548) (lf 105015642841239) (lf 105015642841239)) (node (lf 1585320401323032608) (lf 1035940071326974024) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3309867) (lf 7305658327697637818380) (lf 3309867) (lf 3309867))) (node (node (lf 88521223348365) (lf 136348502523990) (lf 88521223348365) (lf 88521223348365)) (node (lf 175926223028256) (lf 1053954470104891432) (lf 175926223028256) (lf 175926223028256)) (node (lf 135805189808295) (lf 891789700288266252) (lf 135805189808295) (lf 135805189808295)) (node (lf 3440987) (lf 7674566193072293806102) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1089541) (lf 12214255627) (lf 7969885240535582031904) (lf 1089541)) (node (lf 30239724216359) (lf 15435874356) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634058124478159274122) (lf 1116992771199516724) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2023543) (lf 828744803935240200) (lf 2023543) (lf 2023543))) (node (node (lf 647199) (lf 123151745089547) (lf 7305703380186586021930) (lf 647199)) (node (lf 16040583343) (lf 918820090991149084) (lf 16040583343) (lf 16040583343)) (node (lf 1728661) (lf 1035927976699150390) (lf 1728661) (lf 1728661)) (node (lf 3178765) (lf 7969885227341442498568) (lf 3178765) (lf 3178765))) (node (node (lf 85771907383428) (lf 1116992771199516683) (lf 85771907383428) (lf 85771907383428)) (node (lf 34638576050203) (lf 102258474057768) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504023779) (lf 1117021358502264904) (lf 15504023779) (lf 15504023779)) (node (lf 3359031) (lf 7674737324360576057356) (lf 3359031) (lf 3359031))) (node (node (lf 10805829787) (lf 1053965465221333003) (lf 10805829787) (lf 10805829787)) (node (lf 141300197695665) (lf 100059182432300) (lf 141300197695665) (lf 141300197695665)) (node (lf 13355992209000575549482) (lf 972865488697360416) (lf 13355992209000575549482) (lf 13355992209000575549482)) (node (lf 3359079) (lf 7674638250666331865110) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1351813) (lf 14630871130) (lf 7453250307880231714852) (lf 1351813)) (node (lf 22542605918217) (lf 119859250413626) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027432077) (lf 1008918473160097844) (lf 14027432077) (lf 14027432077)) (node (lf 1693419988264583256) (lf 828750301493461000) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1695919) (lf 9328721964) (lf 7969885249331675054128) (lf 1695919)) (node (lf 1466419) (lf 819740897712701468) (lf 1466419) (lf 1466419)) (node (lf 16644833497) (lf 102260353335354) (lf 16644833497) (lf 16644833497)) (node (lf 3227927) (lf 828743704692031500) (lf 3227927) (lf 3227927))) (node (node (lf 85231410240267290920763402) (lf 105558888153099) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 855786745484361882) (lf 123151745187880) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15906676963) (lf 1053962166686400598) (lf 15906676963) (lf 15906676963)) (node (lf 3506497) (lf 6272613642368306118676) (lf 3506497) (lf 3506497))) (node (node (lf 87046201075363972919820304) (lf 10469408796) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1728707) (lf 1026920777309929516) (lf 1728707) (lf 1728707)) (node (lf 15906726117) (lf 108864000188486) (lf 15906726117) (lf 15906726117)) (node (lf 3457393) (lf 6272613645666841002010) (lf 3457393) (lf 3457393)))) (node (node (node (lf 9740205152083120300038) (lf 819740897712504843) (lf 7674737337554715590692) (lf 9740205152083120300038)) (node (lf 1053944578863022218) (lf 15033172040) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16040714443) (lf 1117015860944044084) (lf 16040714443) (lf 16040714443)) (node (lf 2105581) (lf 6272640657369000624136) (lf 2105581) (lf 2105581))) (node (node (lf 14026940557) (lf 100059182432267) (lf 127557308973136) (lf 14026940557)) (node (lf 34638307680295) (lf 8043618171436002656284) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510321741) (lf 8265060184905422045248) (lf 6510321741) (lf 6510321741)) (node (lf 3277089) (lf 6272586616372495335436) (lf 3277089) (lf 3277089))) (node (node (lf 18143888236565) (lf 128651921014856) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691405487) (lf 918839882200645672) (lf 106115691405487) (lf 106115691405487)) (node (lf 13208400242012120989734) (lf 9150621008329054142554) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3342667) (lf 127555698065428) (lf 3342667) (lf 3342667))) (node (node (lf 2617548835) (lf 12885426216) (lf 2617548835) (lf 2617548835)) (node (lf 56630687899719) (lf 123151745351724) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040911055) (lf 5903588682303826657288) (lf 16040911055) (lf 16040911055)) (node (lf 3539321) (lf 6494019610548032061466) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 90117) (lf 3416479) (lf 7674611231267590848538) (lf 90117)) (node (lf 6644097059) (lf 15033172008) (lf 6644097059) (lf 6644097059)) (node (lf 1035941177349128326) (lf 1008918473160097836) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 24696963120) (lf 7010393326728413020168) (lf 24696963120) (lf 24696963120))) (node (node (lf 9664798854) (lf 85766739034123) (lf 1044953871812329508) (lf 9664798854)) (node (lf 26941055082509) (lf 13690912844) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535523156041) (lf 7527109351664846848054) (lf 44535523156041) (lf 44535523156041)) (node (lf 2105535) (lf 7674593206973476683784) (lf 2105535) (lf 2105535))) (node (node (lf 14027071633) (lf 9060286516) (lf 1044943977952362558) (lf 14027071633)) (node (lf 11437512784544503578662) (lf 8486367050803601473564) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1843407) (lf 8265123235300205346880) (lf 1843407) (lf 1843407)) (node (lf 3211559) (lf 6051252709085342334988) (lf 3211559) (lf 3211559))) (node (node (lf 51129505521677) (lf 1008918475777507404) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953575599) (lf 1116998268757737512) (lf 12953575599) (lf 12953575599)) (node (lf 131407277777095) (lf 9150639026026098540640) (lf 131407277777095) (lf 131407277777095)) (node (lf 3490125) (lf 1044943975133790228) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1138823) (lf 327691) (lf 6494001599448057430048) (lf 1138823)) (node (lf 55528894341157) (lf 15704342572) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291233317385855918090) (lf 1117015860944044076) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 111830139851395718072385586) (lf 7453151213295266594824) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 112710479126669) (lf 100059182333963) (lf 1071957877524906022) (lf 112710479126669)) (node (lf 7449468967) (lf 125359358771296) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 1116992771199664182) (lf 1728595) (lf 1728595)) (node (lf 3350935) (lf 855785093397463048) (lf 3350935) (lf 3350935))) (node (node (lf 12013723795) (lf 837769595577647158) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 8412697168098940895260) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272225) (lf 128649974693960) (lf 15101272225) (lf 15101272225)) (node (lf 3506477) (lf 7969759128750899150860) (lf 3506477) (lf 3506477))) (node (node (lf 846764701413228692) (lf 1026940568519524363) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 106115691421857) (lf 126450683002920) (lf 106115691421857) (lf 106115691421857)) (node (lf 9076870068535266164902) (lf 738672810515529750) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3318163) (lf 7674584207470803320854) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483134469) (lf 12885426187) (lf 6272640672762163413028) (lf 2483134469)) (node (lf 88859811120685952419553286) (lf 12214403126) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 51132727140365) (lf 1008911876090232884) (lf 51132727140365) (lf 51132727140365)) (node (lf 7986798647) (lf 1044917586049024008) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302673) (lf 128649974317067) (lf 972878685991010346) (lf 1302673)) (node (lf 4362477613) (lf 1116978477548240924) (lf 4362477613) (lf 4362477613)) (node (lf 65426780905495) (lf 8486484158687564480566) (lf 65426780905495) (lf 65426780905495)) (node (lf 3326221) (lf 7969930263337716285448) (lf 3326221) (lf 3326221))) (node (node (lf 10256777044238822162438) (lf 1008908580441292858) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105016045559979) (lf 119852807585832) (lf 105016045559979) (lf 105016045559979)) (node (lf 15504007363) (lf 8412697194487219961932) (lf 15504007363) (lf 15504007363)) (node (lf 3473723) (lf 1044953870201716748) (lf 3473723) (lf 3473723))) (node (node (lf 12819095707) (lf 1053967664244621323) (lf 12819095707) (lf 12819095707)) (node (lf 9445602264933595545760) (lf 5771788332) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 130307900334283) (lf 936838890701586468) (lf 130307900334283) (lf 130307900334283)) (node (lf 3391851) (lf 127555698081814) (lf 3391851) (lf 3391851)))) (node (node (node (lf 581639) (lf 15436144742) (lf 7305703376888051138596) (lf 581639)) (node (lf 1400875) (lf 136351925076026) (lf 1400875) (lf 1400875)) (node (lf 5436465223) (lf 125351037157428) (lf 5436465223) (lf 5436465223)) (node (lf 141303956185273) (lf 1044923083607244808) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3288473613) (lf 119856096297004) (lf 891817192172601406) (lf 3288473613)) (node (lf 12550856883) (lf 981870486713958428) (lf 12550856883) (lf 12550856883)) (node (lf 12765696388745191374874) (lf 8265123232001670463546) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3195163) (lf 7969660049559096819724) (lf 3195163) (lf 3195163))) (node (node (lf 102815008792731) (lf 1053947873035026443) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564735) (lf 918834384642424872) (lf 1564735) (lf 1564735)) (node (lf 15906676901) (lf 1053967664244621398) (lf 15906676901) (lf 15906676901)) (node (lf 3211591) (lf 7674584206371291693076) (lf 3211591) (lf 3211591))) (node (node (lf 106113677893777) (lf 112160655638556) (lf 106113677893777) (lf 106113677893777)) (node (lf 14161633475) (lf 1008908577555300396) (lf 14161633475) (lf 14161633475)) (node (lf 7449960551) (lf 936857581996605510) (lf 7449960551) (lf 7449960551)) (node (lf 3424627) (lf 6272631660065350516762) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 155659) (lf 3539325) (lf 7969786158045244817434) (lf 155659)) (node (lf 15235063971) (lf 16643981352) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852103) (lf 125351037157420) (lf 48933703852103) (lf 48933703852103)) (node (lf 958563) (lf 7969624018563054534664) (lf 958563) (lf 958563))) (node (node (lf 352267) (lf 981870486713761803) (lf 7305703377987562766374) (lf 352267)) (node (lf 1351106279510458380) (lf 136353133035596) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6510223433) (lf 8633913996089433210934) (lf 6510223433) (lf 6510223433)) (node (lf 140753999085758) (lf 6494019600652427411464) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 1543675923) (lf 119852807651335) (lf 7969930297422576746566) (lf 1543675923)) (node (lf 105015777091751) (lf 1008892084880998428) (lf 105015777091751) (lf 105015777091751)) (node (lf 123159933730974) (lf 8486511185782886891584) (lf 123159933730974) (lf 123159933730974)) (node (lf 3326247) (lf 7305631306099873546252) (lf 3326247) (lf 3326247))) (node (node (lf 10478164982626875768844) (lf 1035940071326973963) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 12819325087) (lf 123151745351720) (lf 12819325087) (lf 12819325087)) (node (lf 128108608413863) (lf 738665113934135304) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342673) (lf 1044953870738587668) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1204363) (lf 1138732) (lf 7453250305681208459296) (lf 1204363)) (node (lf 125355399856260) (lf 12885426228) (lf 125355399856260) (lf 125355399856260)) (node (lf 129206375243971) (lf 837769590141796404) (lf 129206375243971) (lf 129206375243971)) (node (lf 1859795) (lf 8781316786604770230280) (lf 1859795) (lf 1859795))) (node (node (lf 918820095555379338) (lf 105557411561483) (lf 7674737338654227218470) (lf 918820095555379338)) (node (lf 12819243183) (lf 136354743648356) (lf 12819243183) (lf 12819243183)) (node (lf 1794259) (lf 8412634131997808754742) (lf 1794259) (lf 1794259)) (node (lf 3383707) (lf 127555697967112) (lf 3383707) (lf 3383707))) (node (node (lf 7748434236364146507923) (lf 100061329932299) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136902151184567) (lf 8412724189696705167388) (lf 136902151184567) (lf 136902151184567)) (node (lf 123709622460577) (lf 1035947767908483144) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244337) (lf 7674638245168773726220) (lf 3244337) (lf 3244337))) (node (node (lf 1302559) (lf 1053962168901124186) (lf 1302559) (lf 1302559)) (node (lf 106115691323553) (lf 1035947767908483112) (lf 106115691323553) (lf 106115691323553)) (node (lf 136355080093924) (lf 765696607303057434) (lf 136355080093924) (lf 136355080093924)) (node (lf 3490145) (lf 7305658333195195957270) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11074084997) (lf 13690830859) (lf 7305658340891777351716) (lf 11074084997)) (node (lf 127005875364007) (lf 125356540198966) (lf 127005875364007) (lf 127005875364007)) (node (lf 1495245659191222284) (lf 5771952180) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 16712130743) (lf 828747002958528520) (lf 16712130743) (lf 16712130743))) (node (node (lf 1433739) (lf 3490021387) (lf 855785096081817648) (lf 1433739)) (node (lf 91880723694654925561987088) (lf 918820090991181852) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53332287348809) (lf 8486511180285328752694) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260687) (lf 5534689831825006821388) (lf 3260687) (lf 3260687))) (node (node (lf 86871553228934) (lf 1035930178205564986) (lf 86871553228934) (lf 86871553228934)) (node (lf 105015911276699) (lf 100059182432296) (lf 105015911276699) (lf 105015911276699)) (node (lf 8634112179769926238370) (lf 8412724216084984234060) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3277119) (lf 6051225691885624573972) (lf 3277119) (lf 3277119))) (node (node (lf 1564831) (lf 1053968763756265483) (lf 1564831) (lf 1564831)) (node (lf 1597507) (lf 126450682724396) (lf 1597507) (lf 1597507)) (node (lf 131407411765419) (lf 127554489901094) (lf 131407411765419) (lf 131407411765419)) (node (lf 3539307) (lf 1044943975268007958) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1630343) (lf 16644137080) (lf 1044931881579446308) (lf 1630343)) (node (lf 90068884532267569981440010) (lf 123158187999296) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731143) (lf 1026940568519524404) (lf 7449731143) (lf 7449731143)) (node (lf 1153058410315186360) (lf 828752500516749320) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 5435957257) (lf 125351036813323) (lf 936857586492899398) (lf 5435957257)) (node (lf 12550824083) (lf 7527091322972686172188) (lf 12550824083) (lf 12550824083)) (node (lf 14698569931) (lf 8634103149472806371386) (lf 14698569931) (lf 14698569931)) (node (lf 3375389) (lf 6272568601973985820684) (lf 3375389) (lf 3375389))) (node (node (lf 120409073885339) (lf 9060401224) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738356211743) (lf 1026920777309929512) (lf 35738356211743) (lf 35738356211743)) (node (lf 56631493189671) (lf 8412724223781565628506) (lf 56631493189671) (lf 56631493189671)) (node (lf 3342663) (lf 7674593213570546450452) (lf 3342663) (lf 3342663))) (node (node (lf 864779649745649808) (lf 126454307012636) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1876173) (lf 105557948629036) (lf 1876173) (lf 1876173)) (node (lf 7449927727) (lf 972891876976427088) (lf 7449927727) (lf 7449927727)) (node (lf 3252619) (lf 7453223280784909303834) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548883) (lf 9060057099) (lf 127555698114586) (lf 548883)) (node (lf 12013887651) (lf 12885426220) (lf 12013887651) (lf 12013887651)) (node (lf 1477229061658452038) (lf 1008926169741606956) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 974931) (lf 5682263782215928414216) (lf 974931) (lf 974931))) (node (node (lf 1400971) (lf 1035913683047514123) (lf 1044931881713664038) (lf 1400971)) (node (lf 3288719403) (lf 15435874390) (lf 3288719403) (lf 3288719403)) (node (lf 123709085573325) (lf 864791189785149494) (lf 123709085573325) (lf 123709085573325)) (node (lf 17249018081) (lf 1044928581165465608) (lf 17249018081) (lf 17249018081))) (node (node (lf 1812127763) (lf 125351036878859) (lf 1044953874362466378) (lf 1812127763)) (node (lf 135802102669479) (lf 8412634117704157593628) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287299617) (lf 981896874993221704) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195179) (lf 1044925282898968588) (lf 3195179) (lf 3195179))) (node (node (lf 86322065875085) (lf 119852807929867) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581121) (lf 1008918473160097832) (lf 1581121) (lf 1581121)) (node (lf 135805726941383) (lf 666609718919331852) (lf 135805726941383) (lf 135805726941383)) (node (lf 3342681) (lf 7305604289999667413014) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1597587) (lf 1138740) (lf 972878685319921696) (lf 1597587)) (node (lf 1368103) (lf 14630469684) (lf 1368103) (lf 1368103)) (node (lf 8634004080183119200394) (lf 981884780365135924) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 991349) (lf 6124994647185017716744) (lf 991349) (lf 991349))) (node (node (lf 647185) (lf 119852807553035) (lf 1044949473899970598) (lf 647185)) (node (lf 16040452267) (lf 85764860084252) (lf 16040452267) (lf 16040452267)) (node (lf 14698569875) (lf 981884780365398070) (lf 14698569875) (lf 14698569875)) (node (lf 3260681) (lf 1044939576281907208) (lf 3260681) (lf 3260681))) (node (node (lf 1243022085866012676) (lf 1008906381418037302) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 136352328261814) (lf 8634103132980131954716) (lf 136352328261814) (lf 136352328261814)) (node (lf 7181475939) (lf 1035951066443415624) (lf 7181475939) (lf 7181475939)) (node (lf 3424565) (lf 972878683977744396) (lf 3424565) (lf 3424565))) (node (node (lf 2080595991) (lf 1026943867054456843) (lf 2080595991) (lf 2080595991)) (node (lf 106115557171361) (lf 1035951066443415592) (lf 106115557171361) (lf 106115557171361)) (node (lf 1925227) (lf 792721503602212896) (lf 1925227) (lf 1925227)) (node (lf 3424613) (lf 7453250300183650320406) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1155205) (lf 14630469639) (lf 6494019616045590200356) (lf 1155205)) (node (lf 1035927981531652230) (lf 12482838586) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13758980237) (lf 136347495497780) (lf 13758980237) (lf 13758980237)) (node (lf 2039929) (lf 6051252706886319079432) (lf 2039929) (lf 2039929))) (node (node (lf 1695879) (lf 102263909990444) (lf 127555698294832) (lf 1695879)) (node (lf 105564995960976) (lf 1026906483658686492) (lf 105564995960976) (lf 105564995960976)) (node (lf 1549291054346977352) (lf 9150611981338590085174) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3227925) (lf 6124985642184786214924) (lf 3227925) (lf 3227925))) (node (node (lf 1269787) (lf 1116994971498381370) (lf 1269787) (lf 1269787)) (node (lf 855787295844221082) (lf 112155286732840) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 195720855199780) (lf 9150639015030982262860) (lf 195720855199780) (lf 195720855199780)) (node (lf 3408193) (lf 7305604288900155785236) (lf 3408193) (lf 3408193))) (node (node (lf 53330676293661) (lf 1117021359777448042) (lf 53330676293661) (lf 53330676293661)) (node (lf 11880144581317376917571) (lf 100061329932332) (lf 11880144581317376917571) (lf 11880144581317376917571)) (node (lf 1071986469458493610) (lf 936845487368699952) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3375473) (lf 1044953870872805398) (lf 3375473) (lf 3375473)))) (node (node (node (lf 9740061023700435124228) (lf 85765396856839) (lf 127555698196516) (lf 9740061023700435124228)) (node (lf 837765199679471754) (lf 13690830920) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16040730831) (lf 1026943867054456884) (lf 16040730831) (lf 16040730831)) (node (lf 1007675) (lf 7674584199774221926408) (lf 1007675) (lf 1007675))) (node (node (lf 9731940489) (lf 136348502523948) (lf 972888582535184458) (lf 9731940489)) (node (lf 11363716796102272647188) (lf 8412535038512355262492) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6510321755) (lf 1026926274868215872) (lf 6510321755) (lf 6510321755)) (node (lf 3178785) (lf 7969669056758351577100) (lf 3178785) (lf 3178785))) (node (node (lf 8043618172539944263818) (lf 123154362794056) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 11732417495893667069982) (lf 102260353220648) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 13208400242012121219142) (lf 8634103167064992415834) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3162443) (lf 7305703368091958116372) (lf 3162443) (lf 3162443))) (node (node (lf 1008911880453079184) (lf 426024) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 47833655337027) (lf 112155286896684) (lf 47833655337027) (lf 47833655337027)) (node (lf 131407411994831) (lf 5460866824533992112136) (lf 131407411994831) (lf 131407411994831)) (node (lf 3449251) (lf 7305658335394219212826) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138821) (lf 10469212171) (lf 1044943975536443418) (lf 1138821)) (node (lf 29140078338083) (lf 14630469676) (lf 29140078338083) (lf 29140078338083)) (node (lf 58829979623499) (lf 1117012562409111596) (lf 58829979623499) (lf 58829979623499)) (node (lf 1007667) (lf 6493920521460625080328) (lf 1007667) (lf 1007667))) (node (node (lf 80999653353768227677749252) (lf 2953117707) (lf 909828290939273254) (lf 80999653353768227677749252)) (node (lf 3154468903) (lf 125358956118106) (lf 3154468903) (lf 3154468903)) (node (lf 114912791199888) (lf 918834384642572342) (lf 114912791199888) (lf 114912791199888)) (node (lf 3187075) (lf 7453277314084833198088) (lf 3187075) (lf 3187075))) (node (node (lf 10403094675) (lf 128652189450292) (lf 1071984269159415896) (lf 10403094675)) (node (lf 100617327796375) (lf 981870486714236956) (lf 100617327796375) (lf 100617327796375)) (node (lf 1585320401054597152) (lf 1117004865827602504) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3375405) (lf 7969741114352389636108) (lf 3375405) (lf 3375405))) (node (node (lf 103914654638229) (lf 136347495612427) (lf 103914654638229) (lf 103914654638229)) (node (lf 1441187619047604256) (lf 1117004865827602472) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9076870068535266394310) (lf 909804098797781004) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3473755) (lf 6125057705276382412822) (lf 3473755) (lf 3473755)))) (node (node (node (lf 872488965) (lf 12214951990) (lf 1044943975939096608) (lf 872488965)) (node (lf 56628540153895) (lf 15704342580) (lf 56628540153895) (lf 56628540153895)) (node (lf 1679437) (lf 981886979388424244) (lf 1679437) (lf 1679437)) (node (lf 8121147495) (lf 7305586267904576503816) (lf 8121147495) (lf 8121147495))) (node (node (lf 647215) (lf 123154631229480) (lf 7453277332776530870314) (lf 647215)) (node (lf 1450033) (lf 1008892084880736284) (lf 1450033) (lf 1450033)) (node (lf 1777813) (lf 1053942375477067830) (lf 1777813) (lf 1777813)) (node (lf 3195149) (lf 1044943974328483848) (lf 3195149) (lf 3195149))) (node (node (lf 47830836371475) (lf 864793387331960843) (lf 47830836371475) (lf 47830836371475)) (node (lf 11585104751532957909034) (lf 105557411594280) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15772459235) (lf 981896874993303628) (lf 15772459235) (lf 15772459235)) (node (lf 3522871) (lf 7969885229540465754124) (lf 3522871) (lf 3522871))) (node (node (lf 10805829783) (lf 1053965467436007520) (lf 10805829783) (lf 10805829783)) (node (lf 141300197695649) (lf 102258474123308) (lf 141300197695649) (lf 141300197695649)) (node (lf 13355992209000575352874) (lf 747687706351681572) (lf 13355992209000575352874) (lf 13355992209000575352874)) (node (lf 3408231) (lf 7969786155846221561878) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1105927) (lf 15033491552) (lf 7969759141945038684196) (lf 1105927)) (node (lf 26940786663433) (lf 123157785346106) (lf 26940786663433) (lf 26940786663433)) (node (lf 15906480269) (lf 1026932871938015284) (lf 15906480269) (lf 15906480269)) (node (lf 206716307144792) (lf 7305631303900850290696) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 7600842271574581133446) (lf 112155286667275) (lf 1044943977012838448) (lf 7600842271574581133446)) (node (lf 3691421747) (lf 837755296490618908) (lf 3691421747) (lf 3691421747)) (node (lf 1794139) (lf 8043699252721969889338) (lf 1794139) (lf 1794139)) (node (lf 3277079) (lf 7010429357724455305228) (lf 3277079) (lf 3277079))) (node (node (lf 85232590831888008332066826) (lf 981890277923356683) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953559227) (lf 125351036878888) (lf 12953559227) (lf 12953559227)) (node (lf 15369789605) (lf 1026943867054456918) (lf 15369789605) (lf 15369789605)) (node (lf 3522881) (lf 828750302298767380) (lf 3522881) (lf 3522881))) (node (node (lf 10625756967207516225552) (lf 100066027552796) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1859779) (lf 1053942375476805676) (lf 1859779) (lf 1859779)) (node (lf 15906726093) (lf 114361558327376) (lf 15906726093) (lf 15906726093)) (node (lf 3482023) (lf 828750302701420570) (lf 3482023) (lf 3482023)))) (node (node (node (lf 79174032212100) (lf 819740903416971292) (lf 7969885242734605287460) (lf 79174032212100)) (node (lf 8633913991695749628042) (lf 15301640264) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1695943) (lf 1053967664244621364) (lf 1695943) (lf 1695943)) (node (lf 2105533) (lf 6494001586253917896712) (lf 2105533) (lf 2105533))) (node (node (lf 10805715081) (lf 100064886702132) (lf 127557845844056) (lf 10805715081)) (node (lf 30239992635415) (lf 8264979100320919928860) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510321693) (lf 9150503900445091135552) (lf 6510321693) (lf 6510321693)) (node (lf 3326241) (lf 828747003226963980) (lf 3326241) (lf 3326241))) (node (node (lf 18143888236557) (lf 128652189450312) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691405471) (lf 981890277923356712) (lf 106115691405471) (lf 106115691405471)) (node (lf 131407277777123) (lf 9150639022727563657306) (lf 131407277777123) (lf 131407277777123)) (node (lf 3375437) (lf 7674701299961603538964) (lf 3375437) (lf 3375437))) (node (node (lf 2885984291) (lf 589864) (lf 2885984291) (lf 2885984291)) (node (lf 98530627489893313900199942) (lf 125351037042732) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911023) (lf 6051162634893771505672) (lf 16040911023) (lf 16040911023)) (node (lf 3187075) (lf 828755800259641370) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 155653) (lf 3441021) (lf 8781415875692177211418) (lf 155653)) (node (lf 11208532131) (lf 15301640232) (lf 11208532131) (lf 11208532131)) (node (lf 126457193447558) (lf 1026932871938015276) (lf 126457193447558) (lf 126457193447558)) (node (lf 202317522141232) (lf 7305541231908302716936) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 1138699) (lf 85771235688476) (lf 6494019617145101828134) (lf 1138699)) (node (lf 11068262641749675245580) (lf 119860458373196) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 53331750395977) (lf 837769592020877366) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023663) (lf 7969741112153366380552) (lf 2023663) (lf 2023663))) (node (node (lf 14027202705) (lf 4832264203) (lf 7969930293024530235454) (lf 14027202705)) (node (lf 11437512784544503578646) (lf 918820090991411228) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1843359) (lf 8412697187890150195264) (lf 1843359) (lf 1843359)) (node (lf 3227943) (lf 6125039685380314759180) (lf 3227943) (lf 3227943))) (node (node (lf 51129237020685) (lf 1008918473160097803) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953575583) (lf 112155286896680) (lf 12953575583) (lf 12953575583)) (node (lf 131407277777063) (lf 9150639028225121796196) (lf 131407277777063) (lf 131407277777063)) (node (lf 3539277) (lf 7969930269934786052116) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1204359) (lf 1138728) (lf 828753601639006240) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 16643981356) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99740291233317385788735498) (lf 1117018059967332396) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023651) (lf 7674512142180183867400) (lf 2023651) (lf 2023651))) (node (node (lf 702640716170477700) (lf 102258474024971) (lf 7305766428382346068006) (lf 702640716170477700)) (node (lf 7449600047) (lf 128657893703776) (lf 7449600047) (lf 7449600047)) (node (lf 6107619411) (lf 918834385313693750) (lf 6107619411) (lf 6107619411)) (node (lf 3449251) (lf 891813890416492552) (lf 3449251) (lf 3449251))) (node (node (lf 14161207443) (lf 100064618414134) (lf 14161207443) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 8486484144393913319452) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 17248821457) (lf 136347495612488) (lf 17248821457) (lf 17248821457)) (node (lf 3522861) (lf 1044928581433901068) (lf 3522861) (lf 3522861))) (node (node (lf 846764701413228684) (lf 1026940571136852058) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115691389105) (lf 136347495612456) (lf 106115691389105) (lf 106115691389105)) (node (lf 9076870067985174806694) (lf 101165137092630) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408225) (lf 7969732112650693017622) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2483200005) (lf 1105992) (lf 6494001601647080685604) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 12214517814) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1495245659191222346) (lf 1026926274868150324) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 7986667575) (lf 5903651732698609958920) (lf 7986667575) (lf 7986667575))) (node (node (lf 1433745) (lf 128652189450280) (lf 127555698245674) (lf 1433745)) (node (lf 3288702993) (lf 85765396987932) (lf 3288702993) (lf 3288702993)) (node (lf 12618104419557713788998) (lf 8634058111277509328950) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3162383) (lf 1044949471886704648) (lf 3162383) (lf 3162383))) (node (node (lf 84023517546408279781031942) (lf 1026922976333217803) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105016045559963) (lf 123151745122344) (lf 105016045559963) (lf 105016045559963)) (node (lf 15504007331) (lf 8486484170782192386124) (lf 15504007331) (lf 15504007331)) (node (lf 3506491) (lf 5682272796012252938260) (lf 3506491) (lf 3506491))) (node (node (lf 1302683) (lf 1117018060974129252) (lf 1302683) (lf 1302683)) (node (lf 9445602264933595480224) (lf 119852807651372) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 130307900137643) (lf 127554355683364) (lf 130307900137643) (lf 130307900137643)) (node (lf 3441003) (lf 7674701301061115166742) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1122439) (lf 15436177510) (lf 7453277329477995986980) (lf 1122439)) (node (lf 58827831877675) (lf 12885491776) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449747535) (lf 126450683002932) (lf 7449747535) (lf 7449747535)) (node (lf 141303956054201) (lf 6125057697579801018376) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 5435957261) (lf 123154362794028) (lf 936853188446388286) (lf 5435957261)) (node (lf 12282388643) (lf 1008892084880834588) (lf 12282388643) (lf 12282388643)) (node (lf 12765696388745191309338) (lf 8412697184591615311930) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3244315) (lf 1044916486805815308) (lf 3244315) (lf 3244315))) (node (node (lf 120407194837147) (lf 1116998268757737483) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738356244535) (lf 100061329932328) (lf 35738356244535) (lf 35738356244535)) (node (lf 1062977070778040484) (lf 1117018059967332438) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3227975) (lf 1044925283435839508) (lf 3227975) (lf 3227975))) (node (node (lf 123705863938193) (lf 10469687324) (lf 123705863938193) (lf 123705863938193)) (node (lf 15235375299) (lf 1026922976333217836) (lf 15235375299) (lf 15235375299)) (node (lf 7449960527) (lf 936857582399258694) (lf 7449960527) (lf 7449960527)) (node (lf 3473779) (lf 6493992588950267789338) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 286731) (lf 3383707) (lf 891813891624452122) (lf 286731)) (node (lf 11476983971) (lf 426028) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453641) (lf 126450683002924) (lf 44535120453641) (lf 44535120453641)) (node (lf 958547) (lf 1044912088490803208) (lf 958547) (lf 958547))) (node (node (lf 614411) (lf 981870490002604060) (lf 7453277330577507614758) (lf 614411)) (node (lf 1351104630041640972) (lf 14630469718) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 53331750363153) (lf 9150422830154240180278) (lf 53331750363153) (lf 53331750363153)) (node (lf 2105593) (lf 828755799051681800) (lf 2105593) (lf 2105593))) (node (node (lf 1812111379) (lf 119852807651339) (lf 1044949476047454278) (lf 1812111379)) (node (lf 105015777091735) (lf 918820091662532636) (lf 105015777091735) (lf 105015777091735)) (node (lf 1843297) (lf 8634085138372831739968) (lf 1843297) (lf 1843297)) (node (lf 3424553) (lf 7969714092754625363980) (lf 3424553) (lf 3424553))) (node (node (lf 88521223397525) (lf 1053954470104891403) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819292335) (lf 125351037042728) (lf 12819292335) (lf 12819292335)) (node (lf 131407143526599) (lf 909801899371872264) (lf 131407143526599) (lf 131407143526599)) (node (lf 3359063) (lf 6051225692985136201750) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1335435) (lf 425991) (lf 7305703374689027883040) (lf 1335435)) (node (lf 125355399856260) (lf 589876) (lf 125355399856260) (lf 125355399856260)) (node (lf 129207314784459) (lf 864791188308672564) (lf 129207314784459) (lf 129207314784459)) (node (lf 1859763) (lf 5682272789415183171592) (lf 1859763) (lf 1859763))) (node (node (lf 918820095354028164) (lf 9060286504) (lf 7969885243834116915238) (lf 918820095354028164)) (node (lf 16040468655) (lf 128658296356966) (lf 16040468655) (lf 16040468655)) (node (lf 1728707) (lf 8486421108292781178934) (lf 1728707) (lf 1728707)) (node (lf 3178761) (lf 1071957875511640072) (lf 3178761) (lf 3178761))) (node (node (lf 1220629) (lf 981884783653765174) (lf 1220629) (lf 1220629)) (node (lf 12886417590) (lf 8486511165991677591580) (lf 12886417590) (lf 12886417590)) (node (lf 1153045214162190496) (lf 1053962166686400584) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3309873) (lf 7969786150348663422988) (lf 3309873) (lf 3309873))) (node (node (lf 2214846491) (lf 1117012562409111563) (lf 2214846491) (lf 2214846491)) (node (lf 141300197744817) (lf 1053962166686400552) (lf 141300197744817) (lf 141300197744817)) (node (lf 15638249700) (lf 101165405528090) (lf 15638249700) (lf 15638249700)) (node (lf 3514795) (lf 7674593214670058078230) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122437) (lf 1106006) (lf 7674593222366639472676) (lf 1122437)) (node (lf 819750800901554310) (lf 128655075131446) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14027432139) (lf 119852807815220) (lf 14027432139) (lf 14027432139)) (node (lf 2023655) (lf 7010456377123196321800) (lf 2023655) (lf 2023655))) (node (node (lf 1695883) (lf 9328558124) (lf 891813893100847152) (lf 1695883)) (node (lf 105564995960976) (lf 85767678689308) (lf 105564995960976) (lf 105564995960976)) (node (lf 66526963769431) (lf 8634085132875273601078) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293455) (lf 5682263784414951669772) (lf 3293455) (lf 3293455))) (node (node (lf 100065692762246) (lf 1053944574500093963) (lf 100065692762246) (lf 100065692762246)) (node (lf 105015911211163) (lf 102258474123304) (lf 105015911211163) (lf 105015911211163)) (node (lf 1876069) (lf 8634085144969901506636) (lf 1876069) (lf 1876069)) (node (lf 3309887) (lf 6125012668180596998164) (lf 3309887) (lf 3309887))) (node (node (lf 1318945) (lf 1117019159478976523) (lf 1318945) (lf 1318945)) (node (lf 5033746499) (lf 128649974415404) (lf 5033746499) (lf 5033746499)) (node (lf 129207851638955) (lf 101166479269930) (lf 129207851638955) (lf 129207851638955)) (node (lf 3285391) (lf 7674755344256643710998) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122313) (lf 85764591550475) (lf 891813892295540772) (lf 1122313)) (node (lf 102816082649251) (lf 125357211287616) (lf 102816082649251) (lf 102816082649251)) (node (lf 14027448523) (lf 1035947767908483124) (lf 14027448523) (lf 14027448523)) (node (lf 1153058410315055288) (lf 7010501413119470108680) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 3288604689) (lf 126450682658827) (lf 972886383511928902) (lf 3288604689)) (node (lf 837769598262853778) (lf 819740899860201500) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14698569883) (lf 918839882200711232) (lf 14698569883) (lf 14698569883)) (node (lf 3440925) (lf 6493929530858903093260) (lf 3440925) (lf 3440925))) (node (node (lf 120409073868947) (lf 5771952139) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638576148527) (lf 1035927976698888232) (lf 34638576148527) (lf 34638576148527)) (node (lf 65428391780423) (lf 8634085152666482901082) (lf 65428391780423) (lf 65428391780423)) (node (lf 3424585) (lf 7969741118750436147220) (lf 3424585) (lf 3424585))) (node (node (lf 1008894837821505680) (lf 128653330300956) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1679493) (lf 981890277923356716) (lf 1679493) (lf 1679493)) (node (lf 61030076833839) (lf 127557308424272) (lf 61030076833839) (lf 61030076833839)) (node (lf 3375481) (lf 1044925283838492698) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 548899) (lf 9060401163) (lf 7453340374375221149722) (lf 548899)) (node (lf 15235113123) (lf 589868) (lf 15235113123) (lf 15235113123)) (node (lf 1477229061188665352) (lf 1026940568519524396) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 974899) (lf 5903624711100845686792) (lf 974899) (lf 974899))) (node (node (lf 1663115) (lf 1116978477548142603) (lf 8781442903887011250214) (lf 1663115)) (node (lf 3288719399) (lf 15704342614) (lf 3288719399) (lf 3288719399)) (node (lf 123709085556881) (lf 8043645207327418089526) (lf 123709085556881) (lf 123709085556881)) (node (lf 17249018049) (lf 828759097586614280) (lf 17249018049) (lf 17249018049))) (node (node (lf 3422740499) (lf 125353654517812) (lf 1044953874765119568) (lf 3422740499)) (node (lf 135802102669463) (lf 8486421093999130017820) (lf 135802102669463) (lf 135802102669463)) (node (lf 1585320401323098192) (lf 1008918473160097864) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3244331) (lf 6272640659568023879692) (lf 3244331) (lf 3244331))) (node (node (lf 103914386186389) (lf 125351037157387) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738356162593) (lf 1026932871938015272) (lf 35738356162593) (lf 35738356162593)) (node (lf 135805726941351) (lf 738667312957390860) (lf 135805726941351) (lf 135805726941351)) (node (lf 3359067) (lf 7674539171474529533974) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597603) (lf 12214255623) (lf 127555698163744) (lf 1597603)) (node (lf 25841275035683) (lf 15033172020) (lf 25841275035683) (lf 25841275035683)) (node (lf 8634058124478226456714) (lf 1008906378532012084) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 958565) (lf 6272568599774962565128) (lf 958565) (lf 958565))) (node (node (lf 253963) (lf 119856096297000) (lf 1044953871946547238) (lf 253963)) (node (lf 12819226791) (lf 85765396955164) (lf 12819226791) (lf 12819226791)) (node (lf 1777875) (lf 1008906378532274230) (lf 1777875) (lf 1777875)) (node (lf 3293449) (lf 7453376393276635529224) (lf 3293449) (lf 3293449))) (node (node (lf 10537312403) (lf 1026920777309929483) (lf 10537312403) (lf 10537312403)) (node (lf 16644571321) (lf 3490021416) (lf 16644571321) (lf 16644571321)) (node (lf 7181492323) (lf 1053965465221333064) (lf 7181492323) (lf 7181492323)) (node (lf 3473717) (lf 127555697999884) (lf 3473717) (lf 3473717))) (node (node (lf 4228112411) (lf 1035951068658057312) (lf 4228112411) (lf 4228112411)) (node (lf 106115557105825) (lf 1117018059967332392) (lf 106115557105825) (lf 106115557105825)) (node (lf 61030076604459) (lf 891800695404544032) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457381) (lf 828759098526138390) (lf 3457381) (lf 3457381)))) (node (node (node (lf 11074183301) (lf 14630838362) (lf 7010528450110397169700) (lf 11074183301)) (node (lf 8486322024707295297670) (lf 112162668904506) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130305886871693) (lf 112155958018100) (lf 130305886871693) (lf 130305886871693)) (node (lf 1693419988264583256) (lf 6125039683181291503624) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1433759) (lf 105557411594251) (lf 7305766433879904206896) (lf 1433759)) (node (lf 105564995960976) (lf 1035913683047645212) (lf 105564995960976) (lf 105564995960976)) (node (lf 1549304248956297302) (lf 9150639002936354357302) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3162391) (lf 6272559594774731063308) (lf 3162391) (lf 3162391))) (node (node (lf 50031738724379) (lf 105557948629003) (lf 50031738724379) (lf 50031738724379)) (node (lf 855787295844155546) (lf 5771788328) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15638241507) (lf 1026940568519524438) (lf 15638241507) (lf 15638241507)) (node (lf 3440961) (lf 6051252713483388846100) (lf 3440961) (lf 3440961))) (node (node (lf 10625612834976808796176) (lf 10469310492) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1630403) (lf 981884780365135916) (lf 1630403) (lf 1630403)) (node (lf 1062978719843958954) (lf 936845487771353136) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 3408241) (lf 6051252716781923729434) (lf 3408241) (lf 3408241)))) (node (node (node (lf 9740205138888510980100) (lf 85765396856843) (lf 1071957877390688292) (lf 9740205138888510980100)) (node (lf 1053937981793255562) (lf 704584) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 13893198023) (lf 1035951066443415604) (lf 13893198023) (lf 13893198023)) (node (lf 1007709) (lf 7969732104954111623176) (lf 1007709) (lf 1007709))) (node (node (lf 10805715085) (lf 136347495268363) (lf 127556906319946) (lf 10805715085)) (node (lf 1387172460461588500) (lf 9150404801462079504412) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6241869901) (lf 1116998268757803072) (lf 6241869901) (lf 6241869901)) (node (lf 3211553) (lf 6051225687487578062860) (lf 3211553) (lf 3211553))) (node (node (lf 8043618172539877081226) (lf 125353654517832) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11732412989545260630046) (lf 1026922976333217832) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 13208400242012121219110) (lf 9150612001129799385178) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3195211) (lf 891813891221798932) (lf 3195211) (lf 3195211))) (node (node (lf 1008911880453062800) (lf 12214255656) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 56629748359235) (lf 5771952172) (lf 56629748359235) (lf 56629748359235)) (node (lf 16040943823) (lf 5534653800828964536328) (lf 16040943823) (lf 16040943823)) (node (lf 3473785) (lf 7453232287984164061210) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1204357) (lf 10470121500) (lf 1044953871141240858) (lf 1204357)) (node (lf 29140078370853) (lf 15033172012) (lf 29140078370853) (lf 29140078370853)) (node (lf 58829174300739) (lf 1026943867054456876) (lf 58829174300739) (lf 58829174300739)) (node (lf 811091) (lf 828743704423596040) (lf 811091) (lf 811091))) (node (node (lf 81000833945388945089052676) (lf 9328492584) (lf 936849888703545382) (lf 81000833945388945089052676)) (node (lf 4228243499) (lf 126458467762266) (lf 4228243499) (lf 4228243499)) (node (lf 1008921229322190992) (lf 100061330079798) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3195139) (lf 7674638242969750470664) (lf 3195139) (lf 3195139))) (node (node (lf 12013707411) (lf 136347495333899) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322647) (lf 1026906483659030556) (lf 135802505322647) (lf 135802505322647)) (node (lf 12986944727638820388896) (lf 119852807929928) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3391789) (lf 1044926382410612748) (lf 3391789) (lf 3391789))) (node (node (lf 103914654638221) (lf 1008926169741606923) (lf 103914654638221) (lf 103914654638221)) (node (lf 175926222913568) (lf 119852807929896) (lf 175926222913568) (lf 175926222913568)) (node (lf 9076870068535266394278) (lf 738671711003901972) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490139) (lf 6272631657866327261206) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1409359877) (lf 12483354682) (lf 7969930276531855818784) (lf 1409359877)) (node (lf 30239724199971) (lf 16643981364) (lf 30239724199971) (lf 30239724199971)) (node (lf 51132727140427) (lf 1026922976333217844) (lf 51132727140427) (lf 51132727140427)) (node (lf 8121147479) (lf 7453160220494521352200) (lf 8121147479) (lf 8121147479))) (node (node (lf 81605370723245044590002182) (lf 125351036780555) (lf 7674638261661448142890) (lf 81605370723245044590002182)) (node (lf 4362477615) (lf 1026906483658653724) (lf 4362477615) (lf 4362477615)) (node (lf 14497235092) (lf 1116992771199778870) (lf 14497235092) (lf 14497235092)) (node (lf 3244301) (lf 8781541966586139164680) (lf 3244301) (lf 3244301))) (node (node (lf 47832447049751) (lf 102263910105146) (lf 47832447049751) (lf 47832447049751)) (node (lf 11585104751532957909018) (lf 4832198696) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15369789635) (lf 1035940071327055948) (lf 15369789635) (lf 15369789635)) (node (lf 3359035) (lf 1044943974596919308) (lf 3359035) (lf 3359035))) (node (node (lf 12819112095) (lf 1117015861950873696) (lf 12819112095) (lf 12819112095)) (node (lf 141300197630113) (lf 105557411659820) (lf 141300197630113) (lf 141300197630113)) (node (lf 13355992207350703931434) (lf 101166076616740) (lf 13355992207350703931434) (lf 13355992207350703931434)) (node (lf 3424615) (lf 891813891356016662) (lf 3424615) (lf 3424615)))) (node (node (node (lf 73735) (lf 15033171979) (lf 1044928583044513828) (lf 73735)) (node (lf 26940786647049) (lf 125356808634426) (lf 26940786647049) (lf 26940786647049)) (node (lf 1062963875027697804) (lf 1117004865827602484) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 136905775456473) (lf 7453205256490795139080) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1187857) (lf 9060401196) (lf 7969930285327948841008) (lf 1187857)) (node (lf 3959857203) (lf 864776894657495068) (lf 3959857203) (lf 3959857203)) (node (lf 51133398212635) (lf 8265060181606887161914) (lf 51133398212635) (lf 51133398212635)) (node (lf 3293463) (lf 7305577262904345001996) (lf 3293463) (lf 3293463))) (node (node (lf 85232590957989897477251082) (lf 1008911878707740736) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12685107357) (lf 126450682724392) (lf 12685107357) (lf 12685107357)) (node (lf 15906709733) (lf 1053965465221333078) (lf 15906709733) (lf 15906709733)) (node (lf 3547567) (lf 7305631310497920057364) (lf 3547567) (lf 3547567))) (node (node (lf 106113677910173) (lf 102265050841116) (lf 106113677910173) (lf 106113677910173)) (node (lf 13624729795) (lf 1116992771199516716) (lf 13624729795) (lf 13624729795)) (node (lf 15906676941) (lf 118759604838488) (lf 15906676941) (lf 15906676941)) (node (lf 3539313) (lf 7305631313796454940698) (lf 3539313) (lf 3539313)))) (node (node (node (lf 79174032212100) (lf 837755296490422283) (lf 1044943976207532068) (lf 79174032212100)) (node (lf 26941055131685) (lf 15435874376) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714439) (lf 1117018059967332404) (lf 16040714439) (lf 16040714439)) (node (lf 1941693) (lf 828753600028393480) (lf 1941693) (lf 1941693))) (node (node (lf 11879456905) (lf 102258474123275) (lf 1071975470918910040) (lf 11879456905)) (node (lf 34638307581975) (lf 8412553052910864777244) (lf 34638307581975) (lf 34638307581975)) (node (lf 6241755165) (lf 1008911876090413120) (lf 6241755165) (lf 6241755165)) (node (lf 3195173) (lf 7305604284502109274124) (lf 3195173) (lf 3195173))) (node (node (lf 15944730714125) (lf 136348502523976) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575611) (lf 1008911876090232872) (lf 12953575611) (lf 12953575611)) (node (lf 128108608643271) (lf 8486529217773582450784) (lf 128108608643271) (lf 128108608643271)) (node (lf 3391821) (lf 7969849205141493235732) (lf 3391821) (lf 3391821))) (node (node (lf 3422855203) (lf 13690830888) (lf 3422855203) (lf 3422855203)) (node (lf 98531217785703672605851654) (lf 136347495497772) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1076488969238724782) (lf 6124949611188743929864) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3219847) (lf 7010528444612839030810) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 286725) (lf 3473789) (lf 7305703371390492999706) (lf 286725)) (node (lf 11476967587) (lf 15435874344) (lf 11476967587) (lf 11476967587)) (node (lf 126457663250566) (lf 1117004865827602476) (lf 126457663250566) (lf 126457663250566)) (node (lf 202317522141232) (lf 7453115184498247565320) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 106507) (lf 918820095219302428) (lf 828755801064947750) (lf 106507)) (node (lf 1351106279510458404) (lf 123158993305676) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5436448841) (lf 8264979114614571089974) (lf 5436448841) (lf 5436448841)) (node (lf 2023615) (lf 1044926382142177288) (lf 2023615) (lf 2023615))) (node (node (lf 7674638256168252833928) (lf 112159514787892) (lf 1044953873557159998) (lf 7674638256168252833928)) (node (lf 105015777091763) (lf 85767678918684) (lf 105015777091763) (lf 105015777091763)) (node (lf 1794255) (lf 8634058116775067467840) (lf 1794255) (lf 1794255)) (node (lf 3260711) (lf 6272613637970259607564) (lf 3260711) (lf 3260711))) (node (node (lf 10478164982626875817996) (lf 1008918476045942860) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12819325111) (lf 5771952168) (lf 12819325111) (lf 12819325111)) (node (lf 135805324288199) (lf 666607519493423112) (lf 135805324288199) (lf 135805324288199)) (node (lf 3211601) (lf 1044949472692011028) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1335431) (lf 1105964) (lf 7305658338692754096160) (lf 1335431)) (node (lf 11074289796) (lf 12214255668) (lf 11074289796) (lf 11074289796)) (node (lf 129206509478091) (lf 1053968763756265516) (lf 129206509478091) (lf 129206509478091)) (node (lf 2023635) (lf 7969660047360073564168) (lf 2023635) (lf 2023635))) (node (node (lf 7526974222789667537028) (lf 102263909990440) (lf 7969849215037097885734) (lf 7526974222789667537028)) (node (lf 11879702699) (lf 136354475212896) (lf 11879702699) (lf 11879702699)) (node (lf 5839151171) (lf 8043699250522946633782) (lf 5839151171) (lf 5839151171)) (node (lf 3482023) (lf 936849886690279432) (lf 3482023) (lf 3482023))) (node (node (lf 12013756563) (lf 918834384642424843) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 8634058096983858167836) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101206689) (lf 1008926169741606984) (lf 15101206689) (lf 15101206689)) (node (lf 3178801) (lf 828759097855049740) (lf 3178801) (lf 3178801))) (node (node (lf 846763051944411276) (lf 1035947767908483083) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115691389089) (lf 1008926169741606952) (lf 106115691389089) (lf 106115691389089)) (node (lf 136904835916005) (lf 127553416159254) (lf 136904835916005) (lf 136904835916005)) (node (lf 3440993) (lf 6494001593950499291158) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9463472261) (lf 1138760) (lf 828753601907441700) (lf 9463472261)) (node (lf 100617059360931) (lf 119858981978166) (lf 100617059360931) (lf 100617059360931)) (node (lf 12249052440094493458444) (lf 1053947873035026484) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 2040055) (lf 6125012661583527231496) (lf 2040055) (lf 2040055))) (node (node (lf 1695889) (lf 136348502523944) (lf 7674755355251759988778) (lf 1695889)) (node (lf 4362477609) (lf 819740897712635932) (lf 4362477609) (lf 4362477609)) (node (lf 12618104419557713788950) (lf 9150566945342316298294) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3211535) (lf 1044953869933281288) (lf 3211535) (lf 3211535))) (node (node (lf 100615985488019) (lf 1026922978950807610) (lf 100615985488019) (lf 100615985488019)) (node (lf 103916399583387) (lf 125351036813352) (lf 103916399583387) (lf 103916399583387)) (node (lf 15772442819) (lf 8634058123372137234508) (lf 15772442819) (lf 15772442819)) (node (lf 3522875) (lf 7674521155976508391444) (lf 3522875) (lf 3522875))) (node (node (lf 12819095703) (lf 1117018059967332363) (lf 12819095703) (lf 12819095703)) (node (lf 9445602264933327044768) (lf 123151745187884) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 131407411962059) (lf 101166210785318) (lf 131407411962059) (lf 131407411962059)) (node (lf 3457387) (lf 7674737329858134196246) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1237127) (lf 15704342539) (lf 7674638258362913259556) (lf 1237127)) (node (lf 90067113590792198824411146) (lf 12885606464) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5302214727) (lf 136347495612468) (lf 5302214727) (lf 5302214727)) (node (lf 136904835801273) (lf 6272631650169745866760) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2214731785) (lf 123151745122315) (lf 972881985465417790) (lf 2214731785)) (node (lf 12282388627) (lf 1026906483658752028) (lf 12282388627) (lf 12282388627)) (node (lf 104576584816600607743361050) (lf 8634058113476532584506) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3277083) (lf 8781316788803793485836) (lf 3277083) (lf 3277083))) (node (node (lf 102814874558611) (lf 112159514787912) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356244527) (lf 981884780365135912) (lf 35738356244527) (lf 35738356244527)) (node (lf 1892455) (lf 1053968763756265558) (lf 1892455) (lf 1892455)) (node (lf 3260743) (lf 828753600833699860) (lf 3260743) (lf 3260743))) (node (node (lf 123708011454621) (lf 119857237147676) (lf 123708011454621) (lf 123708011454621)) (node (lf 1679555) (lf 1035930175722176556) (lf 1679555) (lf 1679555)) (node (lf 7449960495) (lf 972886379418288198) (lf 7449960495) (lf 7449960495)) (node (lf 3506547) (lf 828752501724708890) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 548875) (lf 1105931) (lf 936849887898239002) (lf 548875)) (node (lf 12013854883) (lf 12214255660) (lf 12013854883) (lf 12013854883)) (node (lf 48933166964745) (lf 128649974693932) (lf 48933166964745) (lf 48933166964745)) (node (lf 1007735) (lf 8781280757807751200776) (lf 1007735) (lf 1007735))) (node (node (lf 1155211) (lf 1008892084880637963) (lf 7674638259462424887334) (lf 1155211)) (node (lf 1351106279510409228) (lf 15033172054) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5436416017) (lf 864791188845625398) (lf 5436416017) (lf 5436416017)) (node (lf 2105569) (lf 7305676339897124077576) (lf 2105569) (lf 2105569))) (node (node (lf 3422724115) (lf 123154631229492) (lf 1044953874094030918) (lf 3422724115)) (node (lf 135802505339063) (lf 8043699236229295472668) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332555800609) (lf 9150593972437638709312) (lf 53332555800609) (lf 53332555800609)) (node (lf 3457321) (lf 7674584201973245181964) (lf 3457321) (lf 3457321))) (node (node (lf 88521223397517) (lf 1117004865827602443) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819292319) (lf 128649974579240) (lf 12819292319) (lf 12819292319)) (node (lf 131407143526567) (lf 909801899774525448) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490135) (lf 6125012669280108625942) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1597579) (lf 1105972) (lf 7969786161343779700768) (lf 1597579)) (node (lf 125355399856260) (lf 13690830900) (lf 125355399856260) (lf 125355399856260)) (node (lf 129207314768067) (lf 918834384642424884) (lf 129207314768067) (lf 129207314768067)) (node (lf 1728691) (lf 5903633718300100444168) (lf 1728691) (lf 1728691))) (node (node (lf 139275) (lf 9328721960) (lf 1044943976341749798) (lf 139275)) (node (lf 11745452199) (lf 136354877866086) (lf 11745452199) (lf 11745452199)) (node (lf 1728659) (lf 8633995060882726027318) (lf 1728659) (lf 1728659)) (node (lf 3211529) (lf 7305766411889671651336) (lf 3211529) (lf 3211529))) (node (node (lf 10182836931262867980292) (lf 1008906381149601846) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 136352328261814) (lf 8634085118581622439964) (lf 136352328261814) (lf 136352328261814)) (node (lf 1859683) (lf 1117012562409111624) (lf 1859683) (lf 1859683)) (node (lf 3375413) (lf 1044931879968833548) (lf 3375413) (lf 3375413))) (node (node (lf 2214846487) (lf 1117012563684425818) (lf 2214846487) (lf 2214846487)) (node (lf 141300197744801) (lf 1117012562409111592) (lf 141300197744801) (lf 141300197744801)) (node (lf 16644907238) (lf 909811795379175450) (lf 16644907238) (lf 16644907238)) (node (lf 3375461) (lf 7969741119849947774998) (lf 3375461) (lf 3375461)))) (node (node (node (lf 10000375941) (lf 704523) (lf 7969741127546529169444) (lf 10000375941)) (node (lf 1035923583015338118) (lf 136351656640566) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724082829) (lf 123151745351732) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023607) (lf 7305604282303086018568) (lf 2023607) (lf 2023607))) (node (node (lf 1302663) (lf 100059182366731) (lf 936849889374634032) (lf 1302663)) (node (lf 12886352046) (lf 981870486713892892) (lf 12886352046) (lf 12886352046)) (node (lf 66526426882121) (lf 9150593966940080570422) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326223) (lf 5903624713299868942348) (lf 3326223) (lf 3326223))) (node (node (lf 100066162565254) (lf 1053944576715079738) (lf 100066162565254) (lf 100066162565254)) (node (lf 102816351084699) (lf 105557411659816) (lf 102816351084699) (lf 102816351084699)) (node (lf 195720855199842) (lf 9150593979034708475980) (lf 195720855199842) (lf 195720855199842)) (node (lf 3350935) (lf 6272586620770541846548) (lf 3350935) (lf 3350935))) (node (node (lf 35736342749213) (lf 1117021359509012586) (lf 35736342749213) (lf 35736342749213)) (node (lf 5570617411) (lf 100060390408236) (lf 5570617411) (lf 5570617411)) (node (lf 1071986469458690250) (lf 909820591472197674) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 3309935) (lf 7969930271034297679894) (lf 3309935) (lf 3309935)))) (node (node (node (lf 40134925950981) (lf 85771235426332) (lf 936849888569327652) (lf 40134925950981)) (node (lf 129205167055019) (lf 128655746220096) (lf 129205167055019) (lf 129205167055019)) (node (lf 14027448519) (lf 1053962166686400564) (lf 14027448519) (lf 14027448519)) (node (lf 1007723) (lf 7305649318299359805448) (lf 1007723) (lf 1007723))) (node (node (lf 5436088337) (lf 128651921014828) (lf 127556637884486) (lf 5436088337)) (node (lf 1387172460461703204) (lf 8043600157037493141532) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14698504347) (lf 105558888218688) (lf 14698504347) (lf 14698504347)) (node (lf 3473693) (lf 7305586270103599759372) (lf 3473693) (lf 3473693))) (node (node (lf 6862900449933387776138) (lf 119852807815179) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 96111964126363120197550110) (lf 1116992771199516712) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 61029808136231) (lf 9150593986731289870426) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457353) (lf 1044926382947483668) (lf 3457353) (lf 3457353))) (node (node (lf 1008911880453079196) (lf 136349911810076) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1876101) (lf 1026926274868150316) (lf 1876101) (lf 1876101)) (node (lf 13503516619794991923246) (lf 127557308473424) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3408249) (lf 6272640667264605274138) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 77978150488493595035746308) (lf 10469212167) (lf 7453376403172240179226) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 13690830892) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1477229061658451976) (lf 1035947767908483116) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 1007715) (lf 6051198663690790535176) (lf 1007715) (lf 1007715))) (node (node (lf 1155085) (lf 1116978478823964700) (lf 855785095410728998) (lf 1155085)) (node (lf 4228259887) (lf 16643981398) (lf 4228259887) (lf 4228259887)) (node (lf 123159329751244) (lf 8265006136212335362102) (lf 123159329751244) (lf 123159329751244)) (node (lf 17248821441) (lf 7010555456314998652936) (lf 17248821441) (lf 17248821441))) (node (node (lf 5570224147) (lf 126450682724363) (lf 8781623070961850581072) (lf 5570224147)) (node (lf 105015642841255) (lf 8633995046589074866204) (lf 105015642841255) (lf 105015642841255)) (node (lf 1585320401323098144) (lf 1026932871938015304) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3260715) (lf 828753600296828940) (lf 3260715) (lf 3260715))) (node (node (lf 103914386186381) (lf 126450683002891) (lf 103914386186381) (lf 103914386186381)) (node (lf 175926223028272) (lf 1035940071326973992) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407143297191) (lf 891789699885613068) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391835) (lf 1044919786011836438) (lf 3391835) (lf 3391835)))) (node (node (node (lf 7158066364012550996100) (lf 12214919222) (lf 7674737335355692335136) (lf 7158066364012550996100)) (node (lf 30239321546787) (lf 15301640244) (lf 30239321546787) (lf 30239321546787)) (node (lf 8634058123378647646346) (lf 1026920777309929524) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 958517) (lf 6493929528659879837704) (lf 958517) (lf 958517))) (node (node (lf 385055) (lf 123154362794024) (lf 828759099868315690) (lf 385055)) (node (lf 16040452263) (lf 864776894657396764) (lf 16040452263) (lf 16040452263)) (node (lf 14564352149) (lf 1026920777310191670) (lf 14564352149) (lf 14564352149)) (node (lf 3326217) (lf 7674737322161552801800) (lf 3326217) (lf 3326217))) (node (node (lf 10537312389) (lf 1053942377691824182) (lf 10537312389) (lf 10537312389)) (node (lf 1531963) (lf 100059182366760) (lf 1531963) (lf 1531963)) (node (lf 7181459523) (lf 1117015860944044104) (lf 7181459523) (lf 7181459523)) (node (lf 3522869) (lf 7305766414088694906892) (lf 3522869) (lf 3522869))) (node (node (lf 4228112407) (lf 1035951066443415563) (lf 4228112407) (lf 4228112407)) (node (lf 106115288670369) (lf 1117021358502264872) (lf 106115288670369) (lf 106115288670369)) (node (lf 13355992209000575549514) (lf 936836691678330912) (lf 13355992209000575549514) (lf 13355992209000575549514)) (node (lf 3539301) (lf 7305703369191469744150) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1220741) (lf 14630469643) (lf 7305676355290286866468) (lf 1220741)) (node (lf 26940786663461) (lf 12482953274) (lf 26940786663461) (lf 26940786663461)) (node (lf 15906513101) (lf 981896874993221684) (lf 15906513101) (lf 15906513101)) (node (lf 206716307161204) (lf 6493974564656153624584) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1695903) (lf 9060286508) (lf 7674737344151785357360) (lf 1695903)) (node (lf 12886352016) (lf 1053928081825562652) (lf 12886352016) (lf 12886352016)) (node (lf 16711950553) (lf 8043645209526441345082) (lf 16711950553) (lf 16711950553)) (node (lf 3211543) (lf 6493920523659648335884) (lf 3211543) (lf 3211543))) (node (node (lf 50031738740763) (lf 918839882200645643) (lf 50031738740763) (lf 50031738740763)) (node (lf 846779546229620890) (lf 119852807651368) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 128108474425509) (lf 1035947767908483158) (lf 128108474425509) (lf 128108474425509)) (node (lf 3473729) (lf 6125039689778361270292) (lf 3473729) (lf 3473729))) (node (node (lf 10625756950164884652048) (lf 10469343260) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1663171) (lf 1008906378532012076) (lf 1663171) (lf 1663171)) (node (lf 1071985919098699946) (lf 127555160940592) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3441009) (lf 6125039693076896153626) (lf 3441009) (lf 3441009)))) (node (node (node (lf 79791760605864921497911300) (lf 85771235524636) (lf 7305766427282834440228) (lf 79791760605864921497911300)) (node (lf 1053944579064422538) (lf 14630469704) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1695947) (lf 1053965465221333044) (lf 1695947) (lf 1695947)) (node (lf 208915397509212) (lf 1044925282630533128) (lf 208915397509212) (lf 208915397509212))) (node (node (lf 11879456909) (lf 136348770959404) (lf 972891881070067792) (lf 11879456909)) (node (lf 1499191) (lf 7527109337371195686940) (lf 1499191) (lf 1499191)) (node (lf 6241869853) (lf 8043699256020504772672) (lf 6241869853) (lf 6241869853)) (node (lf 3244321) (lf 6125012663782550487052) (lf 3244321) (lf 3244321))) (node (node (lf 1286173) (lf 126450682888203) (lf 1286173) (lf 1286173)) (node (lf 106115691405495) (lf 1116994970222805032) (lf 106115691405495) (lf 106115691405495)) (node (lf 13208400238163494748198) (lf 8634112174264247173210) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3244363) (lf 936849887495585812) (lf 3244363) (lf 3244363))) (node (node (lf 1335331) (lf 12482723880) (lf 1335331) (lf 1335331)) (node (lf 47834058006599) (lf 119852807815212) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040943791) (lf 5682227753418909384712) (lf 16040943791) (lf 16040943791)) (node (lf 3506553) (lf 7969741122048971030554) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1335429) (lf 327687) (lf 6125057710773940551712) (lf 1335429)) (node (lf 55528357437477) (lf 15301640236) (lf 55528357437477) (lf 55528357437477)) (node (lf 99739700883462732043010058) (lf 1035951066443415596) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 811059) (lf 7010429355525432049672) (lf 811059) (lf 811059))) (node (node (lf 81000834017446539126980612) (lf 3489988619) (lf 972878685722574886) (lf 81000834017446539126980612)) (node (lf 7449468971) (lf 128657491050586) (lf 7449468971) (lf 7449468971)) (node (lf 123159329751184) (lf 981884780365283382) (lf 123159329751184) (lf 123159329751184)) (node (lf 3227907) (lf 7969786148149640167432) (lf 3227907) (lf 3227907))) (node (node (lf 14161191059) (lf 136348770959412) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 1035913683047989276) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272273) (lf 125351037157448) (lf 15101272273) (lf 15101272273)) (node (lf 3440941) (lf 7305676342096147333132) (lf 3440941) (lf 3440941))) (node (node (lf 103914386137229) (lf 1008926172627337306) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691421881) (lf 123151745466408) (lf 106115691421881) (lf 106115691421881)) (node (lf 8781695141208057757862) (lf 936830094205911060) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3539291) (lf 6493992586751244533782) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2483101701) (lf 12482723851) (lf 1044949473497317408) (lf 2483101701)) (node (lf 88858040197222780681601030) (lf 102266795671606) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535388921869) (lf 105557948629044) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121147447) (lf 7674521149379438624776) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187979) (lf 125353654517800) (lf 7969786166841337839658) (lf 1187979)) (node (lf 35737416605737) (lf 1035913683047612444) (lf 35737416605737) (lf 35737416605737)) (node (lf 48934106488855) (lf 8265123229802647207990) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260685) (lf 7969903241739952013320) (lf 3260685) (lf 3260685))) (node (node (lf 10256632915856606773254) (lf 918836583665713163) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11585104749883086422042) (lf 112155286667304) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15369789603) (lf 1117004865827684428) (lf 15369789603) (lf 15369789603)) (node (lf 3391803) (lf 1044946173620207628) (lf 3391803) (lf 3391803))) (node (node (lf 1319071) (lf 1117015860944044043) (lf 1319071) (lf 1319071)) (node (lf 7121298999747529801888) (lf 4832264236) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 131407546245323) (lf 891802894427799588) (lf 131407546245323) (lf 131407546245323)) (node (lf 3457383) (lf 936849887629803542) (lf 3457383) (lf 3457383)))) (node (node (node (lf 188423) (lf 15301927012) (lf 828759099465662500) (lf 188423)) (node (lf 1333091880732508196) (lf 126456320278586) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1695823) (lf 119852807929908) (lf 1695823) (lf 1695823)) (node (lf 136905775456441) (lf 7674566185375712411656) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1140957193) (lf 5771722763) (lf 1044949474571059248) (lf 1140957193)) (node (lf 3557187603) (lf 918820090991247388) (lf 3557187603) (lf 3557187603)) (node (lf 50033349713947) (lf 8412634134196832010298) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326231) (lf 7453151215494289850380) (lf 3326231) (lf 3326231))) (node (node (lf 85232590957989897410068490) (lf 1026926274868150283) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953559197) (lf 136347495333928) (lf 12953559197) (lf 12953559197)) (node (lf 130307766132901) (lf 1117015860944044118) (lf 130307766132901) (lf 130307766132901)) (node (lf 3457347) (lf 7674566191972782178324) (lf 3457347) (lf 3457347))) (node (node (lf 123705863954589) (lf 105563585773596) (lf 123705863954589) (lf 123705863954589)) (node (lf 14161600707) (lf 918836583665713196) (lf 14161600707) (lf 14161600707)) (node (lf 130307833233612) (lf 15570763899) (lf 130307833233612) (lf 130307833233612)) (node (lf 3359091) (lf 7453205266386399789082) (lf 3359091) (lf 3359091)))) (node (node (node (lf 79174032212100) (lf 837755301926486044) (lf 7969930278730879074340) (lf 79174032212100)) (node (lf 26941055131661) (lf 15704342600) (lf 26941055131661) (lf 26941055131661)) (node (lf 1958095) (lf 1117021358502264884) (lf 1958095) (lf 1958095)) (node (lf 17181802684) (lf 7010510420318724866056) (lf 17181802684) (lf 17181802684))) (node (node (lf 14026940553) (lf 102263909990452) (lf 130857454469230) (lf 14026940553)) (node (lf 65425170161703) (lf 8486340029205837201436) (lf 65425170161703) (lf 65425170161703)) (node (lf 12839366271999406604316) (lf 1026926274868330560) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3227941) (lf 7453178237092054122508) (lf 3227941) (lf 3227941))) (node (node (lf 18143888187405) (lf 981896874993221643) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691372703) (lf 1026926274868150312) (lf 106115691372703) (lf 106115691372703)) (node (lf 128108608643239) (lf 9150612004428334268512) (lf 128108608643239) (lf 128108608643239)) (node (lf 3440973) (lf 7674737328758622568468) (lf 3440973) (lf 3440973))) (node (node (lf 2886000675) (lf 704552) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768159698950) (lf 112155958018092) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449747505) (lf 6272523563778688778248) (lf 7449747505) (lf 7449747505)) (node (lf 3375485) (lf 7305676349792728727578) (lf 3375485) (lf 3375485)))))))
set_option maxRecDepth 524288 in
private def p35065 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe72941c0690b16101a930c3cd24c147fe8ff80bca3af0a6c8eb52818ec61dd63fe8774a4ff024c15380da886b025421a5201817a48040a04439812a10e293ec0690552036a93ac1b5011249d293dc0c724f303641684b01872a2c0293bc2fd0e1149d6089927385fa4862938c645228949be01d809ea4d7118402e83cd24d549b602e926b881a0ff2934c52b093d1b3e36780bca4cf1fac34f526580ba0502931c0c301aa0b42930c5b508491b1636280bca4bf47641205259a4b202f23f0c8030fc2188a92ec0550271496e02e8259007e01ca395c6b10e55481e8ea8078a3cb039c12d82950e13017490387a30e1208fc008800723c9481e02e86b50dba481a8ffd1ff04854966365874b8f9a1d2a92bc0d505a947b600b80bd23da1a7238cc7a30e31495608c9250829b019c0a6525381b2127a928c0670392052a927c067023206ec0a5476b8e9e1daa926c3a505a91a8e35180bca497081c11346c78d8e02f2924d21b03a947d610291f4a48f017406f809b00ea491635886bc84cf0ce4133524389e6129427151d180d247428f3c0d523cd49060458266a47f046c0d4523d857e0e7239fc8030e7d48ee3e68716a4731e2c3a786c2a46f1c643d186c0a46b03dc166523385520b52918c7f10ea948be154824ca45b195c915c6770fde200c400470f8e6a1f6c387522980ce04640a651d185524742250c4a10a2d1e5e4018796a3130b1c1cb47f18fe61fc2366c6cd01791cf631b82dd05e11c46388918905951aae1cb86ab0e79489e0f383c4a44b0b74177522388e6036a90bc63705ba485a389c0bd23da1c4a910c7fb0e21487e0258080a43b07fc2b782448e0b1fac382521b8dee1ac63f586b0a41f018412d920ea433017c05e92010289485e177917506794856406873ca42718dc17791c30cad48460249164a41f00f403946bb8ffa1aea8a2c6230cee45143ef5209811601840ff920904d21c0c906c7fd0e2547fe8ff8704a417079c1e451fb80c24822380c1ad02f602f404e86a38d8a1fec35c46a18ed602f435186ce8d371c04384869b0d421ab43b491fa8d931b2405e51fba3f601da3b2c7eb0ec948260ff8240a40f01cc002813ea40b012c03f472981360b2c35d87fd0e51480e04a846d01b547f68fe80bc8db31fac36c52018db247fe3f586c8a3fb1b2c8bf813e8e5b1a8439651fb80120ff236ac7fb0da947e602f803f01ce47de03991d5817a475435651f5856a01a4185824ca3e71f3437351e1a3c21c028f8c1b3027d47be3fd87008dc71ff437147618ff61d828f6c7fd0d8d47ae37981d6a3d302f48ea86f282e702440b951e781860b3236dc6db0f9a1c1a8f2c13f00e6478e36a91e18ff61ab28efc7fd0da108c60498230a2df02548b751dd8d421c223e1c8030f85476e07b82d0a3b31c2405e86a10d9908c61588276845308a400f8230a3af07fc11f4727859602f439391d58ff61b128e9c069056a4746102824ca39f01a415a8205049d1f6630186a78d4e1f628e6c06b07aa10128e5c021006a089a03ec04d00f91ffe3ff8676a39303f416851c79432133c50a4175812205d239dc4d10916466a354c6a90e7545d68ba873ca38b083c1088630a3470d7c8d151afa35e1cf28e1c7ef0e63200c39846a58fe21a943aa8396a38319041fc84c4a37b12ac25e45198cee14648de8800a37f192c34a832b0cd91d468b980368d571aac3a84739901a1ce28dec8030f4945d6406872e8fc70bc4399c67722ea1cca3cac7e30c451bae3ca880d0dd546ee323868aa373049c31851b782060f228dac055045546ce3ce87ad0e8946c64068794a35f20343f651ad83ce14b23c6c80d0f1946ae1a9835505d209d28d4c7f30e65469e01880330a95469610a82b304e9468e0f180a3034946861588272a33f0abc13a519d89ae1a4c334519b8caa466628a84a18fe21fcc3d34497892e031c25051978d1a19aa8cac20704e5464e1be835280f7019407e807a81030194040515787ba455a8c8c09508ea0f7421c518f823204e28c6c139006208b28c5c6930b6146263fd8726a30f030c8c2c0c70a15460e0e4850aa303102c75d440180d610028bfc7cd0db5100e201917d8afa161c318517b819a034c01b51798c6a154c8bbc6770f6645d63f98804a2e708241058630a2e301ac23a8400a2df11dc21c516d80d619a43248408a2d711fc06d516988e2459e0df850aa2cb03ec03f41f58182033c0f841ef83ea030c0f751638c8e19b28b0c52722bf11c424f407f80ca01fa169c10105a54576080915b876e0b528acc6470c9a16a28abc09508ea10c28aac5250cfd454e34b867ea2a302541eb915080fb019407f807ca2a311342368430a29f19dc1cb880110061d4a8a6c35f0cfd452e27a86710836452627091478cee1e548a2c80d0ffd450e2e09141856609da89fc20d04e544f6338841b0b7544ee31986570aa244e63f787b190061ec289bc287226b19dc39087db100d44ce33884f50836139a898c12902e11966319863f0cb144be25684af006d44b61618608a25719cc1708365067544a610682af04a9449e2798671094a1382892c4cb090a104a891c4f90889448689084cd099e33c2890ccef09a233f2687cd0f193a134465a4d0f899a133c6504d019a02343c2658cf4a23f0b0c14346558c66195288ec4870916353a209c3f90825) (ReplayFast.packedGroup 6 0xb4298ac33906e14a660339298a62710ec04e5311820a126a987c3ab05560b4a986c4db02bd4c2e29381f0a6130eac16a530783960e42982c339036a0562981c3a526030aac16a437b86f6036a97fc2ab03964a4a97cc1cb25f11bfe0fd82690dfe089297ec51309214bee0eb809d0ebf1aec37a43d387a61d7a97cc2b922d54bde29d85d4a5eb486c0eb52f387aa4bc623d8400a46f0a0491b52ef807601ca976c2dd06754bae912917506754ba60be8130a5cf11bc20052e585de4b8e3988753072d4b8628981d6a5bf160c20452dd82821b6c12252dba42a1ffa1d4c3a90cfd4b661ea8400a5af08bc96ac03507e14b4e36286cf0d5a1dac03b800907f5082e2ed820aa3d71b148f552d18a3e127a967c6830cfd1e863d081d6a59b07fc8f79221047e09ac17b833707214b2e8b9822ea59305dc09852c7807a1b42962c69f0e5d0b1616287da8417089c10585d4a4bf176c33f47a1a4be1bda3c7c78f0f414b0e186929f838e053a94ac113035a1af435c86bf0db21b8437c813f02b2075417b833707260e4293ac09b2413482435e526f8ac208a2936c0f908b202a291bc04303f6026c91b8268a4cb022c13e81fb0e21498635e925f8da604c21ecc3db07b218c2923c05108b602a290ec07323c647c290bc68d22c51c560748293007e09f40fd82690e2a482635880728dff1bfc38a51ff809201fa8fcc7e90f561452394c29504ae038c02182830e5147960818498a31b1e0c3f451818232052a193c6670b5d0c7e18f8629064d1c4614987108e53021c39446a3810e1a8a891c06124bd448603091fe8e030384380440380d6100a350c4670d411a6e031869a9a0306bc8fc42678116099a406c08d24c1202e15092749013018c90e4807810e491a402c0552319200e8908d00900306bc94f47fd80d64a523fdc1af24c91fce0d791e48fd7118c93647e7810e49ba3edc29b24111f4633992168f9f015411347c78822460203bc05d00ed01ce02e807280eb017403a407980ba01e22ddc66f0b7516f633785bc8b7319bc2dc45b78cde16da274c67109d1139633884e489c319c427041598112056211fc061047d027e043809e8143021c0504269811609a20adc08902b5057e044815e87fb018c1fe409b810e026a210c08d08410fee03183fa87ff018c1ff415d81120572122c06104890906030824084870184121414580be05120a0c05f0281050e02f8142827f017c09f441f811a107a211c08d08450276043809c8f7b122489142f38c6e0bca178c63705e10bd631b82f485df18dc177426b811609aa212c08d0849195e3198656867719cc19d44e78ce2139a271c67109c50d063398340867f19cc19f433d8ce60cf232dc6330cb5154e31a85528a9f18d42a745518c6a15423cac7f30f291ece3f987bc8edb1fcc3b6470d8fe61c323d6c7f30f651df640187e68ee7200c3be471d90061c7200bc7eb002d1bfe3f586fe8da71fac36946c58ff61b1234cc7fb0d311d763fd87728eb71d743ad47478eba1d1a39bc75d0e6d1c963ae87248de31d7437847ab8f5a1eaa3cec7ad0f391e3e3d6878e8f071eb43c147718f5a1dc21e9c7db07a51f063ed87c68f7f1f6c3df47818fb61e023b7c7db0edd1ed63ed87b48d3f203434f47b9901a1f023a7c80d0f7113fe3a784fe8f9b1d3c3e847938e9e1e4a3c5c74f0f151e8e3d187ce8f231f343c846f98f9a1be234ec7fd0d391bf63fe86fc8cef202c33b47e9901219da3f3c8010ced1f9640386768fbf201433b46238fd2188a3d0c7e70c451d7e3f286228d3f1f7c31144ff8f4213fa1e9c75f07a5005e34f80168d3b1a7400b46998d32005a924c0e700ba4922960c339036a0a741b751d780c2475a8f8c11300be47c295ac1ad25694afe2379282a45f01a491752258c6e4892921c6712485469604991a4a33f024c8cf51a1812646828cac0932329458608191608863025421840ad811e02b2054c08f01510936034824c886702542194437812a10da12ac06904a909460348250849f01a4127425380d2094a13dc09304f509ce049827284eb024c13a4277812609da89fc093227d09e60498278a287024c8a1415180ce0542041c0650105029e04780a68157023c055414b80ce052a898c091226105c6048817082df02440b7440580d61012203c06b080d45c61ee9170a57b03fc90252bb809a4592894c06922514ae6347867e8e231c4413446d18d5e1ff43688130a56f177433f5249a49201ca95ac089021a05e40ac52b38a8e00da958c45909354abe39a87218fb61c82907c0e9241d4ab61dd867f2557177411552a98376053e033814ea54f03d4052c08f0149052603381bb02914a9614b80ed072a0b2a8b4c52722d1011e02380f300fd1b9e04486e6a4b349641ba52a3837e148c0f6523b8a4607ba204c06b08111b9e0af86e704d51d3633384d88dcf48ec37343c78f461d321dfc3c70cf60efa3bcc74f0ef14a86025807a8dc31fec370529f821604fa94ec091038a4a4a94dc22122754a660dd80da8e271c4c13551418126450226fc4df09ba4512365c47b0b4902f636580bca52f012c8b25267802e499c04d5295820a11bc06d5293820a4a4623880daa51f005c933d2670d791a8e351809ea51b0ab416a528b872a0752944c08b24314a1e3b086ac8d43017404686a124d54a163ee875d0eb6)) (q (ReplayFast.packedGroup 6 0x1a54066802f012239343e88ff7281612fc1d38ff3081245b42c191ba8fa30bf412c87d09c9b023c0488e471bee0bf40bf8e4d074e39127a2c81d282600ac00d8139019600b4126940d1076210417080911066216417881550e5e3d147a6921505fa0cf2a0ac9af282702540489256a82313cc33b4fe5811e02440d24fe3811e024c0488ef51fc609fc7f2540f894a44caa06c0c9005605422bdc57b0c61502e04780911fae3d340bf8ef6a8131f9496dc6a70c0136a6339809301220cfc6d492da8fb31f643f254078fca1ed42a74f4f811e024c0488ef91fb205fc7a75405912616e2302c7e50d4e18129fcc6730ef94fb633993ec860b18fc18246a98e6e4fe2182c3050caa1aa43fc4fe19fc205fc780540385ba1f8aa00c03b00ea49143f353ff819602fc16853fd8d4e1f929fdc7b10efa185c2a853f98ff2195a9fbc2af041a093a9fad1e3027d4fce15493e4a7e3014c05453ef8c22187426253ed84ca1ffc90a833aa7d7084c10a8630a7d318c410a8356a7cf022c14986cca7cb081412753e381861272940c467079a0ffc9408424a7c3041424e53df80c207e434c53dd88d20f342b783fea7b7038c0768df8a7b3070c1a6816ea7af04040de80daa7ab114433f53d382024f460df80daa79f11f420353cd854e0b429e5c46f09354f261539194a78f0edc1d390d4a78b154c9e1d1390cad4f062998550a77f48ac32c53bd8586453a9a2c60324cf1a9c3fa4e89a68a0fea707c05f011a16d47078ebd1d1238ac071804104fe0f340ff810b24cd4eee2eb85db08614ee6196866ca76f040c07a8ee0a76b00ec21f809c9e2b0a4c14a8f14a46f0a6c2da9236a76706cc0898158a7631eac3f4531381be00ec9858527093205dc98953af81260ac406d53ad8bb617429d5c10b02263b329d4c12702e94e9e34e86aea403017c90053a580b24e8e2b0822ca743016401b539f83f60a04920539d8a864e6e3288630a7330a4c0fd827d04d14e5e0e0812102a14e560e1834d05620e429c9c34d23414e461b1826306a10b5e07b80a8859f0b5c06282cea71f46a43aa538d86ee0b8c1a8538b87f244329c4c5310aa14e1e3a787aea70b1ec42a853838d2a19fa9c0c11b02dd4dfe1599194a6fb135c8de41898de206229bdc7ad0f894de63f286a70c11273607c80a893970b6c39b82ee9383021c0459372936f05ac0d349a78ffe1ee42dd498b8f721c6a4bbc74123521cf2476c53b0b9d23060f383c28d031e9428a460b8c1625dc4e0460b8c1623b43f787c30f621fc434689cd1182269c340863326ce272c4c589978fbe185c2a7498b8c161a3c4db867909f2262c21685cf0a5e153a4bbc60b0d1e26dc4bb84f907d6262a29ec53f0a7a00da4bbc60b0d1e26dc34689cd132e18f439d8976a6bf13ec9af48ed8c161a344e689970c7a1a3c4db84cd0ca92306305868d139a18cc34789b70112023433884f3228e1392305c8ed0c161e6c390808701160a2c16088c0a6ef023404585baa6eb48c41cc496183ca077c06d460b8c1625844db537385860a2a9b7c7210e852586044808d0a02269c4cb84e9894a13a24a4c1cd030d245e3c287250519224e3e087e48ddf1d143ce84e48c17182c044808701161bbc27d88930cfe0d7448b88ed12920b7419f93750e851bbe305937312c24dbc4a486ef0cfd4d8633b860f0ca91bbe043808b26c21bbc476891726eb1c84146821d11814dbe9b786730112022c9bb53738112022c9b989490ce6245c31b9374a6ef245c9bac7ff05ba485419f53738c164dc61ad867ea6df18dc48b536d8f021e6a9b5c2dd067d1f2610382748c174db43e4860b26ca262c2ed85dd13964d9c4e05365811a021c9b2460b811a022c3c0936b138217644e5866f0b7a182c3f2536b8f0a1c94043808b26d623b29b3c08d01164d6a3e4d36d011a021c3e487c10f064d9c2ed85dd1396270433786350fc94db60468087011613e44c585db0bba23b44e589c10a6616f43e5872526d70a3410f88c0a6d348ac32a536793164d962448446a6c71a1c1a9535f8112021c9af536186ba4d8427d8892a6c30224043835d11264d7e0e98186a6bb490c3cc87f10ca94d6e29985bca6b301843b4876523ba1b240068240a6af023423486c4a6ab023c07a80daa6a700741135351a3460d7c06d808f03494d3e19c8374a617040c9854f2b81d6037c0748f2aa69b0ff49438076a52306fc0819290a69705fc04d53498a82173a9a3c297072a1b341e3836ea68b4a1c03a53438122140c28080db004a05c29a0c1c1024205ba99fc4ed22611d7e04d875f03ad4cf607e80828e2b06dc17e813e8267096c38a829b03fe00f4907810b0d5a1abc8f7922123be475c13582fd0fa204ca99dc11b037206340b752f78bb24bda99cc2d101b2126a99bc1c702954cd608282d0a5671524959459389b6142a2c6c58d0b2618c292bc4ab09e1152e080925687c3152c31843df87c20f7c318471381160a7419c8712a66714ac24b43bd85560e9499643b5877a0ed433f43ad88de10221d0c3a1075a19fa998c17701494cbe286849ea3c307e492d91e1047d4cb608282d4a6130404984532b874a0aac16753298ac216c2993c055264b1f3c991c03102714c861db810105ad4c7e1d8867ea63b0bdc0a7531b8bb617528ffc0fd23fd4c660e382ab074a0c341c85317855a) (q (ReplayFast.packedGroup 6 0x511643194438916216a972c2db25c95106163839c9f3712fc7cd543f80d601a40328e81287b412c12e908aa87701ac034806508161044740508f80d20194741904d04ba423aa1cc221282d50d612b82591d3d505e9c491179c9a0bba882c06b00ce3f3c88582fd0ade4414344911690c7218ca0b943300ca50d4a058ec2a86b208406880c1286a096ca05943785aa4372a1ac0692869218ea0b806910c650cca1ad40b2161218e431943390b62114265884c90c7505c06980c100ca218c24f8ec290c750cca0b940b06561a5400c80271042191c12c866920fe08b42d3882110c620daa19d417242d50c62ec8432a85f033c060942d83e60d7c0f6542584ae3a82955c019004e4aaaa0fc73105e1505e410941f0cce50b4195864700d2006401388372816509411694172166218e11d8862a85b034c0608821093e03440608069285a42cc12d82cd21bd50b60328ec4a857034406082d4a8530df41ad83c4a84f01a4033838705c60ca2a12c06900ca3b1485982592101508e17e8836a843218c42283f91099507e06980d1018201a4032849f213a3a9c410825b05a2433aa0ec06900ca39f4844825d208d506e12d825920bd506612d8820a82f01ac03494158a721682a08c019004e08b2a06c6410f1e4702a05c0d30182127a9c6c0d101820b429bfd1bb0c8e0e948cb52278d661d9c20683fb001201d28b6c29522451a6e34d8240a19707040a550bd8546090284ac04d010142368bd8408a10b11f420450618a82175a82cc0d7018e07ca82ac45320930f5c21850458c9e1a2a821c4ed02e93fb68e2824c9d2309fc13a8e909fcf02947dac35d0cfd3e460d9811302893e3e1f286308593030405f83d700ae00da162c29b048909a6031856f011a16d40ff8269058a448a134c2c104d2483416486c69eb706549c04dcd834a06a408d81749b5b11e42e383e508651e6e3e0879a9b4b0d6c9c649af80d2093c01680da8dd71fbc3d8854e830f138c3758186809301240404991897a12b41f849538c9616b4334494b8a66153a4a3c6150cad250e33e8679244d25060de93ae926f19f40d281a3009e02a2496d37f0b9d24a604c89238fca1e0422548e989f246343de48d38bc614d42db48bb80a602b244bc63711d12236843909b0b6a428a43fc7ad0fad20ee32486e78d2a19aa105c20b1076254c26e89230c7e503444683630cae21fc31f8633012602443f787ed0e721df4338861b0cde37346d28dad06060a6c0ff81b302261b9a446c20b09ba248c469940d019602fc01688bb114d21fe44b89430fa221fc27b888c91770b0412682d11f6a422417e90ca912f13cc446d413128120ee105892309ba1a5444688970c8e19ac41d894b11a6033406580bf012a024c45382d111760b0411d908d25ee42144a785fd0b6a425245dc94711a6032c05f801b005a229c168822b0582087c11d90449077250c46980cd019602fc00d802d0b4e229c49e82d1093e251c11582c1043e122c833420b89ba3d6c34b883b0415225e26e86971077191c26b866c84173d6c3e8883b0416137447b88971252505447b87d1112e0b840aa84f7125a22ec4e9492d91ee025400d8093005a024497b85db139217542a085a9123e08bc1118fec9253023c04889910132504c4d781551df524561b1868a921f087c2a94891890e1802446c0cb10f700b41264877a762145a105c4dd10563e3c487887710f6504c4968155012a023c00d809301223fec77d826501320a0449b892904163f9a43bd40d09ba20ac7c7890f10ee245431980cb005a024427b815505c219cc7c886770e8e0cf417e824d1fe121dea09888d0c7e21dc7f184f5110e0fac448822327893f8e31f89338c6619cc916490f8fa224cc31f87d106be023c04881a7025a243c354873c9f2f1a4495b4f8f8a1a3d6ea0980cd0192142a7a8cf5b1ea205ec76c4f8d8fde1cc439e4f5985e23d3e39b87f90ca93d162f0868a9e0f13f427b89809cdb1544726c7b50e6936a616d82f09377023c04881a68fa30d7c04780910fa126ae10e891b85b6484a48ad41310b1241e8d4922491ff3d540bd8ed08313062433b48e98e664892471c7ef0e62489245dc2651b5122d631f88a18c6648b2432c26510c9137626e833090cb024c7a7886502f605f47ac48659e9e023c0498ed502f23c1a3e8c1e703491376a0680cb017e025400d8093005a1a5403f824d0fa20d7c7f283b7074e079c43284dd11fe228411388cd116a087c48a92f71236099433f890f019a02fc04985dd120e127424482c1217922d604988ba89bb0d7c7f281e7076e1a5404780910c6e504c33f81a7025a137446988e311d219cc39e84f30e65137616d8637003600b411382f10e6a1cdc8d487b5116a19c426e867691773f8c45d8339209239b412d9060917741547ce82fd2085137604a809309ea13cc4a188bb130e08742ed8fe3137613741329058916b18dc4a088b5133e19cc10e87df09f226042ee85db134a4f044d548fb88361382432c92311f624cc31b82dd10ca0bc439b8673282650444964865811e024440ec12d034d1f46065802d049a50347a2881d1076504c015801b027202fc03f80c910662104412885902aa21444328e4d22da1f4426b81ed2815219641280bf003601fc01680911f1e38b411d825910ca3e347cb85a7045945b605f801b00fe) (ReplayFast.packedGroup 6 0x64885806b00d250ac845902d1e52418c073803b24b61abc35d87e7013a0a040bb817b21720d841a3900691bb06dc93b46bf9b3e0f3c08a806b00ca1afc70c88dd1d761a3c032806b004e51cc73780d100520064296819b0cfe15748ae83f11d32116c4138e0491bb386403280d10052006401388dd1d8e51cc73a868f0a5a066c33f855d22ba0fc474f845b1c16209e141882691bb38640328067081638fc76284bf0d1e019406880290032009c296819b0cfe15748ae83f11d3a116c2ed88dd1d2238220cdc0250032066c09c4e1980d601947528ea908163a9a35fcd9f00d6019c03286bf1d4a38e4a3b8ea88d7f034c06086bf0935385606080192821204e45482c311311c9e012801922151b0612b916c8d7f116408a8457079e367c360851b0876113435f852528960cd235fc5270a4a4dc439386bf004e1f3a393c06522aa0ec475046c188ae1164226843b079e04546cf85270a4a146c067806b00d2019c032802728e638549b886bf22aa0e7c1d88f5b1d2e3a6473d8e9f1cae38dc74d8e011c9212fc23380e110151afe1c98e1900ca4f6c068806b00ce016c013827310261c9c70d86bf1cde38c47298e71035e387423391e88d7f01a403380650086027c35f86c10df21cb416582571caa38cc70ec1af03b5386e0348065052a0a4c73c472780ca4f6c035806900ce016c7028df91bf6381c6fe8df51e2a06bc12b84670e4d38660688065004e09cc70c8dfb04fa37fa70ac11508ae0f3c012801922aa38541ae81388d531aa46d44e1588b204546cf80d1265a009ca3980651c2a09cc4138e1900d6019c0328e0b1c0a51dc6fa4e1984fe0a0c7334e178be21a2a70ac06b00ce019474c8e9f28ee38da709c45709351a8e13f86a29c2305ac17183529b43193ca134d9f897604526c4cf4f0e79361e30a82f0902b1fbc3988da88ae301ac03490ad287642aa2b5d07b082241e2262d10d0822443a1e7c51b10b5045608a806b00ca38841e78f7f082203ac2b5806500d638847c08f831eea199c0348f6910d2203c02d83eb109a217c31e86550fde1fb43d8878d27de13142a884a7095200fc0fc93a724b515ae03580651c423e0c0348f69005200641f8856128d63d821e7c06b022a034c060940b0a3e149c7c0884d099e21a49be856b256201ac7a98f5d03420f3c76e411581a6030408a840d081e15c47c592d11f0d15c608a851b0ae2502c40a499984b622da40ac40d102a3f747b1481580d23dac12c88b68ae30454207840d0a3615c47bb8f850cce148c7af80e71b3e36840348f6b1eee019c7a3805b109a203c43483f90982130c1fb86550fda045c10082a305423e243448f7a8ae301ac03480670a3e3db47a49421097a189c315862f0b4a1a247be8329284515ae06980cf018200940ba817106ba4ac40d443d181a6030424d43cf82f6206208ac0650a360454a22943309b2389a08ac06500d238640338e111c3a034c02d94711c2a06bca3b8e270a3e3894a28846301de199c08a83f90982130c1e783d10402021c04680891be6388c70984ef20a90f4603280691c32034406082a1052a387c9268e1a840306bc05e86cd0df2477410043cf80ca389c70e86671b1201a470c8d8703f2080c08b8e170f5e1fb42b085510caa2712100c1af048a0bdc199839303b5045e10182010d3d04560328d8900d238640338e111b0e016c40a8999079e0f4415082fd0d9248643b28013022a045c1ff85710ad651e21e8c06528ce38aa1e7c56f05461b243b283ff00260f441e7921906020beca3cc6550d3e1fb2a3bc4bf109951c629185271c4e102c71254678d12387a4d8c52f0aaa153c4d854258ece1d948bf86c90016050228dc50d0a35442e1af81388a375114a3394450916146c06980c100ca127c26c8ec2a20b14e42b248c7a84a3a1a458c65b082e1dc63b887f68a37146ca2284d88a3751c4458848b004e442c20788c70cb61fdc3d5851b0a2a13eca399104a8eb1dd438154378a62153a924c2a124ed441607380d301a203040348067093e3f3c858907f035e00fc12c81f900e64924356839323de50dc03490b100ce3f3c14a87f3220a0902463d10b081e51c4458848b288a034c0608069004e127c858947320fe096446354738ac246d2885d44528ce122c06980c100d6442aa38d47128e5442e24f910aa8e75114a33806b288a13648875471881e22c424580d3018212ec24f91149163122c06980c11162127c7c345a38e620bd22cfc5a30c4a167a458c48b01a6030403588b1093e3dfa458c48b081e502c45894450b61466606780c103e522c60348f6b288a0fac2b08f6304b2231c458865b09f24662a2ad0fb081e43baa0ed41b283950460cf80a49fbb1584a084f0b82fe515277ecefd1fba05f47854efd82fe05e477e546f8daa04faa36c55d0cfd51ae12c8820a8d310b42e7546789a2132c4cc546580d201ac0328e8105460a8475e86891d5d518e1f585b0a8c30f3420f545f819e00940b88fb502e951763f7945b8e620bbaa2cc22124493e367c6865a9c8b37dc70a8df302f6384a6fbcdf71bf205f47224df782fe05e46fb54578446154aa2ad2610139514e0328eaaa8a30194714534d802a001c9a6544f80ce0194721544d80ca398a8cbc647232d1b9e325832b0dcd512e3238668a8930cb490b5445a88a2112a23c2571041)))) (q (q (ReplayFast.packedGroup 6 0x3f2a20ec2c307390f4e22c84c4860b067433f413380d604cc182938d20590c160c8813300d601a4a0c9026826704540c8803d00d601a403388ef02664e341e980b7035e06c47de8fab1f8e3edc208920f04b63f247e586ad0d5e199c8f791df02620044087823f060a21a21e9c191022a01ac0348067083a42ac7e390d707a6483a20ec191022a039c01e806b00d2019c24581d70dee1ac436984a7241e10747d544a780d6019c7db841d821604c21e9c10b258d04ce4778115018201ac00c817702fe04cc0528f38826704540bf817700d60304033801902660294777413382ee04540bf806b018201a400c8133014a3c62099c1af022a042c0bb802503223abc0bc817f01ce00f4035805b0d4636646cb938d1e523ad4907825b0fe649dc35686af06020bec79b86d527b21fec78f808b0266198c36284a7083a14dc1e94eb580d6009414a82a1053643549ec90b89d5f05e40bb80e700d60304034806700b6006477e8ff3201a3e4c05381af08a6116c80b8e2b011a1184803920f052a4752752c0d1019e0d141c84e0f818200640cb80a491df034c060806b00ce383c0d781ad1f2623bc7118501093d23be477940a9c1f034c0608e0f093d3a3e36c810b100208dc00b4e5ba48a483a70ece1d00d650fc727c25920c5383e0c8811501ce00f470786f70d6201cc06880c100d6006401382d1044e3874a1f925b20c5383e2868191022a039c06880cf018201ac01281d703b605dc0bf83931e923bf40b788ef068a3cdc1ca82cd1e5123be709915483230644426441582fe1052351c0c100320292331c08b03fe1a7220ac0e10139064608a806500d63a940968f411cb63adc20a8eb90f8e133c331852d0d46064475788ef1c9e38168de8e2291df019403580671c76042c0348e810e2a1b5c8ef88ef018200644c880a51c09264602092e891df019403580671c76042c0bb819d02620104702419191de0ecc032806b00ce38ec08580d1019e016c0c88e4f011226441c882f728ca1a2475e8e0f08ca06748fe80e51c09383e06780c103d5264633e806500d6019c71d810b0182006419b8fe71c0a01040be93b302621b4c3724191819e00940c848ef80ca01ac0338e3b019e00940db81b31d5e393c0c8c191068a05ba351c52d00d201ac0328e8100ce38ec09680d1019e030400c80270cfe45742ae8e9913220a542ed93d508b61a8c13a8eb51c0a06dc0d98e8f1d5e393c13f8689268623bc0bb8e0e8cc7198c43446a380ca01ac75b812d01a2016c00c80270a5a19fc8ae855d1d322644078843b0bb64f5422d82751d6a3814747846100821a8a20ac4c91e82135c20a4f4f890e212220ac8690c7a10527a4c0c100324cc27a3c17f25f53c2e31384bc9cb70454032806b00ce38ec7a085271cb6042c06980c1093610ec22c8e050ee301040708f0a882b19543b884149e830194035940b28863ada78ad3d91c953a6e17e87f29d2f4bd40394e918506027a73cc52b281539c63fa865a9c931d6c1cb4e2ba8560ee61dc931e9c4f0e94a154e23819e00940ba8e1f86ba05c270cc73705e9385631e86549b3f195c8e182f0913303a412d82950d8a4804356800500e520de1d8942a8f9f01ac70c83cf879e103c35fc40d21ed0f3e876841121d509a6207840d2229066e06880c122b504569c686bf0f9e04541e78d9f0d1e20dc134819b0a59146e0ff912284d304541e78d9f0d7e1f3c207883703360344067806b00d2019c28d9455208242d47e990e101ce06bc3f9825b052a49dc17b9107073e0e4428086890686454488d90c9222611ac134451b822a0f3c6cf86bf0f9e103c41b806900ce009c28d8fbb1f5e51cc12d8fa51c2a3bcc393c2831131146e08a8d9f0d7e1f3c207819b0a3601a40138727212240bca3980e7035e41a492d86ad0d66488437c81d703b60e4c0bb8069212238541b08f2d066e05ec8058347217e0a6c9cf4727822a367c35f87cf081e066c28d8069004e03a4393902928e606bc827803f04ba01cc35986f903ae076c1c98395214e387c1a28e151fee05ec78d4e1f81a2033c0348f5b07223fdc17b921c8e4f1afc12d81150e4e387a710c22305ea22a672685528e4f1c9c4544e1f84b6226241bc68f106e384c33f4837881e10340148019004e445486e867f28e6157483f83f108b6209c7a047cf822a0f3c6cf86bf0d1e01ac01387cf098a15c441b841128e651ac83c483780d6131406880290032009c87694730a5a41ec0cd867f0aba45741f890d908b6209c79d4813853647ea3e7c6bf1b3e01ac40983cf022a149c81c80e700d242b428d8027106e496c3e7907a906f019c0358fc90a4e40e40d780e700d242b406980d1019e030402d80290d5a1acc37c81d703b605dc1c9932d21b20a541ca91010d1214049a1911120324d5c0bd91091e76113c2184813879e367c3478813109a133c8b1886890271afc1e78d9f0a4e1a3c03588132076387c709867f00ce01ac7e58069215e20dc71082fd2205384e06980c11c2538861cf944b065d387e033806b1f9601a485780d301a2030417b87f321b6126c22b867f07620b32704c25923c1204e06080d3093610ec1e781150d7e149c347802728e6115c22c867f1c121c9c70e881291530b0c45447e79c3a03a4035806920963c6401f828324121f9a70ec2bb04b650fa704c67f004a) (ReplayFast.packedGroup 6 0x260a1fbc4ef02e10f4e1a19194879f19ec33e80c100323f9a1dec1af01da48021cdc34704e5066e36b819b0d8d0c06920871927cd0b3617b939484731bdc37986d90d8a066e1fb8140827b0b340998239081a103c09e81310d1e14b4180819b21b90c060349419216104f6426813307ee0fe4166811504720c04292880f081e0344034805b0da6384c8aa839b077a3c3481480df265a40bc907825b052a1ab48f786c5027a090a1dec12d1c0a04b40d0881902fe05e4780439b825a033c012937106be05bc41e8819237a21540aa8fe08603149c166c115025a034c06791bd0a1508e611c9477026508f609680651bee068440c4239826608e41fb884c8473019408a8239101e39840348e85026208f417e8eb1059a0194761848b10b61a3c29642cd835e01a40328e8501a6030402d83bd1d3e0a5407680bd0df2127c06880cf0182019428681d702ee05e49a18e50847b203c0d7806502160344060805b047a47f407682d11d3d08f603480651d0a0a541508e9f1c4e3ac211cc1310266045403283d31d86118c11e830104720e6c0db82cd1d610e6e085806500b604fc8fe86d7010e023400191df1c163afc22987f28473019406880f104710b3603283d3059a3b0a180c06507a63b0c0348e8505fa3ac4166c68906020b3474f4301833604c2166c0650bfe3b2211ec06900ca3a1406882950473457474f4237873a14743d58758846b189c317832883230f349474131846a04c4032813303223a9ca2987cf099201a473e806b00ce148c2458237125e0c7c34486871d5a0c942b7862d0b4a26d211bd445137a01940338e3900d239f403582fd06023a8c32a87ef0d121a1c3d88ead0ade26d44d885a4846b04c403281911d4e04cc231811500ce38e406880cf0182016c72c880f035e03bc245885b046a1b644008237017a1be40eb817702f24d0c725423780ca01a473e8239104108d603280671c7206bc0348e7d00b6009437b86c903ae0a8414d817702f23a8c78a8e8c8323034c0608191093d08960208087021606bc20a80e10d7a1ae436c80170d8a08f409f419180ca019c0988e39026651dc28f8ea8826304c407480df026610349c690cf0da63c9a098c133081a01a40988191213a43e492d8fdd20dd064608a803d026201cc0c8938d1fba50720c8c0d30182064487a81f5889a126a0c8c1330262045403490a1241e434c0338fc3021601aca2a803d00e6016c0468467079a064436b8e79206a20040d78e8f04721b220c8c0671f8601a485080d10182016c34e8237046a47f40d781b7059a40d41d590e8826304cc2068115007a034c06880c100d601a4033805b004e1ab4357875d026251548508fc321f20894295810b093210ec22690f508ce0f3421086630b6609d486241318d5a1b543578133081a04540348067044a0e6c3e78fbf213a042c38a90e5079e148c08a8133081a019c7df810b23be1aec01e80cf0052009400c81f507e21fcc2ae8f31026226440bb819083eb033c012843b08a2114c798809d02ee05f40c8c1f5201e0ebc0c843cf822a04cc20680671f7e042c034909d0d5e477c356803d00520064878808d079a4f7c837856107e204c40bb86a3255611721cdc3d3044b1ab436a86af022a00f4099840f025a01a4033805b101e0f3c1cd90331f82427c37e8801035e042c8798467079a08921e7c11500ce203c35686d50d5e04cc206803d00d2016c8188fbf213a20040d7810b02820fcc1fb8225844a1a721cdc133081a147c43184d8844b08f43624191a6e205ba099c133079e148c112806b0266019c7de83cf1cf243ac26480692132511424589bd03220e6c1b182fd063e24ba1cdc06b219a073487183ab12ba0e6c918865a83230644035822502660f3c73c90eb091601a44cc9098879f0644035822502660f3c1e9c527281508960998191022a034c060806b0336120c11290d90822435c86d83d30a4e12621e9c06b0da63ca406f8069211610ec1e986af24b63f7483143d381be01ac0338fb700d2422c01e80250d76027404f8fdd02ee05f470e9063200e0a0475a90b923c24f6417e90d4844b120c0998115032200f403587e7021608941e986d30ae2096c14a920f0d5a1abc8f791df1fba15ac0fc82410ace1fcc46ec3eb0b591fce06080192592029a1e9c06b00320f4c4e684c4844b1f9c08580d3019e03040358069044a131479e90af241e1ab435786d50d761c5488183a726251bf68de9150844b03a401e806b22c215c412d920f0d5a1abc36a86bb0dfa3f742b582251e72104479d422583f200a400c87f3050610ec112854d07e11fce0358027013a027c0be8e9104fe23747f4939320ad1f9e074803d00d601a40338019004e3eac7e4825b08223f1c0398fcb0d5e1aec3698eef07a210ec04f828327463e82369c01924d914de22d83f0894f0a0c04d448383220454099819b00d639e42538fdd1c3a00f403387f301d601cc35686d5090650647db810b0e2a4f1c29b448380d639e42538fdd033600f4034908b00ce01ac0348fab01d6203c02d8e1d00e61ab436990a5052e06dc362848308c221243f384532151237603580671f4241dc08587148fe70644099806b1cf2066c03490ab2832435a253c19b094e1b4e1d385378a464662253c4a700d601a4857910d21b6440c14a80eb04b62372253c06b00ce)) (q (ReplayFast.packedGroup 6 0xa2a3acc37d0d151d3633c87c30faa180c2f08727870241122dfc087011616fc19587270f961c9414547278b6619e4044808d011616ec46993670b7a178430589130a5e169c324937f0d1616740e5837d0706080c12691c51ff200c482145bf8cf2021c0458901065a0a2c2df87210eae0e5c1b190448e2b227c046808b0bb20b3c46589130452087c82985c520c916fe046808701161784465828b0e361ee42dd89190b8216fc16790ba8e03087c9c446eb8552094a369c031003a08b2360d1a506b11a8e18482508d370814128466588624bda331c53b0bb215922b8d3bb0ba114de3048521a4ce196a262c0e9094d130e07c80aa898309f495244a7a69a1a6a162c1ff0589120e87a90ff0b6a431220fc0fd05a909a61348ec50f8e3b1a134c269098904f601d813c87eb21fc30143d18252410a1e7c5610777081c115439b838a4e0217dc63107b208f62a280368473160c8424203841a467a0cdc059045504f606f9274826750f412d8e4e8263176c2a3842b0b9d045e08b8131158a08845694131843a087c573411795662af41118ab4822b189431591c501a70aa412740a58c7614c4375865680b715bc85e40198032045c099805b081e019c2068fcf00d23ebc7e9938d1f76096c3698ef31fba1c9c7d2405b80ce0194720840b1c7e390c369938d1bea38dc03380651fba209c718401980ce019408b81310266033c06080690052006409e80a500b6034c7198e2f077646640f68393076e05dca278e371fba38c433f87290aba14dc6fa40d380ce034c06080290032103408a84991f323f441f883bb28d9045606980c1093e103408a80671f32116c1dd867e822b034c060849f081a019c06780c100d23eb47cc8fd11de23f748cc81ed271a3e8c1c981770e523ee202dc0a5027a019c08b813102660454034819b007a1034101843b00b6502c7d68ef1271a105472d8fb880b7080c06980c1093e039c206806700d2016c7d6845b08a638ac33f8fcd1f7202342338295241e1ab436281b10d063f12101c0e7081a00f403380d3018201a4014801909323eb47e883f10ac24e347d18fb924b61abc35d819d01523bc20cdc065022e019c09e940b1c7e4e3471b848b11ca0b0445b40a5826204f4a17806700ca045c099811501a60344060806900b6009c1018e331c5e066c0528e3f09321b4c21d844d1bea38f4020817f08ce0f3420a86b90dc21d7420f842109b616cc7118e2d021a06b4380815905360cdc13d8e34814b019408b806700d238cc0988133022a118ca2780ef1fba38c402281f9106e38dc14a8239014a37d211cc48b05062392101d42f0cfa019c034803d081a502c7e88fad1fba3e8c12c8f9901ce496c35686af0d76080c7158fb8840747bc03380691f5a07e414a824107ea06747788e0f1f2a022408693de833b05fc253413d8a3e04f2052c19b0182019c032805b0032383c05480a51c5a114c0ce810d1c7a38bc1e681ad23d9066e068806700ca009c04580891c6a0e6c716413d822e04f40338065289e066c7ee8e308337019c08b8065027a4e3471b8069288e38ca09ec1170266019c206813d271a3ee209ec11700ce04cc206806928323eb208bc13d099204c408b819b0cce21a4458813d0262066c3338869022e1324099884d098619543fa86a71042199c2d883eb0ac20f4430482bb04b6423a0cdc13d0336143426c819b0a1a51120cdc13d10b6135c4348117027a1324099806b00d22134a1084c30b3e178432a92db0fe9045e7a78115047a122c40780ef035e04cc206806900ca10ec10181171c1a3a1c229845b1d820f3411c8463081a042c14a83bd07f2130c260819a847304cc032840d022a06bc077848b0406383409880d11d420ee491a420380823d1a08bc3eb022a08f409e81310cce21a4319848b10b6203c07781af0266118c20684c90216016c42f884d07f20fcc26184c10caa1fbc3f687f90f621d6c17d8117008a080c11c93df0ae21bcc150839703b508e603480650471080e0d780d100d2019401382011bfa116c10185210cfe386c1e78272840307e4360411780d2019402d8e651b164e3408b8e69052a080217dc2190aa508f60998463081a04f4098823d05f6120c3a6944c89070304032802900324664a1783bb09060fc433f855d01523832241c3a7076e01a40328019004e19fc22d84510bba37f47068e011c06381c95686670b5203c414a81b705fa02346fd856704ae448217dc23d026604f409882fb0a4604f217dc40d0182019400c8df901521034a26866728c508f6099840d027a019411e944309ae148ca268e5d087e518c424423d827a04cc098840d047a0bec24183eb0cca50bca2686670cc5199633f86650776198e20685b12899120e11e848287770eec8cc42fb81a600a400c845128620fc211ec133027a103411e8523289908f609e8523022a04cc01480d3047a1404218423d881a025c22883eb231608f4277945e84734e3473d4203835e042c060806900ca016c00c823923fa076c0eb82f707260e540bb81791cfe029c7238ea508b64b3a0cdc0ef035e118c085806500b61b340cd823923fa47743ba81db03ae0bec2ff82c702f206048b691fb0406198c6c68d8f2289198e20f842109c61e6c2dc457181de06bc231823923fa076c17e83968ad74ec428e45258a3e164a241c4870916) (q (ReplayFast.packedGroup 6 0x352c27e8b2a9d873b0c62c84fd15c93b0e27c84fb15bd3b0662d84fd15cd3afe31b89ca9d7b0afc8a74eb785c6192c3184eb5a352391a758c14b0651388e2798e228d4b1a9432b4eaf85c60d62756d3c312952cee11182211675089603082249d4b45dc4a54ea3849a169274fc7371d3d3a8610f913a9d3f18541774e97806209d2748c2231c393a3e1718da506ee192c195820306413a361fc84cf0caa1fd43df85729cff14c431d913a9cf70b6c321869e9ccb393417a4e61999e392c6114e5d8446383e70786589cb7088c16d945d0ca939660e98a349ca318ec32b4e4f80a202b2725c2231c8f0b6c1774e4187c63e3a70cce190ced38fe1ad9382889302642244e3d8446026414649cb939619da71cc35b05c60ddc1a94e359c9a0bca717c221271138b623684329c5718dc9b44e2787ba11d42194e2385b612948a24973803225ca70ec66f1c3714cc709d1770aa1383e16d945c9c17133c53d4e07899e1952702c6490b49380e0e98aa29bfb35b42668d589bf3025489784bd07ae04d401b4df5812a0f5c01b4dcf954636be2688a7a93db074c4f64d399a72366e6cd8a7e9a7334e46c184cb1ad136ae08d81389b3713442678d5c92fb00644be4979803225e248cc63d12311e5e3cb86809b330b6c1794d978d2619fa6c7c7b90fa5363631f86569b17193429c85a49b0f19cc31b940295671e6c27349bd8c9a16924dcc1c1024205c24dad45d0cb526ce3be87df0fde46a46c386569363169c29c89b08317074c0c549b18c92166a2d1c5a30fdd269e6d4938f07392666010822c932306e41e2498381aa07ca4bfd36b22ea48924b1c3f90ae5257620085a4902b205432c495ba3520bc24a6c1b901b5240e00c8902927f0834157827a925f06e40f84929a456196a48cc4cd26d1245e0e9856a91fb039c74b418789ee061a47cc4fd12511d7e070875e8e2706d4389471181161c420cec0ed033923be075922691db0a749a746a181d61a82360c62d0d8123960218e90916f04149e548b185564f5a44dc0412695099e14e8266901b119c4064809853e2022403c03b100d1a8e10786a2879f01641e74893838a0fda20ac041082921a6156915c90c70484865485b837e4c2a42ac35b23251c9e3488726909b1764476483d838a0f4208ac57f02290f4e15883d2906f1a34a25480f838a4cfa400c5c923491fce34691ba8f0b0abc89f478389e613e44bf472387ae10ca253c56f094d16ee044808b26d50d0623f82b301b50a2614483410b76219a2e2c4890a290d0614487f30ce21e0c14487f30b8a1c8c2dd8341087619f433c808d010e022c27788011b9e366c3c280ab107a03d407b834d07891e0e2ec8087011623844d18223122e1e0a400c5bb068205ac280883d26ca203a3f9c2890c6e46343c2c2890f070234043844906811c8e1a0863710aa1c8c33b87e90e4a270440047238b760d0442a87230f06203c04680870ce211243c2872513821fca3c1d3650f0a1bc4392935f138221c2391c8550b760d0441b88f113821c8c3908783109a4d9442d483790aa0d0431b808d010e218c4e088370fca1e0422448378bb219c433985c511c205ac41b48638bb216ec1a086370112023438f871b0e461c943d691b10f0619dc27293650c2e203c28088e11346088c2a845c5811202340458daf0b8a36aa42ac5bb0682022404689630bb2215438d872323621e0c272936512b6216e280880e907b1e143c0872510792156043808b11aa20844af484d8c6e26a433887e4909318dc33987e4907b18dc3f28673129a176441bc0870116251441088d0904f0aec1e2482184460a3240cc6550fe21dfa407c341011a021c04589b90bb2239c4d98223051a1c8c3c184489003022404687830f3a4d9427288e70fe71404470474d8fe2195a2ddc3410b7618dc046808b0e9a16f430e866f0fca452c3c088e126ca140447347e78b4e4bcc2cd47cf840a09323a6c66f0c6e224a2ddc66f0c6e023404589a7011a021c0459135051617fc3f28781088d0d0631b8679011a021c045874d0bb217744c688db0cde224c2dd88d30b7a1784305861f0c9a1a2c1a087c7a26a0a2a1a0c3630586255c9f683408e9b1d3431b8679010e022c4c485db11d6270c33787c705160b0c4af88930cde0224046808b0b76234c2de85e10c16187c3ff864d242a1a2c19f837d12891f1e33791348e9b1d34045808704460a3438f91a90e4a18dc177861b0ced1d3646d85db11e24d9c29987c50f5a226c38ac2210aa10d061be893e85130d0414445bf890214b21a0c8cb0582227a144c89f051224642ec87cf1196244c38f821f0f5a154a144c7150f961c941a082890c150d0638a87c30faa178c301428991960d0448e889f010e022c2df8289232e087c2d389128e2b0d0448e808d11a64d9c30589130b4e465c2df88ca8683227c33c8089011a022c38a874d0f8e17843f388f90c7e195c3f7871d0e7e1f3c48c85e30b7a182c30f864d0d160d8c1be834111f91f3e043808b0f9d1f1e04680870116180c2dd88cb0faa246438e85d90f8d1f9e33c87268f9f176446587c79226087c144474d8f8a1fc43a686570c7e23e238ac71512321f1c3e287f10cae18f448447c7811a021c04585bd0c22195c3e388ca8b7f0234043808b0b7e2474145871f0e361fc43dc86570c2216f23e3c7ef0e3a) (ReplayFast.packedGroup 6 0x68c0d380f501513f3e6d282030c9e3ac279dc53927353a3630d82ee98ff0b0c3524c7185820a1a633c2db0c7e0c0a011c35d06a60d5401182e901a1317615f839698a703247e7495b8a6a178c746484580322112011c0910046324240cd0cb06a1034606890e4900702440168f468c430d7431083e907d6256c1f788028c430fac4ad862110323d2480589731e7631fc6298c5d18e2319c88e9064903331a46308c5918ee3d3c63c8c4f083618f4267848710321112807c48909163122805d00b09a2132c633500b98a613346254fc198e2133462f4f6386fa1fcc23f850b0192412a79dcd3f12e6353c78c4d5d8a6a178c2dc4d4f8ce219bc6374d3f8c7e18f46184d35899628c2068c0d104e9343651a8cfb899a28c264cc35d19260d4c0de81a2925318cc494497389f213cc62b46218c42256e255816b0a0e409c278462187de0fa41f5835d0c42200e34686470cfe15742ac88371fce18c425d901905d643348bd91668c4332644b983eb06ba13647a488030d22343433f812d0aba256c6ee8f630c4132461a983550126432a4adc12d1e92136424b895b1ec604b4310d08f0c6e18843f1495b92b6403c88a480389b2125c4018c91065e33ec24490f6993325cc1f58d35193134e6048809306a934d626c8f491a1a04b469c90dd1a6934e61be86911ec6353a69ad033154a19bc6ae90a69a1b0df434884bd0c4e1a2c86b8cf988fe459a64cc6371e7641dc6868d0319f2402c678497387de0fa41f5835d072625cc34686470cfe157441b8fe7097640644dd90cd233243924b9c3ef07d20fac4b9835d072643ac31b84d91e9234d4a198d39219619bc6ee8f630cee1ffc3ad873723622a8480b835d097a128c64c8fe91a7d32661c9835d06c632626eec4cd09a229d269acf4907260cbc26c835d21d610dc24b863721e643dc6ee900f0cee1ffc3ad8737236234d44be90cb21ca00c40a68fc1202f04b417886218c420b6c8454fc19f823d241c9835d097a128c845901721ce3266852838b1931405e1b182fd06a2080c84f4d359a6a38aa807c4f909e6403a69ac63f0c7a32ec652841b196525ce1ae839321d60fa41f5843707de25cc8658393092e136469a8f490cde405c19790dd206643cc87b8d5d0caa38ac7ac843d0fe204b486a8c02a1d702fc06481f31fc943961ae90cb006e438e0b38f469e930d747e381671e91437653c84cf151d3d261ae8fc71e92058c0a550d786ba06a40d193f102c6461280bd0171add4356161881ca19b0d744dd81a903464fc40b380c1006d248e2438922a1970ba417580369a6b34d46c145c589f2171285ec4f90fc542ee0f981a4a0870d541a980930c52410a3f1c6370fc542e6338866f153d42be1be83c2a1530df47b050a78c6e0bc47ac91a91ec6423c3ef4f39891644b2648cc91099a299a64cc1531927068c0d380f503e5324631b8f39192218fc83b936899233ce464a8c91192632642449064a14b0e5c8528d3f0586306a69fd133248634fa852c2c31851423e338866f1af5422e6638cb12296335283bc6710cde341a832c41b0f2d415e338866f198941563fc9360936b196c3f889b50c361f7a829c4f909e6329a7a2c2c3072d360615382749a9f35bc6c18ccf1a9e106c16d82f10e6a1cbc3e091b111a613846c0861d0c9a3d142db504b838a3f3a821c69106fa46ac1aa903985661a2a819c63d0c7e32d27a4c2e3070e193c7a48328a06319e4345502f86a220043184ff385b618fc6cf4d6d8ffe46c48994d5d8c6e185416d8fcb26d134d66a68d6d1a6a357427a86711fe540b624484f923f1409e1f58722a0330ba429f8630a02f18dc7b18d4f201634da3cbc797224d403e2458d12a01b078c1e2500b8fca106c3c09007890e11127f9c63d099e38aa7f4c15306a53f9e31384b50cd13ac61bb82e31d613f8610e82ee9fbb16842ce8fd188fa10027e7c0d5039646aa7e6c5dd1f693f2e65f84f519513f268b982269f5b192c171835d1f5920761ae871f0eaa0e5c1ce8363039a0d440d48263012e0a2a179c6370fbe1f948d4872105e60a3404b881c9f8f0b8c1c383529f8b098c7dfc2e3070e0d427dece4719893eee10e8e469f7318fc7154faf8bc2180a7d6c35306a2058c0b382031d61309e0528c2685f7193417d4fa5806e0ba417d4fa3844645e27d0c4fb09f22c5a7ccc63d1c553e56161822325c9256e4ad860f0c363d627c9d13b0fde187ca2d4f8f84464f147c5d4571f13185488b4f838d224dc22d1c5a30cb53e0611189ca8de318dc37686f1235219dc30d82f09efb39349c44f7b899a13446914f758446384a7b5c4f909e6350a7b4c22304422d127b1cf6309ea13cc6a74f639ade13e46a44f6186620f0a75fc2231d7d3d7e3288f5b8a8a18c26bfcd7509e635fa7a7cc5909ea31a27a4c20306a13ca631586271e513a8e7a386290b4a3a8c10182b506a93d1e1ab8353056209d27a0cc6b09e631ca572cf4115ca13dc6344f4189e613ec571495b8c66256a79eccc909e63302753d09d04b63a9a79dcf3919f213d46814f3989e613e467b4f3784462d0a794c2490b493c7e096941e9e3318cc9b44f158f5a1542786d1bd07ae3c0602b83f0965b13e4596495b9c561f7c30a895a9de714d47464ef1843a2ec2777ce652781352e6a584f909f62c4a764c12d23792aee27e8aba9a97))))) (q (q (q (ReplayFast.packedGroup 6 0x3eb43808c07025a42f26b4d3431abf0bcc16c92c88e03069c229872285e70bcc3808aa4993319bc27a8d6c992f04b43f14c099f121542380cc970e020bcc2998c99181218f494d8b4499331c041118c970a660bcc7a49033227508f62a1823c992f0bcc0de925b1ade1c04299866f1abe12947a48c98981f05ac1a94701981e34343804c0f85e631dc38082f3178e318431e8c968e030bcc0de8c7885e7386c1798e71099a35a438084f30ce2303c75f8f491975386e1798e71099a35a438084f30ce2286431a82231c353e667f4924297b73ee45ed4e719ad21c0417984f306ba39c475084f30c6a3f1c0a99177168208844da4ea18ce23e647dc8bd29ce318d489c4e5b8c7a396c42a4e618a663a8272dc15326b935a61798cfb1e921c041798ccf9a7e13cc33890e298df39c42a84701a4b60bcc98981bd05e635a492d87011f9e4c7c6378c191cb63312637c5332536333c5a147019f8231bc5e2835d0d220df47e783511866098c32c87ef0f621f0c95285e10d1619343808c6c9ad33d246b44d4f9f82353a6b4cd6905e6496c6fed31f1bfa3ab460c4dfda63e088c6fe8533227537f698f8cc51bfa396a6b4c2f3037a496c5e28fc1188230cc6a78cd58cb21fd43fc86a70eb61fa6161912d0a220e72179cf49266206f49a187e902a60bca3f4c4f30ce2136c31a8d6919aa088c60884a50fd135a630e85331cc235a266ac4f30ce2136c31a87df1d6a4192179c1bd26624d0c27986710c6a0d741ab826305e614cc8d2822317ba482460842f398520bcc66a51a589e646929a1c1bd1479496e0b5925aa66306f4998816b15414cc60de8aa124b70d741a984ab0d0e496a8bbc4cd22ed4c7e31e863f19654c4e2668a8ca4e33ee463152598c6619bc9df8c371f3232da8a3d14724863592918c35d03453446688866f06c6453c15f8bb49a9f18d46a79139844626d26a7cd4f277e30ca738c7b51ce1387631a877d0ffe38743ea87b90c0609f4952481d8fe22072180c2930601325e64b91389cc3423c31a87e90a6649646bd47e98fbe1fa43ca879d2486331a667c2232271326631a8ccf193239828c9c4cd1f7144e632a91392781438e31a9368a0cb335465e9193198d11169b684449f5b05ac255923109e20fb4832439986ba05ac82141bd837a0e647b1c621154506f61cc81bd1549340e0b1919e87eb0b1c1fa93c099fb1edc3d8875b0faa0e5c8998602837b49c41ae8f630379310e1ae803121c506f60de927102c6467c1b18fad0732287462182c3072e1d4c3d893c1192f088c51a4c438a6619bc31a8c971a0633f462184a50c8a1a7e11182db0d3e1ebc9e052c5972613d45d3519fa482142a64cc64505b64b120dec35d073249c464c90eb037a04b47d682d9233e0d541b18a3505e21cc43a987350f6a1cbc9898c971e8a2f5a989c5330cde18d49898c1318121294322869ea627088c9e04c999f5a0d74323925b0d1a326425b93b8a6170cb48cb4f3784423cda179c22305b60bca3cac2db0c8a1e5297dc15303451c063808b56a5eb14c43f0456b891215aa974c77d0ea61072956c2c325c906f61ae81a3192603540de91aaa54b14cc2dc4e4d8442393292dd3e91e8d3a963378ea4a3f71c943db50658852432a3e3c2c30f8d0e661ae9065073141de10f89f29f7b0fb47d7c3e721950e668fd8fad0c424ab483b83990c6e3ebc50f8fbd09e62a6a7deca7b09162a6c33886049f5f3ebc2798fbd143539367238e4d27813ef61118a77091644b43ea87b10e624f047de4faf8c6e3ebc92d92db09161df43d292a50a29496e50a8faf8c6e088c92d848b225a3ebc3ea861727094b6e338866f1831496e92d86710cde34b292dc6370fbe46a47238a4287331a347da864706ba05ac918862f05b2467c278835508aa0d8c0d281a7039a04b492d8398a0ef4ab47d6862124e229b483b84f31a0e32545f692cf85b64b261119117a22e4f0283bd0771f46284a963c7df23521eb4958c2ef0c3e1542956c62124e228dc51592ad09e628ca942d2850c114ab631a8d4f1f5e2832955c2c3225a46141cb52a5899628627d7c2c3277a1df41b187d51f5e1fca947c6710cde35ca93ac0fb0351467e1748349233d49c68fd864702d612aca0984f107da10a4a2290cb2461496e9c782f0a4b3451c92152578a6a190c2f1924d847615d28c9d2430f3a464a920c47f0fe548c61ae8f4706ae12ac9f5522b88ee142a913c79b0b6d39b673682eea41f05ac92b51fb8c420d748fd520985b6129493851fb8d1a47a62ef867e9d2318d474851e197da087c5bd51bb87be10228d2c6351c39467e3f982b304e9466615b8fec92b718f44ad51938cde1fa28c5c48b0a6d46163538756a2ef18f49ae47e78a721f9a8bac6330efa1f543a982c3114248f49bc8603229e18fc0d8846501de179c92c516381b2142a8aec2c70a6d456e0b1915588fe142a8a2c125029918161618604a27f193434546058c0a453c899c5e106c61fca888d2670c11442e16182c116f544261608602a2070b0429b510185861f62302c2c30c0943d68d884e2a1e319c43378d46a1cb0b1c5a150d7a016433602981a6a14f080c852c30b06a1422e1618602a0cb410c0b58f629f5b0e1c7d647d38e9e1f4a821c37d2085412e23b8432a0330adc1265017840e36027e7c35d1f8e058c0b38fcea017) (ReplayFast.packedGroup 6 0x3461c580230992235c068882b1f790e2e01184c90716034431782d9097a25f40968fbd13a623cc48f438b804613240de868f0c8e4ee2068c38b01a1207645482ee804706f41ae80230d2e19fc2ef88cd1f9e2072466c1bd06ba1a5c33f81e712f120760de84d7037a08be34b81e706ba42a2011c023138a06f43178913097a207432982e3065e0ba409b822f20e2088c466835d12d5233641588d71f79207601189c50c5e244c32982e3097a0cbc1748137045e41c4466890306ba177c40e867e9207240c7de48cd8126023c46690c305023cca489c1bd138a0b8c16c802306ba1a3c33f85df123224944898f1f0fde196a48cc903123127164e48bdb179a272401181bd06ba1a3c33f85df124a27125edc1bd06ba1a3c6d089c523d12f360de835d12d6272448189c586ba200c0de862101a20e244e249c9837a0d744b58f49179a008c4e4892518860d7440183ed096a0bec7c78c269393008c4e4865a979b3d2401184bb1a7e19543f88bdb188e43545e64bdb804634fc4e7c65513931fbc3d8894a92d7177c95c48d78032235a492c019124a397446b491182d613c2136caa109ea2a2a011c911037a0d74347867f0bbe25ac068862f097a0fb41f384570046063429640d1837a0d74401862106a221dc13683ed07ce034243bc877138925ae0de835d0d1e19fc2ef8911070e0e2c1a493d50d1225ac19790c3156243f42da90f292d718a49dc438b87160e241c381bd06ba1a3c33f8803138a009c7a389c9031a12f4251896a93931a3c4bcc4570a5925ae481801912f224944b588d70cde1a0a4e2c68f05e62696296850312c1268629985b6923312ec489c35d13763ef2488c35d037a1a3c33f85df0976148c47bc45b035121de0138274905f0e1c822481d8d1e06f23f1c5e312c51a0e32286828e030d740b18c528d3f43d43ff46838a6618d434f462186ba0e2c0b1835288ab178c70e4399871240e41a842f3892a124c06d41bd80523d8c01481bd0c420bcc6c2868308aa13cc1cc8d728d0713346b144558c4200a41798d630c4206f401482f31b0a18f463d8399251e38aa1ccc621037a00a41798d8518f6304492d42f38d060bcc314839885e71a0c014925b0c421c0427982f31f9e3302179c2f30e0200a4310868324b618fc2798d55099a19543f787c3005218841ae837d08aa0d4432682631aba35c2380c6831f9e1884341925b05e600a46d7866f0e02396c9388cb68e0319bc6608fb918d51a0e17980290c421c043f182e30c5e1a0c7b584f307da26944d08fae8d0719bc40e885f0d0632da40ec82f18c51f8e7a487e28d070b6c3418fb88fc7188401487e30e020bcc337881d182a2f6460584f3232520763f182f30c4200a438088771e7a13cc31f82db1a0a355426682c31eb21964096881c90ef0bcc31080290cde2a4442fc633123120be26692588fc71c04179866f0052188419b8bc91222244c6228f4122ea2d6a380c66f005218841ae84ab02d6496ca0984f105b218a42838701025a20bc3f184f910be3eb4544482f86ba05ac7e3925b05e600a43108cfb105e496427c8c5a85e7188401481bd18fa18dc337835d05e6410c0a9816b1aea35fc8a342f38c4200a40de8d6511ee18bc3108029037a31f433782f31afe0b643f1812d097a132431b87ff236235d4921887702a6073491848f7805206f4310866f184a0bcc6bf8d7518fa0d7433786370ffe46c46888f991ac90bce3108029037a31f44e289c906ba12ac0b5925b09e20b6431485070e023eb409690bd1aa100a60de82f305b20b8c01488f718ee360c6108ccd04460bbc39b87f91b1923de01482f305b218bc47b84c9097a04b44e788f3143923de5ed88f70a6600a450e822318dd2f6e179802917b623dc17182d9186a18fc63485330cde18d432a87ef0fc212946304bdb91ee00a417982e305b218bc1ae816b09e2141c8198701025a3d644e7c029146923de0de802918f2357c6114029837a00a447b8f7b156123de01482f305c623dc4e78c1117b613cc6628e5d18312f6e179802911ee273c60882e305b218d482a873705de088c96d8bda98230b8c16c862f06ba05ac27884770e0204b47ac863d0c7e32ea4e7c8f7005206f461489cf211e35ec2798fa2939f00a40de8c290446273c4e982f305c60ba4314862f0c420d740b584f11f5a410c28387011aa604dc27c832f045e36f47d148f7805228ea479c2231c6a4f02341c4c9192e12f2014c2f30c5200a41ccc39908ab1a4447b4029805223cc299866f05e60b8c22a8dfd09e61a0c75087c1899a2862341c6351ee9115601488f305e60b8c0de8a0d08aa13cc7e08c4119aa30ca22ac02911e60bcc17181bd1a9e33ec667402991e614cc17982e305d218b416c862f06ba05ac278850708321c0409681371822306c27c82f10e6a1cdc3e087f90b6e4d6c72885e104c60d54341867f08aa10cc71380291d4637e465684c90cb111561ae862f02d613c428494130c523eb422a80c12175306e179835d0c5e05ac28384f10e023044096866f05b21f8a608c2f305c623cc69f8d0d182213e4517882fa82618a44178fac982323cc3cdc66f1e3113962db879b09c923de1ae837d2086456c34548f3837a4d0c299866f05e60b8c31a8d6917ba304432288f31c46306a479c1bd11ee23cc31482d90c5e0d740b584f10a0e)) (q (ReplayFast.packedGroup 6 0x8b65438a79092e121c116805700b212f451a90df15463da49ae50798bc21c9a116d0df25aa2a1c53c8487092e2a8c1f883d5045a132441b84bd28e6280c0248a35044239ce739840f20f108b653c848726b612f453c848721be2a8c51a8f69045a4d76840866720dd4d6e86f8aa3097620dca398a0326a641fa96ac01f25a94d5e15a8317049902b602780aca6a7088451a534f8442302286fc3eb21bd4d2e2f88726a68f13d42558a98a1bf2a1c53c8487266e437c5538c270a6d437e99b8a8714f2121c24b934721be1f9c2f086070faa1cc49a582cea69b489452d5337a66e280a9a5c6e7146a280c52482db1fc228729a3ca03266e169c5538c270cb61fd43538a7907d62a1c9a1c4870c114cde1608a1c9b7b11fc6de533188fe11dc9a450938c9a17c42ce48c7a0a2231c73b5051a0a2096c12c906aa0a3414412e90929c77017402f80631c754c4e33e81a4a5fb00d40168027003e0d7440c42cba326097416547a1821606bc3d04fdb97ca2eec1108b3891f7129447d4efba5fa3f6c77d531181260acc70e52fd82fe3bea77bc17f02f23bda489c6271225129e23584a6a5cb06c407786cea5c311fc2fe4f5d856609ea7abc46f080d1aae89583650d553d4e83990d304ae42827a6cf4d1db93c267848ed29e9b3d740bd8f529e133d340bd8f569df73c240bc8efa9fb705f47ed52cfa59e30dc10e8bd8a59f088410f8bb890f721ec06d5193807e464a966c03f00e94a6e2b18228a4e3094c1278313238949b601783f0a4cb00ec04d525b80ae04e292cc0c5093505060898140a463047c09c51b5a2e646d2911c35f0349486e9f58272a41311dc2779048a3fb11dc824472ba7d64682165c72b059547a632985b0a3770c2418991b38afe18c28d2c3f1006604e28c9c25d00e545de33f84572621134e25f84d2a2eb0f3423383fca2b700ec03a51478c7e18f464e51398186035c24d512388da1c8a752cab10c6a3a92888c0991449441e00e90dca1fb0b8419e50f7a4fe369419850f5838a05ba879c1c9029d439e04580891df1438e76b8ed124ca3b5286ec03307e123ce01a803311e54356349852ca17f03bc97050bb841a0abc1264c93992606ec0d150af803a01fa854c47507ba1022847c00f002a448a832c443051d416e53381d313c9415620592fc9ed717647b55039885a13c27c9c2b704a530267c9861118113e4e7c9865687cb18ac27883e5209540ce23b8430a023176c9c1487f890e180443f854e9fd301646fa4fcfa366138a7e0c56f21dd131614a84c49f7b06e40b74fafa38a0942351c6a3081246ec01a831304a13eb607d852c9f33024c15780da9f13119c1e683fa842b09dc13982150b9d3dee09088929eeb0ebc1d1867e9ed714ec2e84f6385ee0cc2263c62902d60d749b144a9821612a42634f4f82d60d741a94f498832173a799c15524853cb616e833c9e47039c0ea921b00e93c7e32783309e2318b4312832486070b841b283029d7f165c4e4419d80820672476c1b511d936163488d8491cb038c472489b81c2226a751c67109bd3a8602f91fc9d2b06c49a34e8985364b32738c05f28491f9e32487e691df1c1c3598073000e09023fdc8ef081a45fc3fd8013000a3a22025c04b0ea1397631a877c9cb718d49fd4e5189ea1f7a71ac5430801389e32685fb0d15388e88886569c3b040c9114e1b8d160acc1cc8355024e05c26fed3750cad37761e08dbd855a4f4a6d7c3850706036a6d0c68f07061a2c15689429b0b0d6c8574d838ba21e142d24729a1a241c47998729213d35fe66782d09af7189c314812a92e725cc7a745958b2a18c26bac35f03ce06a26b8c6510b4130a6328912f185135be27c885e930703144c14d6d837205d26b4c2e702e9359601b81671921358e8418ec704b242d26afc4f916a5354e18a86309aa309941434d4fa0e63cd414090c4888311042db4c61843a31823cbc4f30f2d33766a78ce309ea33726a7c4f309f2336a688c09101260d5a682d0c321a209fc7994cfb99f642fc796828120d133ee67d827d05063c8a67dcf1104fe416a09ec25d027933561538276999f0a9c15685d08677099419d4bdb8a76159402c8bda998b081c13c4cbb838605d2656c03126a531f6085814098f70ac413d4c7987c610c263bc325266e0c82637cea921a2096c84f4c69856a093a0b0c161034606ec0954c6198ba4e3c9124c53896605a4623d04b09e1310e3288c29979a18c2481c9031cd6506c8234c279bba437212fc21d04bd309610e922498370c94608c1250c61302e868907104fa430a5edc53b0baa492c2b24bcd85ca2f324b5c05324d9240e4b58902979b0b9c01b49d388e21262456c0191159272615b824e938b4324883833920392266030889890ef21dc649497da1ee43cc84f90e721da3aa487e9011054615bc0da86a092f305a4278496b84ba095c73e49259d56434c48fc25b214124668978037026a12f2489c62f0641240e844941b1d2923ce17683d8823f047408f863091af0cb433548cd85ce0c8243bc1bf03451c4e0ff871290570b1c401c48726f10dee1b292e486f3122c2448d1281a30de41bd40238046132446680d087170ab434540d180461324068835d05c6200c0de868f1f7e0e1c8228621056621da068c02301a2471c1c58a9514624b3c522438b899e29fc52192cf1459) (q (ReplayFast.packedGroup 6 0x464c768543da176022c76a543385ee093209dc20d1daa022c1028ed11d9650cc15a81cb03ee159c3448ee708d650f4a1f8edf02763b849db81051d9e3b5c12e8d00a87f031c106820f0a8a00d47ad8fc789d615c47e3543d9da23b2c0fb802d004e007c06d847108ee3b8476f813b287701fc6f9413b879a018c01f926b0d421d8c09d869ca867083476a82051da200b4013829f1dce4be4a0dc29f1dce0a4c76b9411283505460e38150a8630a5c1528ed71dce0414239927ca85f42ec76a5427849a00c40a6542582024a62a11c2b708fa17f2a0ec00b027d4f9e2b3941d1dc20abc76a82a91dae0adc773805f0522036406293e70f4617bc2da81f51dbd50761548ed7056e4f0a96ec33902bd3e460db805f05fa3e4436492190e0a00441224f918016003496e46db85220aa41558ed31db607fc17e82450db63e42608c1231821506e0828ee12842037407e8df3020a3b840808ecf283a3b4c062941b1dba508c127541b82023b3c07e8df3035e022c02e81051dc2037420692cd0d5a1ac436293ef053e506aa11c035018e1022a10c46108c6507e76f90a91db9507604581af05360964680924908ca506e9ed8edaa8334e6c89494118b0a3b92a05c06501fa036aa01c40d081e3b8428f8ee2a8030cdc0bb816ea7f706c414b86c4a7df022c14e86c8a44f4edc231846108ca3b7476f8ee7244e42a29f4c2591db20c4476953a187b24e829efc5ff27b71a2477353d990c63b329ebc5ff1dad4f5613e8ed4a79703ec9db8df32762097401f93baa78f0e9476c53c582a23b2a9e1c5ff1dcd4efe2ff8ee0a77703ac03b53b1881a4e9e95d8df2a73f0c4476c539b86163b6228dc08b0a354e3e76a93951d994e1612b825b1da237cc9c0c5ff257a3b829bfc0f10546096c20684a6a247113489147db84ae09f43ed5277836a13bc76652278b063b928d7d2771d9541869fb8ed49fab06ac0a7458192ee3cb22bdc5810af53d463378fd49df73bec7a84eed81ce0752774cee9050209f47764ee99dd209fc7cf4fd58ce219cc6734ebf88fa3afc2cb803508113d5606f9400846f13ec11b4f4da40239c400983fa9df341cc85082591d552cee093816e933f2d3c59d8b7e8ad713e42b549878ce619bc4a748bf89121472437c095012602441ac862f09e121960478091034221bc44e8865117d196632c91af225523161328095011e024c04880991e423be420d8155129d22fe4629361117d26064cf898709e626024cfc4f509f2267a270c41b244e1382688c35b1a213d2e04a809320c13c16314862d0b351aae13286aa91ff23fc7a54f039e063f540be8f549dfb0334064941309ae142a700c17d1e0937fe77e8f4c9bf737fc9bf8dfb04fa38029bfc27f050239a29bac0cb0bf9245e27d8916a6db032c064820b07214dae0bd81d69d17024c0488e6786b60d526ffcdff1cce0a0c745535b8c9a15049ad5369806a00cc17653658cde13f43be4f5b8c9a3d6a4e7c63d139d4d8e01984b119c743d42784afb95f6338c27d8af895f713dc2798afaa6c3024c04a92f6a6bf10644d04f6989de459a0a1c10b0285246e31f891a9de32d64639821f178d30767b48ef118394d7630f82eea6af05ac71c4e8d8aa61edc39b8e8d22f1138e9b684e2a6a74a1c7c4534d88b202aa89ec1b718f937f631f8dfc956728f41118aaa8c3b194419444e589ca106c89e861d1565139620d84f509c9493616e833f84ca0cfa115c2710455190e321924ca5d742847e182fd21d14b8e387825e9bbb0df492087f306b61a446ee50df869e203c817457585b6190c11d8fe10aea1d3c3974ddd9bba3612747c541183717c42e84029805217c45528e8f1492437c5518a031c9a28d2014d2e30d1a3a3c86f8aa31406306c014864d0d16287416092eb06fa0cb2975ca03143a087c52d92eb154a47ee6a891fb27814bae2a093492662360c2e883dd217625728a7c673229d4b8e747833118353a3e86f8aa314064d4c51a8a0318363a3c55285f10e4e29ac19a82c70fe60d8c971934c9d1f437c5518c1b0a664f043d787b70f721cdc9128a5b070e3a3c7df82630b7217843f9872706693a3e60d835b143a29ac19a82c319f9306e86f8aa318362a9c5018a3504424bac55293c10f6e1cdc7268a491546280c51a8221244a296c7478a1d04520b3c53582c320bd4d361c3934ca5d7306c553868d005219fc86f8aa3140628d411085410be217443f9826306c60d0c52d82dd25d54d1e10f93c0a55b0ad47f64fc787c613ac21c4c1b946a437c9ae8aa286430c8419281c71836052a48ac7f50cad0e6e1be83c0845b0e6c2784029a1be2a8c1168a1d0bb62a9451a92c9045a176c33e867921be2a8c32682d905ba0b6c52d8a4900523f1c7df8399101e4fac13a4799872e1e562f089148b6f47149ab422d950e19e486f8aa30c9a08b43159347095628d42db8795154a17c43458a1d06c6072c111850b08ee175c8d0837d070e29ac9568a488f2b437c551853315322a3c47d93610f3116de51a822d09562a643388a8f150e4d1c31584a30cf2437c55186350c9a4d7c552853308364d8c2db85e10d16072c28588fb08f61e64794879514914d8e86f8aa30a661f149b0c7ad0e2a280a9afc64d0be21a2c0e5850b08f611dc2d2820d0bad08b686f8aa3045a2a9c51a935d9f1e28729adc5f10b35) (ReplayFast.packedGroup 6 0xcc383c4090c9a18c42be8ee48b1b022489082f7253d100e17c8125024600cc772858d08063b722c6c02b004a033c17c80db01ba08ac76d85951da601840908ecd011213040848033062a3b9c2b7938508d63b5ca0588b1020a37cc7678ee1035a3b6405e86cd0d424c648f987a31dbe0cdc0af84db0bde16cc21c43158456515a17cc31505f111d623f8ee6862b166c18a42ffa6423b3a17cc22b1db60be476c830d1fa90be622f80c704563b6c2ca8ed300c2048476680890982007436686c923ba1d9423f8ee705f211d42368edd1dc215bc17f801500b64e1476b93c705a90bfe06387eb28750be60908ecd0112130422f85951da6018423f8ee70d921d94063801d1dbe11ec2388edd1dc215bc935943a845708ac23f822b024a048ca28858d23e608ac9cf81211d9a06d42ca8ed3024a048c084803300621c1c17c8edf279209d48b78ed509b64b7217cc03304564e7c0908ecd036a16547698123024a1c1c2c6874b23e604240188d910e2609d476a8685067223b4318815f05fe0be42978ea28e2701842d986850c62172438953c980c216cc2e587138e263b52842d0851db91c1e8428edd28be119c76f458d84564e7c0908ecd036a165476980610112049409184c1017a1c1c23184611dba3b7c2c690a88e0f00cc09181250456048476681b5011213042ca8ed300c24e7c05e802b004a033c22f80db0e0e00c4770929301fe3b5c6f9825b27923b742338edf28be159c4098ed50b9609d2a2fc5fd0b8f171ca0fc6850c614f262c69084a73f009401580cf01ba166c06d84731dc108ae012802b019e08ac2ccc0dd0b36036c18ac4711dc108ae7738599273e00cc2028edd1db243cc2ca8ed30ade01840908ecd011213040da86cd23ba0494091801d00620bdc18a82c5048a44843188ed503f24e1413a8ed11dae14ec11593c8a73f11ac234941e8b33193477381211d9a06d42ca8ed300c2022409281230982042401980310c62150413a8ed503fe0ce42cc826b0b6a3b7c8c880bd23e6057c26d916ea32300cc38bc46508d63b849738edc8b33022426081090e2e48348f986c702be11ac23484db1dba464476f4595a73e16522c8c5910b3218c2a2ec0cf029d5156018824e8b2b00c412644c1a87e0a44018824d287e165477382a509811656a1f8291006251522c7c58f0b29516e1018358a8af1a2476d54518af63b92a1fced305423b6c15193daa82300d42024f2985ca3ca47af47fd88ca11ac2348ee11dba3b7c04a87fca2d70ab48b547499d9e06bc17b80dd017e3b5c15b80cf00da041c76c830b1db650c41ca83731dca1d242c286b127ca50fa830c1b70d62017c2cd93ef1daa1ab400586c505423b4ca0893f6802706dc02f859b27e6514c35686b10ec21b5409f800b002651447738ebf1dba118c3f593ef0ace4182a29c59b07b201d42068edd1dca162c20253f3836e017c2cd80030012001401f813f1da21b7c36c93f30ed6159c3f58edd0b2e3b9ca28c465054a1b22a26c0611daa022c35686c5288f3b6c9ecc1b71d9606d49ec5445819e052a6a9c2e7024a354aa21c1050105509e12b92bd1da150860738074a6434c8476c541d8b6a17ba9fac2a905a14fa615080671d9606dc17e942b07260dcc3a4874b0db2507405e4e719ce20fea9d5d1dd05894e9e2c184068d6b1e2c24840cf819e3b7406b92d88b3703ac07786b4819f033c9d3414780ea00241fe40cf828e3b8423180cf1da606ac0df8ecf01de072c0e28edb1d9a4eac15082fd288d051e2cd81471be5166ea26859b274f0724765459b819e3b4c17e80d527d2166c7678e9b274d4fa60678ed305fa0a840d580d50dba0f1c9f4825b1dae4cb41c98372a7d3033c76981ab01aa492407493a7a66a3b5a986d3eb04f5340613d8439066e4c32396c0ed01d21ad69d38ece8d4703a48c9459b837606e4a218eca819f033c06a94271db1033e0a380ce89834e6c76d431b8b16093a067cecb019e06fc76740cf9be6033c073831b1dce515c102820d1da23b5401f80730d6a1cb434484c11db50c6e6f99451063600fca228ed08637033c68080e703560c6c039800b27e90c6e02e80cf0356039c680921d23ee3b3415281c31db5033e0a380ce838f19342cd41478186020a067c1ab01aa37cc06793e527ee094c76894531daa0bdc12e93e91dce022c14f8ed71d963b64a2e830b265a1a8c7708ecf284203ac0dc93ab1d41033e7728df300ba06ac06180d50b0a162c2c48ee71dba11aca2d8ecb038e07040dd8edb1d9a3b3c152808901ce1b1c90680cf049a42ec0fb8ed504ce0b041688ed6819f033c064824927d20c6c0a393a11da1516e0e581bf28b551766f98ed904ba3b5c1db83a528b71a8c767545781aa5156a08824ea89b072c76d44c189825132a29ced104ba5136a268ed6a84f0c44a13545188d611a476e944fa2e23b7a680c2f721763b5414f808b01aa09341028ed1003e094c061807f1be63404772846b0b163b72351cee51be6039c76d81ab01aa017435182f70f9e093485d82531da208441078ed50b1616242c286311dba3b9c23593ef0d624b34a25c40f096a3b8a351cee51be6039c76d80d7288a3b4412e8ed71db25134773944b1dba162c351544d81864c5aa25c1ab054a11ac0e28ecd2756511e0448ea0a88b3b949d2c2052749510e8f88ecca87f)))) (q (q (ReplayFast.packedGroup 6 0x1ba476e80611d96017c26082ad054e3b9c76a856f0116476416242ff85fe0184765831505523b5c39682b51db606dc9f342ff862a0abc76a82b71dce022c26082a91dae1cb40308ecb00be0ad476d81b70d9e1de41b986c50de6036406782ff1d9e0e540db850b0a1a076a1b9c05b1d9a1ba476e84db09de203476f42ff862a0abc76a808b09820aa476b872d00c23b2c02f82b51db606dc3678779056e3b9c06c805b1d9a1ba476e82ff097e3b8c29182d322ce3b7c26d880c85ff0c541548ed70e5a018476582b51db606dc1578ed501161304084803105fd0ce60db9456862b016c766812900660074012802b006209341278c430afe3b92169c4771ed108ae7c88edb1db20e94169415f80b63b3401980310116023476a8edf08f2172c13d816d087105669ac908f07fd016e02d815881a7487c6f9405b80b63b9c0698ed300c23b2c0d980890dd23b742608109004a00ac06782ad273e057c06d81051dc2118c38b8ea082bf016c23a415980c23b2c0698ed302b20bf40af41599dae05640afcedb00b64f6a0acc15f0e5a016c77380d31da6018476581b301121ba476e805f098200c4067822b0d8e1b344058d0102b21dd41e384bf1daa0cdc771847f04f616cc2e58edf079a109426d850b0a460dcc1ca8ece84571ba476e80611d96009401580cf08be118c06d8ee101fe4edc6f98e9b1d9d057e396805b1dce034c76980611d9606cc3748edd0982042401980d905720acc76d8ed505fa0ce41158d0102be119c26d8edf0bee10e202dc0d31da6018476581b301121ba476e84c10ade11ac02d83151dae1cb420185991be60bf43a58eda862b016c06c86e91dba034c769856f00c23b2c0d98109019e0a9c1558ed51db61b6c19c82fd097e20242cc8ee30e06166c3718ee10a4a057a02dc2670dd23b7423580d31da6018476581b30112017c26086cd23ba0c5476b93850806016c6f9800723ed0c560308ecb01a63b4c2cc8ed905fa3b6c3748edd08d606cc260808900be1b3c3b586cd0f461b1c37183150ade042401980cf074a0e4419b85ef02be16cc26d841f1be60b5499680c71dc210e49358ede8b331ba476e846b00c23b2c0d984c10112042475043158dd23b7423580611d9606cc04484c102120bdc7508267804a00ac067859881a700c418a82670e5a034c76b4267862a30a40188e1d055e0ad41548ed51db63b5c1338d009c3b0c54a2a4c298dd23b740308ecb004a00ac01880cf08be11ac2318ee71dc20adc70e929304aa036c07f87491be50c560188315056a0dbe9cd824c862b01840a98d7b00620c542cd872d1dc23b5c91782a928864cb417383231be60edc0738ece862b3b942bf8033003a00940158031062a3b5c614922e862b018476585671db63b942c28ee70afe0c5402f86e91dba11ac0d984c101121b343d18d011daa056419b893f0b6617ba0acc6e91dba01847658089036604242609219097e3b8c02f86cd078e1b1c3718e9506de0564767839302ee48ea680c6e91dba01847658089036604242609219097e3b8c02f86cd078e1b1c371930506724b040bb8e95072648ec76743158dd23b74773846b00c23b2c0d9808900be1304084803300620bdc18a8ed70e5a093485d86c70d9a036476a86e30f460ce40af84db0ae210e4a0e8ede8b23049c094859091db4cac76b474b85560ac476b8ed50e5a096c28d471785fa515a389cedb275e3b52383c0611d96009401580cf25fe041476d927d05fa3b4a374c47b006610022cad2831dc90c56154803128650bfe90c826785ee0942115c6e9078e1c64372870503fe0bf4133823f057e4b02030c03305fe3b9c18a908504560bfc77382b71da601841598ed5003a03141568ed705f2475c17b945c85f3096ca1d406184560bfc77382b71da601840908ecd05723b6c1598ed5067207fc1568ed70e5a0be406c80890982042401987030e0a483437186c904d6057c23385b30b290c5617f8ee7024a048ca2842ff85f208ac0908ecd0112049409184c1062a3b5c15487070e264cf46f98ee505fe45f476e42ff9da6018423586c701ce0bfa389c22b062a3b5c1548ed302423b341558edb054e3b5419c812306b21c4c76e856f14bd1c4e11580d900661022383c1211d9a08ac18a8ed705563b6c1538ed506720aa476981ff05f20364260810900664834371826b02be16cc2da859589b610e476f4315862a3b4c76c831128b916362c491b2862b4e1418a44038e5a15bc10093811da10c5601987170e5a0be40908ecd0112130411580d90066033c2008edd0ade4c7489042f98456036406281211d9a049409184c10066009401580b1035a06d47678edb25f24aec45882b51dce37cc76b8ed304b61c1c76e84a726fe500c24f8ee0845700ac01280cf05f2036c1158ecf276e0c54773942527ad08ae18a8ee72322048476681ad04561c4c76f83151dce100c0158025019e0be406d80dd0b2a3b4c0308089098204240198031017a1b348f987a30a3617bc76a85b31a0108ae1158edd0e263b7c2b390a884570c5477384030056009406782f901b603741158edb0b2a3b4c0908ecd098215bc235858c8e270c5477384030056009406782f901b603741158edb0b2a3b4c0908ecd098211a43898edd0ade16363a58ecf035a16323a5c0dd25764edc9d884a71be51c4e17c81250246) (ReplayFast.packedGroup 6 0x175c6d28ee701220a7c2da880d1d9a1a840ab894e85ab009c76f8edd1dc20b549198ed285ab0b2c84a8df305361a849809446804f3b747708463212a37cc2cd927900ba0054067809524fa3b4c01381471daa0b5494682ab1dce3b6ca2393ef0e0a20241b9c2f706df0bf49e24147819e50ac93f4027a4f2033c04a927d1da63b74231859b059642546f9805d028e3b9c15680db004e019c765831b1daa172c13d837d27d23b6a18dc463212a37cc2cd805d1db20e9476d944705fa4fbc38282c4828f118c84a8df3081a166c165805d05463b641db83a51d9e3b6c0d893cd1daa51349f78765028d0c569e38eda85ff0ee476c42f9881a4eea121c2431db50b2e9fa8ed30ace4c5c1688ee701b215bc133c4071db9093e8e2824e84870eac7674239a79a3b5a115c2990d91080611c80210101057e2ff847482b33b94a08831a82931bac0828ee100273b6417b831106160c4c1848ecb00263b6a05ccecb036e46ba059c03f05321cb425380771da61ab40349221019e0a649cc84a71daa3e647694019829203fc6f980b31dae3b9476c801902be3b4c12d82950e5a08ac2b380b91dc6199c2d885611da207e412091ef0d5a464a05ccee50b063b742b3814901fe37cc0598ed708e63b6400c815f1da6096c14a8ecf0e5a17842408d911b26056447784c50df202e4100839528ad08ae0a480ff1be602cc76b8ee508e63b6400c815f1da6096c4fd81590b5e199c771415f818a161412983110e923b2a0a4c47302924b4477141499dca3b640598ed70292020c6f980191d9e1cb4239815900f21acc37c815e8403076c287940882bf1cb423980cf093e22bc456850d01b60ae476d805b8362016a0a4c473019e0514769825b284e37ca00cc473019e4aec0818df30032096c7698145856e16144d7401984023b8c081872d08e600640af8ed50d5a48840a48ed3056e0512100c10308e649a20afd2bb1be611cc03c8159881e4e9c76e4149802a033c8f7881323ae159c17b81491d960bf476d82b9074e17f42d98e8880334aec6f9810308e6033c04982b326224a6403580191d963b7473c8ee3097e01e49438f891dbe172c8914145819e01a42c28f9927ca17f476a8ed10b664e62069c3d5047102ce156933480f70054a22406185520dba02fc1751d99016e1ca81da804b3b3c6f9802500b64e3476b4025805a033c01282ad252500b600a802d003600bc04a8edf1dca119c76e85832119016e034805b1da500967678df31dae009422f80cf01b6016c76986890e923b6c1ca8df3004a02cc05d87cf1dca3b442c282cb22524f5202dce9b28ad009615b82b91da63a6c76d401580661ba476e805b1d9a049c094801508be11ac2338ee71dbe13bc2e38438802b016c76680611d96130408480250056033c00a80d300f63b9c0af847f01b6017c77093b7253a3b3c1de8ed680bf017c0a28ece80bf1ba476e93b100f63b9c0ac92bb1be6018476584c100be0054069826702be0ce4969415980f63b9c17f8ed3004a00ac0a28ecf257636f46f9825b1dad0516069807b1dce057c133801500c23b2c2608109035e480203dc0d304ce005402d8ecd0dd23b740308ecb003a00940a28ed7253a3b840ac8ecf0ff601ec6f9415981a6051476b801500c23b2c17f8ed304ce13043748edd0ade08aa0a2c6e91dba0bfc769856f01a6099c00a80611d961304012802b270a05640d78ecf25764a446f9937f1dc1034e00a82ff1da61ba476e80611d961304069814504023b9c2b78f911db60aac1588ed71daa4e142ff88131dc21c2c3b593dd22a23b7a0a2c0d9002a0bfc76986e91dba018476581090162166c3968ee11dae1c1c15682a7028a3b9c76a86dd0ade4eaa100c01505fe3b4c0308ecb0982042415c82b31db63b540db82fd2511034e00a82ff1da6016c76680611d96130408484ef1dbe023406982011dce0ae476d81b724e50806069805b1d9a13bc76f84db002a0bfc76986e91dba018476584c10ade3e449408edb0b6a0ac476a40d381b200540308ecb021202c42cd872d1dc23b5c38382ad054e05147738ed50dae1dd41b9401585fe3b4c3748edd00c23b2c06784bf1dc600542cd872d04ce3b8476b80d90a3e1c1c15682a70a163b9c76a856f058a51d41b940158dd23b740308ecb097e3b8c17f8ed300b63b34012802b002a06bc0db8ecf1db64aec29186891be63b9c06992911dc24dfc76b93d307564162069c523018a03648b3838302d224ba00ac2ff1da61ba476e80151db6034c15582b105723b5c76a8ee7011607fc2b7938522d9034e069815f05f23b9a069c2ff1da63b6400a8edb0dd23b74121831511da080412d80d31da10c5617f8ed300b63b3426080310a364e4c76a42438ade4f6a00ac0611d960bfc76984c102120bf412180151dce057c750401584860bfc769805b1d9a1ba476e80611d96017c26080250ade0be436491210eca1c149c282451dae00540fc929d07fa3b44770840d254237ca17cc6e91dba0bfc769856f0bc2016c7668033011602343058ed51dbe11dc27784390b9a26f2121c2ff1da6016c76686e91dba00cc06c82430116023476a8edf056613bc21c8ee70b9a15bc4de860a84870c5476b80c505fe3b4c0308ecb00be130400e86c90e0a090c77382b31daa0be48eb42438dd23b74260856f270a090a18ac2ff1da6)) (q (ReplayFast.packedGroup 6 0x3b2c0d78ecf276e4f7c00540b5803201ec76581af1d9e4edc06e90951be601e49d892f31db900b60138ed7001a01ec765801901ba031c84a8df300ba1b1436491f711321ab4382800700f209041fc802c80cf01ec765801901ba42546f9808b011202d476a8ecd059a1c22013c00d001601ec765801901ba42546f981011d9e06bc3848ed905ee0e94008808b01124e3a008c07b1d9600640808ecf035e041477080dd018e42546f9805d0d8a1ab40088078801b01ec765801901ba031c84a8df300ba096c12c8ed71dca3b4408281011dc23b3c0d780270d8a1b24356876500ce00240028ea104761fac00640678032037406390951be601d4008c40d001b4b6476e400b80f63b2c00c80dd018e42546f9805d1db606dc0068ed7020a3b840058ed305fa382477280111da1002e0068ed700163b6c02fd0951be64744768803f0032052403d8ecb020a3b840db80dd00ba48bc85d8ee5041e3b542c493ef0d62514a006c00b212a37cc006825d04b6019c76882051da5003600c80dd212a37cc03d8ecb1db606dc00692491da5003600590951be6003401f8ed1002b081400c80c50499003603d8ecb1db606dc84a8df300ba006406e91f700163b6c03d8ecb003203140458003001a3b5400a8ed1040e019c02f86ad23de03043e78ed281830bf411f40678032031484a8df304b60934769405f8032037484a80731be50056005807b1d963b6c84a8df304ba005476982fd11450056a1e800b80f63b2c76d81b70032037406090951be6005417b805f1da60454045808d00163b5476f820d1fd23b440338ee1020a055a033c01501163b54106808d1dbe00640608fe91da2002c17b807b1d9606dc06e90951be6019c0abc1571dad056629182d282af04fc8f19192822b0bdc03d8ecb036e006406e90951be6017436286c90de61b6408a807b1d9606dc00c80dd212a37cc02e8015019e3b849db81051d9e3b5c8f883951d2a3b34a008eec822b01ec76581b7212a37cc02e801901ba1b1435680c7018202fc00a848100ce3b5c0838ed906120c4c0358ed12796165476e406b840a4e82033d095002637ca02fc2f700f63b2c76d81b70032037406390951be601749248e0904b63b447728ed7020a3b84008c0270d8a1b2475086ad0e0a00140088075048a1034016c56704cd009e04583cf1da900660338edd07aa019c76e840100323b840338edd004e11f49e140198032019c76e81f5005900be0d78ece805b056476f8ee700ce3b7423780cf00d6057c08a93af1daa16d40178ed303fe00b40138295212a37cc12d801510261c0c906877504d60cdc24d843b0846136c0ab805e82bf056476f808d00ce3b74237802d00d6009c0178ed3052a42546f9825b0e5a033c11c851b02be1c4a11cc0671dba07d62b38f5682bf00b4013802f1da60a5484a8df304b61cb400a80cf06e6448208acedb036204520acc067017345c476e402d80ce3b740168ee708d2513a016c027005e3b4c14a872d212a37cc12d807b01723b6c0338edd00d600b497c414788da07d208ad1611d9d019e0338ee1022a051600c8ee6822b42546f98027005e3b4c0338ee1052a096c39684a7081e3b8c059c51f22bd019e013802f1da60a5484a8df304b61cb4067937f02be10342318ee701663b5404982b301b6019c765833910220452059c02f1da642546f9802726fe3b9c0599456822b017490340b3805e3b4c0ff808b08c642546f98027052a096c396805d002a033c9ec86c90e0a0dcc11f402f804e00bc15b8ee7277e3b9405992bf1db902ce01782af1daa022c15a8edb056e3b9c14880270e5a42546f9805d08d602cc76f912307ae11348a885b31ed60fc493b80590d9a3b4438c9398816700bc1578ed5056e3b9c2da82b51db60364013872d057642546f98145274a3b4487180b3072a04547674145a12a37cc12e93a51da100be03480270e5a42546f9805d019e051477092031dbe02340178edd028e119c1e6825d1dca00647688ed91dce4f948fa87cf06220c2418982990ace15fc76d8ecb0c6206dc364876528960ff2017c1451dc201a4067846f01b600bc772858b0759051e0a28ee100d2033c23880db08e242546f9849f280622ba0a2cee5004e05142c293c2828b009c15d80cf27ae11d44d740279dae3b9401381451da60aa42c58158828b05147708ed7004e01ac0678147047211942308ee71dbe0ab404a80da8473090c0a382391daa0a6c04590951be63b640a28ee10b363b5c013806b0596017406786c90e0a0b1417b829f1dce0ab494680db09ba0e94745429f9dae0b2c11c8ed505360514770859b212a37cc02e824301161b2438282c505ee051c013806b002a033c14f8edf012a036c155836f1db50a7e76b82cb04723b5414d81451dc2166c84a8df300ba090c04586cf0f9a5072121ced91dae4c0ca234147a4f23b5a0a2ced7059e009c0a288b6804f49e401382cf0936051622b82fe822b42546f9840f093e14ac7714027a4f23b7416580cf1dc2009c76f81151daa024c93f927d1da6051c0338ecb212a37cc0a286a105420c520a2c1af036e090a08acedd059642546f98ee1004e3b7c935876923ba0b5408a8ed305360b1418d86a105ee3f54765411585aa098c76e82cb212a37cc77080271dbe49ac3b1877524f23b940678069022a0aa443d814524fa) (q (ReplayFast.packedGroup 6 0x55c1158174813f118421f84912472027a6c8cd910a1537ce3478e26896712cc25880369b2718f44504d918d1e1a2a5c1cb4905862e0a6b4d32d01b227b26b2c1bf0a59138627a85350bc6138255dc4f9157534061fc8dfe845708ac1ac434181260d021a5c1c306962cea253c0df094d31166508ccb07f232d261dc0c301ae127a471c8e30ca930a61be835b06a1308e9288328980f43fc7e090a0954b151c21785d68b8718ac2e184f094df0b3c86746c981160a4c36449ed820a127a4dacc2715011c3e348837d004909863878260936708847be945892bb0884201494f871a389a497c3390b49245e26584a5281923f62d7866291f719c43398c3a848319f412048ef838a05ca476c4890c111bfe02186fe918318cc4d948bf8be24d2245bc01b24d922be29d8630915b122c48b48a388f210c244ccfcf21f9204e06f92ee90230d9487e424f8c5a093a406cc7315ce074c622480b85420a7484346d98db22a92404c6290c5e4c320a8c12302a101ae242806a8ffb34e48d54709835a1c222a2c5410a891fee23781bc84cf0b9c133442988524d8a3f5c35f20191f3e27a88fa8047153401147a381aa458a3bcc46728c1165e2cb94228ed3041494647518a82424a3a5c0df22b5029e0cc80a68e93021c873473381f24d32032c3891c35012e032804a8e5b0d746b247198c6e26d238bc64912b9115633784548e270b947af416f89de05ba385c0550ea11c26070936a8e0f0aa49e9414183660502382c27f24c91c0e02983d708a60fc2374c1c3275d1b6e09b813504790ad615a82528db327b4537423783a608da322c4f9117d04f609e86088a3b14743d486a7225915de32283f90a6208ec2bb46818efa122c34044ed8c5e13b442a46cf86b6410a250c4a11c291a8632489b1282a441415b87ce8493092410b469f89ae46fa2dfc5bf0c11190e26b814b0232049425e462389ee055434f45cda68a195a2e3c12d25f5166e29886428b33016496545958b4e1b9a2c5c223282d1626283850901b515e604c84fd226a0a3a2a2c5f10f0a175a292c35d02d6402a28dc5410a8a09ea1b7c36f1dd23baa287c10103e51316138821689830df42f887f2864b08847328714849f0c8c19282b5049d11f615a825488eb15742d64473858e434a237c5db1f6911b61be83ac88bf074c942444f8442113a1cdc69106b60e6a227c637258d111611187b10e624ac221cc0390c5640e2213c4cd1c29109623187fa884706bc0eb441f8a621904311440385ba20721eec4f3099647e21dec5851f250eb634883c307820dce6de868a86df025c7748f9d05063ec219cc3df08010c6e15a9306862b06bc47e431381ea02aa17fc69726e10b5606b93e2809f069402781a285a709946ae42cd823605c2053c0f5009e029a165c0d9055a0a9c2b842af890e4a1214fc5db28d104c601a827304f20acc098429b85360a7c72b825920450a7e12e82571ca90a6e8108e5304b6407a14ac34d10790a16244860084d70df492042679c7236941bb812127ee0ca2122c6172275090e27e87de848311741eb8438847f080c30e42398c7a2a32115ce1f06a107fe0198021027107d66118489180d062604a847727a1006600c8f2f1e2609f4792416f838a48aa0afc1c502e9055e1718d688293189c3178322828b27242e8413b87f215e208ac69706be2302067c35f06b605ba060c64b0177218c191406b89ea106c22288fa80d301a403540b9850a4abc17740b78bc6180205ac5e11ed501ee3998fba80e70b1c724406789b212f2030c25d082d017e01b854904e200e6216931a805f0f9c01b402d90c63aba013c0ed045500961af83c480330064860828120d50066141827f20b9005622789cd004238b2009c0531be9004607b93cc801b109c005c5db2691001600682f700223b4c03d8ecb000a006400591d11da2506ca17400ba12a002c00280130031003684a800b000a006400680139dae041c14c8144801b0044769800500f63b2c00c80131db6003476a941b1da20814030400d80263b6c0088ed3001a01ec76590951be6006406e820d27263b3490e8039007e089c76840138032041477080111da6003403d8ecb212a37cc00280bb016e037415293f31dce01cc356906128dd004676c800505423b6c14a88ec801b0014a1f80050176006405f90951be6033c0068edb052e50c476b8ee10026017a006c00501760042005c0050032040476b82971db60a4c76a82991dce0a54a0c8ed2800b00640029227000a425400a8019020e002c76f800d0171002e03d8ecb212a11a40054015800a003476e8019018e031406781050ffa3b8477384611dbe0f7496f8ee4801b01ec7658019212a118c2358ee1276e002e0128ee6800b002c0068ed3000a00469cd807b1d96006406e80c5212a37cc126825323a63b4412e8ed71dca0414080858b1dc23b3c76e813b0ff5001603d8ecb000a00bc005800d1da6009c0088ed700324f7c9db400580160034769802700f63b2c00c80dd212a37cc02e91f7000a00fc7508ed105ee0052013c08b01123b54766820d27250036005807b1d96006406e90951be601746c88d93004e0e4c00686ad0d66019c37c8ecf035e3bb40ed86c509f602240c4400d801a006406e90951be601cc05a80030059019e1d38ed8804f009c76b800d0016019c016801900f6) (ReplayFast.packedGroup 6 0x141426b86470d1a3d7c1ae897517ee2ff41c4839905d20fb41f3872c97fb0bcc4d24bf79ebe2fcc5fd85011a5225d426b868d1f6a191c0b685df1a2e327c62884f5134a18dc240860497e72fcc6798cf517d63e3c61f4bf39ebe2ff40de8bf31ed226d453d8bf715013da6216920e97e726d453d8bf315012ff63478bfd1947360c53d4bfd8a020d740b68a7714f618d45168ca317fa346a651cf8f14292ff65fe84f51ca219dc8d4872519453d7e53d8a5312ba28b27abc16d09f212243028a149e9b09942f18d5d1b1e422a798c4bd026e23cc1f8495d88062574797c22316793c9e26b94489be70e346f94ccf9cf20fc2626c42d199d2fde0b6865b12521fbc626844517f213cc5fb4c4d989e13cc6264bf382da24a47938f8f17e613e45fc4f27989e13e46244f2580a60fc2785c5b121f5324e4318c929e0b4da419c4f038c5618bc49749618cfe26ec781896107a2068a781c4bd0a4606a40d1845b00a643740ba42678a02193c71c82670a0a05c277fc37d0d2245543454ef58c5230a2778c6911dd614b4281925885d7203c0b882eb205d3bb6348801101ee30a41688629193d3bae4d285051b61211607b80aa868321141a0494d908a253272bc8451cad12ce42284b288db2114236470b908a1c2a1b9c84506e51c1e42287068db7211436d46e9908a1ba22c4c8450b110eb642283ac831321140c4423d908a08f2009c84500253ba6422916a805f21140174c43908a310a29ec8450a793b8e42290f69033211440c487b908a21ea6d7c8451b5d36f64228dbc8e5b211439640d1908a034248cc84512310bce42282f2979b21145e64df9908a432a17dc84505f537d64228fa49be321146fc4941908a25026f0c84524fd377642293d29b9721149d748b1908a22c26e0c84526a9258642289609b7f21149a84dbb908a4be26dcc84525fd36c6422929281b7211406d4037908a00da6d3c845225d368e3e187ba9b3b074c20e4d95870e3efc2e087f29947088c725911f1f8a328a4d2c8450d1e26926c1c46f004516968b885a484f709ec7ae82b10d1534be2a08d829a570d7c8084c1b8bb6306a667c5db117d2a969ad875122ae15124dbc5410be2175a457c64d0be240c445f48278c762282292cccf24690f6e3ea908a87971fcc2e08354844b34c46508f9517f105b641388af1dc6089402983cb07de0fb402c8a1513c228b40b68a7a87970d744db42259dd2211441384ab115e46f4a098ee3044a14ec1f490cb0c62191c1bcc50109b1089677188270956504c4578aa5237a0de402f803507960f9c1eb83d507b6149445d84f10a02218c0f784d90d1a191c75b8c9f04aa125c0cd8225142a28b41118a7a844b36746ca8dc11b7e36ec6e18db11b46119c21f822482db088c6ca809914e5017e42283f1207205b402f4aa5908a19342a085f10c620ba417590cb1bea2a941a784f09a3b349c31848af897622ba648c2eb027122be422882709563b8c02b88af06ba05ac9078df907ae0ba464848af904e12ac02b8ee31a3a191c7748d2b108a12aca0983d7085a432c4578f0c9a3b209c28088451a5e209ca0984ab1dc6136402b83d7219634741ae816b192237e268ec4d9136a0de40f78db913c234745324d2f904e12ac77189111a5713c40b6925a9a4f21149594c91908a32441ab868727d534760e98a78993f0e242fb868a971310748c2908a904f19c453b4379908a3b8c337860f0ce21a441ad837d1d160de428085050a0634b46ee8d2f17121a2c2f085f701b617340f4882697130de42808ddd0ce23b8c314864f0c9a30a464f8d2b22522e242d7823b1b950de63388da71bba34bc3378d2d1a4e3b8c33a860f1bc218a4312868510aa34740b784cd0b9e466c2ed83789bc319c46d38ddd1a5e3b8c1be835b0d22183c34585e108fe173415d91670789377642286710cde34b4771837d1d16185c6ee84c10fe60cac6268d2b0bc22e2464f857517ed369e771837d06b61a4427685070a123ba41378df10982191c3f9832b1f5e053c775835509de4bdc2d682291bc2369c6e28dcb05fa4b3c5b04eeb8b8219fa137c84506fa3a2c236839b1b0a18a49e9826f185137c6771837d1dd21a4426c89b51be23bac2ec85a922b2385a775cf831dc502d613180b49dd319bc53f451d8cea1472773c12d1dcb13648de4ee38ce6294a770cd6d03513b7e2d688369dbb19c48a44c118caa499c44847e39822052a253c5350fc50a8e15184a69db70b6c0968d9e9db31a5c1af920a9daf19c44504ed58c7e388a769c5d90cfd3b4612c8fa69d9f467426b8f0a9c230d747084ecd939a0682758c63b1d613b2e3d8873126ba1c52758c5e30b9939463388e508943133425040b1816201d2751c68f227d3a86836856f20e93a6e27b93f89d2b17c44de4e8984ba3a1273cc057219907069a08121272e07047584e718c620d3c90d446d86b60df469c846c9ccb13ec78c4e579b5e0eb25b6c63b0c7e2db272ac62d0c5218bc2d091991e09394e2e785d50566486a404c2b11011392617082dd186938b689983969bab37549bc4e1fa0be199c8344e1d8be21f9a70dc53f040a15924d0d37b1341307660e8ef091ff386c47f494d8122253270dcf0302fe05e477a40f19c363cc40788f269c37038c07290ce801f3d340078e709c2b021c0468efe9c1313ac23b8c788457)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19c24ac4fb09ee125453c403984c600e2032c37d1d161414323869106b60df403280db03d24354348835b078a04146d88de11dea019247bc64d1c2d1ee6970868a8e531ebc3dc92a48e071934236470194f605b44fd844f14591a0e45085a98c7a29d22b5c4f709fa344a033c06713c112de27a8b04892b140453b4389871213f427d8d1488df1224a044389961613e458242258bb6058e1b092b880ef19ec3454067844a019c1be8e8b00ee0e2438781630fe63b7c15684c11dd606f20b1c22500ce01dc1c4870f1b0a1a440b187fb08de14b43808503092a3b8a0b1c22500ce01dc1c4870f1b0a0df4745835f0e5a3bc425b813705ae488c0b18f1f1dfd12de0d483cb80a60b5a1c4c69103ce0e243fd872c87130df434881e703c607741c4818d10aa399c31483410d150e2625e86271dfd01de112806706fa0d7c348867f00ee09ac3f984d70ff6029c38782ad0bbe0b441e580c302d6467a053c1e303ba459c1a0816b1ccd01de11280670d22328c112806706be1a4433f85df014e01dc192c4bb0351029e03b8eed0e1d01de0f384d880cf089403380a71a5601dc8df8a15096e0c921b9c69103c607741d392411c4e036a1b7d1bd097a12bc4574077897601da192cb8d16a22dc45c781a785ba4b2203bc0a7044a0d7c348867f11ee089403380a709ae34ac0ee8077094612ac8cf838102da29ec5168a75148629fc3418a1480ef0894033864706be26ec03b81918d220eac1b94077844a019c1af89bb03c6029c348867f08b6069c431845707da459432392cb03ba34ac0bb8191232e0eb472b82310a0e22bc9d48a150c6237ec1b791a70afe3cac4818b8d16a201dc71041918cce0e9c3f99241129a0adc4638b8d16a225745b840a780ce191c1128191064a46fc79880a7107a488a053c22500ce191c1928389014e46fc79884ab0d22064409b82d7004a0e1428580c7015112de53d8a2d1486393453f4325844a019c053835f03223f9409b81350c8e1a4433f84d7096e15ac911832507860e0c0b786890bbe486c69385d6864b08940338691032215ac91184d7092e029c264835f1fca04d4096867f02da01240e281750a0e16a43f985df0be20c9453d8a790c6a40b2192cd1718922e1468c8531064916a61d281071b5d15ae05384b700ce135c0c88137025a0894323835f0d2205b402382d7004a0f241c183810cce3fb48da88c716a22dc45c28b8b05ba42f20c8c0670c8e08940f381dd032246fc90b8f31074e12ac8cf4191844a079c0e684c90321029e033822506be029c2b5883d034515ae112806706be029c25784ab115e2fac31584d713761a4433f81e303ba467c1c18daf08ee1a242ef80a90bae007c139419182da29ec53c8a730c6a15aa03bc10b007a1b4403b40a78c8e0d7c34881910352014c1f882d707b2029c0124191a20e4b541af8beb09ae26ec0f18191034e191c3488d6d0a0e25346d78e571c4e1fcc19585f707c323cc17683e083230774323870300a6063c27883f1126e467a053c38126d1019e11280a700ce12e4112835f0d2206442d4864f0d0e3d822d4c225014e019c09b92cb17ee0644911835f1fca04d45f986910cfe176c0bb84d9136a0f9c2288037238a4fac0e281750a0e10042d4868b07860f1415685fd0e260cc22d4cdaf0d1203742d4823d137916a62d49113216a446c7a19083246e43220c8cbf7044a029c033813517e604dc21d835f0d2219fc0bb933b24221ca4327864d22b2082c91484d9136a47347e9901d1d8e443c7a183e708a238ec044811301be00ec01b9113013a07dc0c84729844a029c033813725964cec5fb813517e60d7c348867f072605dc26c89b507ce1144278916701b245ec23f91c50d160e9c984872897ef0894053835f0d22116c33f4bf386be1a4433f81e70c42488c4bac5010a0a05d2310c7d10146140c28280db1b5e368478f811480cf0d7c348867f0c42019c1af86910cfe12ac257845b115f3b840d3462188b635d2053c2250c422fcc25c8621044a0d7c348867f0bbe2fcc4da84d9026e125c1c992d51be2066c4578f3122b24454889908312ea05dc0c980a7008e40748208ec7035a00fc79148af826e37c411283810e4e22bc4e485b10092358c8418b8d1e5e2d425f9c35f09b22fae8de84bd095e12b41f88ccf00a63b824bacf43087e29ca4a1ccf90d1524de1c088f28c4308941af86910cfe0e2431081350a02079c282868702ea250c91180f7126d25860ba92228c430d7c3488d7527e2140406280c3018e25821c4c35f0d2219fc2ef81e7071204d409b85010a0a18840ba84b72446273429646218a0a1f44693835f0d2219fc6d081e7243618c44ba936927520e0431049758fa2349c0f385030a0a15c49d486890c43488c16b894287130d7c348867f1b42140c280850512c108967af8bf3071208946798beb0c0a323c678868d0ff633b427c863502da3e0461f460586ba0b8c1c38621181e467a112cbf30d1a3d7c1c487fb1f6a0d742ef8d950c0a18d451682251eae29ca112cbf91942089411182db06c6505c3f985f11a6518161c48f5f17e61a343fd849702da2fec6988d17058613e42448605059e374a396cf0d241d0e265f984d71ebe1a347da835d071233cc6c185df1b2a51221c4cbf309ae485c7af868d1f6a0d741c48d830bbe3654196438997e6) (ReplayFast.packedGroup 6 0x13d427e8b209f8b28bc27a8a3298af133c5484adf95be13f462b4cdb99b613f427a8ace99b72b2c27b8c0095ef2bdc27e84f515f12bde66d84f715ed337e31e823909ee13d45864afd99be13f457e456ba47a0afc10e856a9de712ac41a83d709e12c4627b84f5162108f69ce823d18852bbe31e8ef295d7329c57584f515dd3f0615b868a8d6b1ad49724fb18cde24a27d2d0531f953d76244912c9c57195c4cbc7ef0fe21ec44cb4e0b8432246a6feca7b0fd90c663148f5d06321a2a689cd6b09ee2caa633c6530b5d2b7e56f84f515c5311e1b2881102f237f254ac4fd116920d62558c468bcb20d42f28a41952a29fa41ac8350bca29142678a42906b290431f85e50cae1fbc3f88731099220d46d4812d07d646f4541c63318ce133c5418e511519319e5398e5114ed2e664f1936509ee2a124f1c9e71ca2278a520c5e511a627d67058a9091a718fc7564835945a133c518481f9506133c539481793ca133c4f045e58bca29342f2863f0caa1fbc3988a09102e288a40dcb991ca22eb240bcfbb147519661108e468bcb19bc2f28a4113ea196c3f787f90e3a1d6c50782bf247a24a432c89db03060a3c10e8a268cb3179452089f50cb61fe43ad8a0f18ba48f40d8866f12521fd43538839106a05dc8ae908b01de14447e045e58bca206c31f86550ff21d6c3f687390fea1a9c3df87ef0e6219bc32c879b1cca205c46982c724ae180c7d285e1103d234e4f889f3083a06046d4481b8c7e19543f8866f0c66277c3ef88d309ee14045344817946a280c6d481812881196631f866f13b2206c4ea88172882319c71582c722ba1444077836b06d23ec430145e58c7e19543fc875b0fda1ce43fa86a70fde1cc432983331f8a0b3c2f282c722ba11cc30185e10cb216bc40fcd1318ba319c50646598c7e19543fc875b037a1e6c1cb839d06ca144452d45e582ee18fc32a87f90eb61fd435388230cb2207c4f881bd083a0b0c845912d0a1a0e5c07785e70bca0dac8f54fc58c7e19543f7873113f2284c7dd8a2a98cf18fc72386a504ae319a7e0c5e71f6317948f54fa78106011c02492748cb327dc32c89f09ccb13ec49440b7891602da469ce6514d510f6469843d016d396672c89d882c30d74726414d829a053c09181609f4b18cc51c8a210efa20547d0c18108393c3627b8a32961f3c345874e0393d2380c5364d958cfa3652382c0df0e090916307824487c711dc1f14d4781de351a212c0e70849385634b91ac98a719bc51d48098066314a1a4c0891c290c661a4880882a30c640a84f9d869a437a7ccc6730c453e56337940481830cac06049978c6a265a1eec67107b93e4602e91f691af1a4c46b46a18b4e1a8220fc635083d3e0607693fa87c70f8c7e349cf899e273a272c4f509c939ee31b8e7a9a8f118c82a48978ce6225a5edc5d917b5206669c8818894f19042534d1386c63a8a62bc4f718ad2c5e3138f02952b133c54a44339a8e2c5a116c22d1a2610ca7bec4b90c6126064c089289ebf13cc27d8b229eaf2bcc27b8cc08f331fe43ad87f50d4e0b0c3cc908a9e8722d46644f31958e13ec5eb4d4d89a200a26a3c4f709fa351a597cfa1165e13f46a64f2f86fa1ee26bac1e71aea046c9114c8b8ce619bc6454f2b89f21c626afcd5f16b1059606181649e472d4c27a8b569e3f053491484af0979399e31f8b649a87399c27e8d429e1b13cc5884f09999213ec5794ef7957a13f45ca4ef58c7a18fc65b4ef193d213f45444eed8c5618b40e4812a99a318fc31d8cd09c033c2477b8e011fad3b8e31d8ee2972f2aec7078ec295772e5c27d84fd19512ae655d8b9309f62ae2775c0c503d92e5e57584f915e12cbe7d08b2e9293054c4a44ac1973213f45604abf957e13f45cb4b2d89fa2cb2771c63d0c7e32e2770c21d170d3b7e11691bc9d8f0cc408a42eb86b61a5c326837d0d9e140434581c505d5329e27e84f7194d399e59184f51625350e27b8d429c9b177495c4e35843a383a710c153012e488a70bd1ad12d635d232cc2650cb138460f381bc9a2f156c68b4dfb8ce619bc5f4415790c6055c1944dd38a06036a6d0cf6b25ee17d42184d3d8c7634f26c2c64f1845015602880550351351629c941507aa3f72699c64f0f721a2c15b83289a630fa469843a98d2e45321cfc39f075134c629c83ef194534a61f58496893b4f848db849c9a3313dc27e8d44828b4fdc0a24d17896a18c2154c2a924e12fae3278fbf04062faa4ccc0351331345600e80a896e319cc5b84d1388ee08b20b2c1dd06be05942e9c04f0152488a10ac2150ba533e624c91e5020a0efa116c4ab045933d61af81a899e70b8c1bb823e99e3194c26c49b99e5a27da11fce391b4a26e411f4ced822e13ec60e4ceb895618c264cc1551931333e5fd80369947369c6214c8f871a036a05dc2e30175314626789fe987f18ac36d84bc817702eca2d4c0f8b3e167423d8e3497f7015c25e46c190c61b025fbc47f0e4d2fce27984a097d70b8c1c383290a0a218c0a58e9706b12e3e4318328971b0e1c7084b8b8bf617e406d4b718cde33aa5a8cbcd0c612c2e07b8ed88ad7060c14744b78ad612dc5844b05866243ea53dc73918cd22660aa84a5113129d634b81e7004925769fc87ee862b00fc18a45a58b4a4d224a6d3eb04f124de27d88a08e03099495240678e02)) (q (ReplayFast.packedGroup 6 0x18cc7618061164e120c6ea82c1177e13445e34483890e403c6274407838e125c18984c90cb61fbc3988407087a0c9e19384c90cb61fbc398843d214a122c24186750a572aec31f8aca8907132432989290662376a193c4c90cb61fbc0e384970c662b445eb8bf9180613f49b288b5090e30846ed8def1d123d1c193443d843a3eec55d8718880f1324030c65b1d861fd43b78497214a24a41d0860f201e388c0308dc287432f1c62c848722050c4e0e38ab90ca60cc41898d3702da22d45b04313892e2ae449490a51726376a151c52b206909f68388ea904ba43420e3c1c70992194c1988e950d2e1534189827d27fe49ec7e7852d1aca07a43838ddd1b7a378404182911ed61c8c1518bf10b5d0a8e79a907309063be46a786ff218909f60e38e950ca60cc459685010736413c40f88170c462c5432b41c78ca60cc413e927b108a3f3c15d865b0fea1a9c30182a30a72178474a83a125b2071a1d0c65b0fea1a9c15d86030bc23a8c2ae83a0854716bc3758f352142101c87790951d563be47e382a284fb2ffc32d87f10fde2cb43298331212a09f474a850105d642e439886331252336c57b8c251732206a13ec65b0fea1a9c3f787c30ca616bc6ef907321a63aac12e8fd715822afc21e827d17092ffe5968c530a022b7c4944b2d8ca63a5433185d90b5e0bfc82e4b2798b213446244b25961a133c25b4b099612133c58d4b158fe21fbc3198e5126ca34b42678d5895df43c480e877c92b710f4596427d8bc63574577860318aa2ffc652827d1c1d10ce32a87f11e3212dc5928433162a256c5864b258c6613f47288c11164a178c59347119816430c83890d103f61c4257cc67315f142960b6838912513a562f290a50cc6160e7448f46898b14ec2c18e9485d30ba4262474d8c1e1d32852c5e518cf319c33147bd8f7a0a14224c41921490d1e27e8448825709c41a3812b006d160e2c19157109942962f0884c898b198c74484c4a1274fdc8524b83941227c450382d313ed2ca66c083a506a1229e7b5884d04e60364824489d96522e0a049c0c9012602fc06580cd135e01fc44e486590ca229a44ec08f1139139613284e4a11f423c3184a87950e09e244ec019118e2272848c64f01aa0e3c3dc438d8c9e1f8c06d838d1a65423e10b8da6a11b287451250858be23daa261d36120e90c4e18984c30a5941fe550841b15150bf617e8eb2a0ab41545054b9b95862e6c04c8b489d0304cc74082571d3141ee24489fc8b4b15042d24b29858e2ca27a3c53b0bb219342f885a4968b2cfc1428b448e531ca49e043579e8e0d5c89850758bee17d406d505d8c9a17642f88e27917e45c4697433f85c20cfa6a4c26527da1e547ca4b9180a20b5a010cb912589004628186250d0e29d400882d7004215c2272c15509c909ee9f5827a97e31a441c18e2696530b045f84b199a922ca427a8b189a9313f427b8d489ccf417452d4aed8c7a399a311c6330c2618f431f931f190a188c5764b738c7a2dca3ecc6330fb141864bd85b088bf0b1c22f505d899a295a82cc4a525e909462ec82511d12386a28bc1cd0a2d2b2e7328f1909f22b2a50ec7c11439415650184cd13fd358e85a90831ac6095c8ff90e0972313cc27c8b9097c319c43398be09ebf0b042e64d139ebe344a3d1c7a32329151e457854721ad10ae1fc842a99af19c43398cd6925b24b42ea50538c9e49441914fc19b420f5c97b447d89ae485a12ac25508fa3f027f4d14104621a2a543c2732342035406c85f71b2117062e0905285f32a1c7f4403f807e0be2541c6570fe22a0a811c6852066173a7eec4b7099e2c3427e89e48d873f741a944ff813a13fc3614d618c7a18ec6b04e138c22384a408c52f204510e640884392255414e395868aa09f19c43398a588a8f014c2a349d7943613dc4eb459d8c9a1672821c5db257110e61318153087141067a38357059940c64f784fb154d0d5e06a827506ad16762a093ad0f0a16721abc35103860d5a43fc53310fd40be9de8a70a03f407c4f74aad929650dc5564547915e02a40618174896305ac258842f09e110ae2988573270e1542098c547026210aa811c5db2636259c2e74d1ba23a346a80fcaa703a629c27d5cfab081e38ca80ec4f71a8313ec6a04e138c6a384a682c0331a0939d6338867319c934162178ce2885710ac98d48d9811e024c68288d893db49ec4f64c9b9cea326a806cfcf0a59402e238849a9bff103c6ff4e4581320a3a47fc8ff1c8927ae11d89ea9727122c2438b929a6f282c2688a029a37346c2448d369fd329cc2448a7891ff23fc12c8e0085fb390c17e8e869fbb218c18f4a878916121c5434fcba2e24f3c4264e89a1760ef47b54e75891232826bfcd7f1cf926d673a89b498a331445054e75984e3f2a35fc6bf1d5135fe84c840d213925ee8b88583109925c60808d7e92cf0acc139493d927a50d473a825b20d124f68488e89209d231673a907f081a41ea442c97b12ce24f446c8885118a25c2140d0471e2e0a048434e839fba3a0c2058e809fbb103c20890aa9d0b3a14856840d21613f5e7718f189fab4b647e345878b0e0ce27e9c0c501aa07b24d0c9a12781001601e803b00093f3e08293389f972a9c2658a969f8f3aac87c840d21dd346615685fc90a321442678846961b34ec27b8b0c962b346458a4b2189f2) (q (ReplayFast.packedGroup 6 0x85e219806118ce120c26488510c9e140c280868f0a0a14847f483ef07d224645e680310a7e085c7be838d02ea091c0f28ecd1349120e32d87ef0f860184633802b0d1e141429086530b5e425419a82cf1d5641cc869825d17050d4e1718b8f06a5027e072809e887b17847a444338866309c2198c6700c21a3c28285010a42413c21e8b25114218f469e443d8c6610f432b86130c7a18ec11c8b1f19c232646b3443d8c661fc458a8e51161110ce633802b0ca6196c219843d09061364116443d8866196c633802b00c2194c21e848389ca120a21ec2e30c9e10f467544e58fea1a9c3f787c309c910ce63380610d1e141428085211ea224a466f84328a43193c1718387208a34cc36087e289cb139485281ef092e2cbc36c8929090e36da241d0f10c66196c49484830fdd1396337895b125110f61f288630879120e5778b0e887b0cd412743ab8ce61f6218fce090b9d0c4e0998e811cdd093e315824e8057018401584c907020c4c61383ab14e90c4e0158c2700c20c4c01585010e4e178418f84c90c66471c40b881f087a13f47a89409090e294c53f84e514ed0eae7e78e14845b3b7c8de83d704590c7e34b802b099201849ff8fcf24f614b438383ab076e0c7c48984bd17f6463a21ec69706b60ddc71c83c503c24cfc027c4bd17f636aa015c31300c200ac0278727055a4b849ff826906be2fac0de437f803a04dc457422b86be0e941db9223035204d4115430f997634541c441c183ce0d7c2e9404f809e14e4015831300c2070466a824927fe34c2027c02b0626018439382ad25c100ae189802b00c20c3c02781bd029209a629c8d3104ee0922027c35f0ca214e476c81e70fa229d4183837706fe0c2c118908f1e760f44027402b8056018418785390d22194418981c11fd209246988149a826261c4c0402b80c20c3c29c86910ca20c4c0e08fe904920e0428287e307de34c4015813904d20efc0a48523097909a6187852100c20e0429c86510626140434881c11fd209245fb872711760fa41f78d31212a3f4401580bf110a04e424d843d0cfa15741e2852304d110f603083130382140447787270bc2153488292b90b0a0ecc432889111fe221a124c2e5049109de328820304ee45044a680d91e05070632882e306ee369471c820303821872187c43d06be0c4c030830f037a1a441c0864f0e4e1ee433f8fe901960adc1f483ef179a120a187c35f0d2e3b643e88a75060e0ddc187830b046219fc241c3ef0ab2423a21ec31300c2194c2d786910702193c39387b90cb6178406282b705661fd4055808300321a9c4638b3d11222cfa1d0c8cd24a20c7a1c4c1e71aea2582189cc6700c2198c329853b07d24d841f79061194617c479442e98702193c1d6416796d213e45b140618626059c0308537037a322c1748fa51a1e24a2174c31302ce018429b81bd074206f46458d0f0cb624a477987ef02a61cfc1748c8309f2321a174c2e909f232bc9268bd085d333349268bd682cf0184189838902ce1764319852b05d219cc21e84831a1e196a241c6730ca618cc3f787310efa1cf47738fa4887b30b46178bb9186a120c16184f926f10ba66438c8105d2134432d42e9990610f46434167a6c20d741748166874330bc6158c35186219cc6b743138dfe0c4c03083a10d5218fc0de8f51004222822c1c58309f213cc60046a980c20e8437f83130c7e06f432b87ef0e7e194c77981530ede3b9c354476f94762d3419f8b3482cf0fbc1f48919006e12ec0b390d68dff140437f863f15051c8e32983308dff18fc32a87ef0e7e1cc418980610712179437f81e706be194c1178da9025a068c0a98331022a0d8c4dc46ff8c7e0e24280831314763c8c3cd43898ca60e22174c53b05d10c4e18985370dfe1c8c31f86330cae1fbc3f887311f761f042c147238dfe14dc03083a1062618fc32a87f11c6a18cc0de8dfb0b061c8c60084f311411c8e27c88a08dff0c4c31f86ff09923b6c8de46ff80c20e8429b83130c7e19543fb87ab1c6a06f437f8bdf0b8a2f8a37fc63f0ca63b9c6c4453780c20e8429b45839826394460143a18ca6198c2c185ae86270c4c37f8d0d06261bfc1d08bc118b2403c88143a18c7e0c4c37f86550fee1eac2e283a08dff018429bc5e506be194c0f38331022a3b6415582d101ee35d40d2822f12e90c4e31f86570ca60e2424b86631d12343418983a08713198c2d785d9071114ae348914c86271fd43b7843d062631221d0c3a1189d10f63fa86a70fde1dcc3de44079a7e22821c4c503117e140482443279f6228ea189c48b082e14dc12e825b2099071e31f86570fea1a9c4764061838e018420382bb0c660c4c268816d07120c9c64d9378864f13441c4816d11690c4e0e3849706260184203884505760c9c21e8bd719522bc4650821d090e0264787443d899218fc32b87ef0e623eec3914327964e30d42418ed480c3071c21e831300c2125c193852a887b018418981c7087901860e380610625188e32b87ef0e623eec7f08abb0c36228221ec65b238610f2203c313038e101c311852b0dfe1c8e39184d102da0e2445a8bce8e472b445eb8c0309fa18fc35488b5025a19c48de8c128dff194c160821d0662417a295c4970cb61fbc398843d0dfe42942458deb0a5624a237fcad117ae2fe460184fd1f72121c6f54623892e) (ReplayFast.packedGroup 6 0x1a9c29b823f025a46f426484330056045c2418aa28a6f2cac7ae8ad28a2f00ac08b80110906352c24e8b1d0632356c0e9944117410c3e1878c62893b33fc684863d099a1954237c7f70f56171215cc1d305710c3e639880d08de13341874483822e00ac322802b022e120c24e8a910c7a195c45086710d1e193c28087991829127624e802b022e13f428b88b50ce2140454d4517822e00ac525449d8056045c322811700562bcc08b802b116a19c42808b22890700ac008811714d911be631842718e50f8e34783e28867074c21943e38a0a41d48228503191d0eae27d826e863318cc3a987550e9a1df215cc4cd08650aa65748bcb1b3a31d208bc117269e0a161378ec30a022b7a08bc11716a63e3c59f411780560a14604826f09fa045a142c26f09fa2ad2137c6331c5618443079406848b28747c78d0c847f2304307861b1b3d08be25e8bfb2349071e2558d0483832c8458741a584260c620b3c541183505962798b1082af18ac1f140a788fe029a032c26b00c90526338891681a30e046c240938d2e385a008c02b038e004404980d10e4d024e00880930e4e0ab41c081c70c9e0d7c16893ff24c603dc1d6814902ae0e248c341578702193c1af82e31c72424c0ab41498022193c1c0802b038e0d7c04993ff075a1c9c15682d101ee078c5fb8d190576178432993570a0233d40d2812d02d220f409b82a91a3a0b640a4823f20aa3d647c68b728293194c2d5814909924d1432d4149984e358a049c0110056071c393809301a317c40b340938056071c00883810d221fac393802503ba194c2d5801b20ea059a00dc01b0125004601581c702ce071c00886890ca617dc1af869102920b440f18f60802300ac0e3816702ca00ac0e3865300220e0c1be80d10662156401586530b5607046ef802116da22820e0c2b50b5607048e48f5281a30df49b683850712140c1988b0b01a1004634881490d16498c93d850b045e00441c441658056071c0b281678bbe14aa0b2c6910056071c0b2835f0ca614040b3838306fa4db419886870a0e162424e81e30792502c07b81a5107a05bc12285ab038241cc87c907b1839091645f85c1136d07062d581c0847f08fc3398b4c82cf194c01581c70a021a440a4868b0c9a16ac375833121e6377c83992eb183a4b3c5b2816710bd08fe6af826e838f00ac0e382450e4e178411f828505724d3c55c8f8f168a2ce43538848857318cc76182b9183a11bc5a683ab16a511be15c86330906087c307846f17810a16290824484df209c5ae423f848a071c280823f04de0a147c78cdb16822f846c94285838e0914280823f269e09be56f88fb057209bc5aa863d050909be10f8d93178508fe280872704ce17c411f4245838e0914137934f15723e3c59b863f1c5509be761826f057214f410f853684df194c1378b5916962d4c244863f1c460aec1cd426f9d8609bc1be835b0d222ee45e38bc10c7e363424487f71c461eac15d83c50a2e13345e1453d969a3f8c5a5426f843e0ae2122c1c704de09142c185011f1e336c59c8fe3166d09161378245169a2d2c5a98ab50ce62a52122c26f038e14dc10f82450a0234fc29e4583a69e071a29ecadf114114de3198bb917762f045628d8d09fa2572241c8a1057219cc10f8fda850b2b7c76b8b5684df194c137853c838f00ac31984831a96071c39385e10a420a145d88b75172a0eae339846e850b00ac2f08d4b0c660eac29b860f0b061f9444b86a7183a08741428c048a6f00ac3298d4b0bc20eac29b85ab0be22dc445045378056352c499853687572f2461e82c107551486393864f06b636947ce8e38838f00ac2418633038e183c31f8cab16d62bcc5ec92cf058215e20e3ca05038e188c50f41c797922d6c62d8c73186e0b040e34483805618cc29084830ba61c9c28085e1047e173c5ba8abd17422ea42528f988b9f350c94786330b06173c450423f87020b8c11f82668ba700ac24185210ca614f45b886450ba622d45b545d396e2184c2e946458a02350a309c8b5259e225a2e9cafd0a7f22d4644453780562bf429b8b748a7b0d6c1be85010d9e0e6c9318171006200740198d8110310e6e198839a8a4300ac290853d16ea3bdc33988a10c7a2e8229ec5210056120c32986330a7e0e04393850109ca178473a8d430b56160c29e85cf912e184c11c8f99022d160e5f282c10fb114fe01584830a42194c29f85010ab316c4552453f8056194c2d58cd11de214f6499853797ca08746e288a08a430df427282670ca609be198839b24f609ba272c5f11d45120e760850118c631ac31e8ed68867196c187c7f70f56191215cc2451c262282134c6150faa1cc47f0424985820a3a0e0c2b51df105261af8331078103460e080d1061d02ee15c83c480c34da4720402b842e018432885390056194c2418335017609dc124814910a234c20a4c2170cb61fc401580610a7219442418653066a02ec16783ef07d209a484a84330122023c05f80cd0292126c20084e50976148429181a08a43261c4948f070c66278a272d0ed0d7e236205dc2e3070e02ec19044838cc64d842f88d3112f63ca2219d4130956310a1c6c35d1f7d085e10b8c2718ce085c21981bd00c2193c32d81490fde1fc439883ef07d22f342418f510719120e404853d19d50e36319892919ba25cc2c18c250041)))) (q (q (ReplayFast.packedGroup 6 0xb041638a128267171c099825b04ae3a0425f8e3284b739bc25f8e30826704cc12e825b1f350f7e1ef84048b8f171c25f8f9f1da238da30cd05b151d184e50d8a170836288a2f9c9eb13b5152e041807d01f64352287c54b0a1d10c672084308bdf020c07f8fac8ba70aac3f945cf88163a722e3ce8120c517064fd89ff140e34044ea45b9856a3e4c3f9459d8c9e0e041d0421787d6085a2c4cab314490aa631382a88aff11fc36545598c7a381a29ec5a70cd514de16382c3168d146e4f882c313f1145e2f98f6a89d731a44e487f289074fdc634835086d3193c2aa8368848314146f9850305e6090406d44738bb20ea2181c69105d20c0a21cc4eb0a1510ce6d185b88483028c120405180a24a9a174c35f05d110b6255840780b23f221e4cded28110eae353910886ff4ff48844145840a05120e3c53b19d6071c1b5c3ef17990da61f784b507d22d421b2c4fd10050c8e2f88d2e829731dc8e793e5064603540a5433d8afe3c4213ec27d13e20884506432f80620b948294321a302324a18cc7350e5e1c8490a828f1c423cb218ac1551e590c0e393838117ee42443dc8d191dd60efa060c2e306ee030471c42fb8ce619bc53042a98c5618bc19042a387ce0fb448c429f816e1f4c253416596420592142c9d509ee280213ec22320ed070617280310c9e47140684165838205946a0424587f237a211fc51b127e35c2040c0810463153403384cf238e3e3c5184081846201fc0e986530a9a0ccc11f865304520ccc167850d0bca05dc03385b120e6434c040807d1d5609744cf82a304ba0c541ca8fc3253e43a2040c3ed01023f1c8b883e7239a3f44005423f8ca61534785423180fe17940e98231282605a2118c07f0ca609142a68229065e16c46ef90731252307427982cf1e6e47842398b5682d3176c2558f69085a0fb481c81691a4e0a7c3428e5281e3176c295407f8552074c32986910a56360c03f86210a0214141c4407f80fe08fc0e982a90a6e03c432682a903a61a446c1835f24be0c6432d87ef0f622ab2078c35f0d22497c6c183190cb61fbc3e186530d16178423f91671dca12ac096818d06064d7c278407f83a608fc0f182a90d22360c1058daf06be497c118930f074e14ac1c986530632196c3f787b10a0e11c422d80f106fe154c4a584d900fe086413e8710847f074c11f865306be1a447b0423f8552074c1af869124be360c1c28319047e196c3f7873f07060d8c105865306620f2416880a3234606a40a983d1025a04d409b828505f60b6419e8221043e283219ecaed067a3d645a643198ca6399c6cd908d034e343211fc1d305520d7c32d87ef0f621a446c18363286e1fbc51c873f0e62111411f8be6860728ec2228d8917d10aa62a68224850b196c3f787b10aa508fe39e85c71e590896114801083a70a141d585e50632074c112823f0c7e195c7c782a913ae3e3c45a867114350aa63f787b10bb6140421688bf286e265c27d8c1e847f0b6c31f85db0c6a195c7c787ef0f6208fc5678671114210cc347925f159a12943f0853115aa17c474783431d4508fe2ed842d117e50dc56a4225844a074c18c863f0756179414286571fe61fbc39f823f0552311c18184f714b10c0e82788b4855318fc1d58cd7114213dc534423f8c7e195c3f7873f1fe6176c280842d117e08fc623826f09f60294674423f84de13ec0528d0a844b074c18c863f075617942d982850cae3e3c48d87ef0fda1cfc39c823f09062284154822515f60d94181912b014a1f6c352422587561794112828485530eac564423f8c7e195c3f7873f0bb610b445f823f0872029457f423f814a2c0a0e9c3190c7e0eac32b82850bca0aa41b58f0d0c7e195c3fc875b0fda1e343fa86a70fde16cc21d86350efa19c430c8c41121a242c5e28c7f211644b420e836908ca03bc0e992e50f161f3424885ef047e317a1b5c7ef0f62176c280842d117e50dc4cb84fb18e90aa618c863f0756195c3fc875b0fea1a9c14285e515ba21d443982a915c619c428b84f3158a31fc845912d083a0da41b5846501de47aa154c5db0a0210b445f80a505510c6618c8f8f158e101c5ea84f704dd101e7c785010ab10c661d58c2d17720b0c18c8589186619c4203431995b2140429e8c350cea074c18c839c8a7b140469f853c8a6f14dc69f458995b213dc61945838be216722accf3104dd14f656c8937186914de31e863f0a6e2f4a1d5c3ab11a614f41d58f8f0a9a019c4e78bd28a7b34fc75683aa890719c457c43ab8a7a160c2ac8f8f09060eac61045599f1e0a1434885db26e216242168559117e1ed477189148b1310cc13745838a7a0a1451d85db0d224dc41428d3f0cae1fbc3d88559093b2b9424e4559895610b467180311022153a29ec53d1f1e4d3c4f8453d94760a142ed82ff0a02156469f86570a7a1fba2acc5f10c9a389a29ec8fb1a7e228429e84f7014a31b229ec8fb0c6a2b6c56c8ae315d22b8417090588a6f088c7c54517916a2b6224ec6350efa396c47d822317c1120e51d8f8f15ad10ce21984f309ee2b42219cc1309f62b3a187c5db05fd0ae60198170850b0a1408b8219181108fe26791c0822f00ac08b8a890056045c00884831a96127428b863d0cae1fd435388a10ce214dc11f82b91ad508fe0158011022e120c6a5849d061e145c31e86570fea) (ReplayFast.packedGroup 6 0xb347f84587a12a202478b80f9213a161c84c80ff018e031405f8107204a37742d890a10d7a4224823803f248a239235ec56100cd16c640480bf018e03142c39099020e40946ee90890876202478b80f9213a10fc84d8e090bfe428c0aecdad283d041e78b8e7d007603e484e846301fe03740e685b1020e1af437286f70eee1e2415d874b0d5a05742488709087610fc409cff106cf482484d415d810e03e484e846300c603746e3850d0a22461c26d83cf087e426c2778ff102f606b40ea815d0d8a0d9c8a743cf81ba030c20a809d0ef20f3a404c0ff01ba03cc73e880900ea00f43f248098d5a161c07a902501ee422407c909d2132118c03180ff0bfe428c3f0880386c60e547c083bf12a9161e06390a10b0e47323f1d24f1f511a8e26d90488b6303fc235c6b10e950fc62ff90a2807f39f4481803f208d0f3e7b3829387ee426a07fc0ff033b031c96c40ff81f242546bf404d809a067421f909b07ae03fc3f2419d91ca487c82340ff87e206742b0904681f3037408280f9020603fc8448f17204a39f4043803b00ba11ac85187e30d4601d440990471012204448f8c6f103642644018561079e1aec2d8908705920a4c84d84670d8d206e23590a3020a422407f8e7d01f23c5c3f1881301a6247a408c40f2142034c84c47e388d6428c07f80f91e2e040c8128105211220443f143f782ee05ec7f8811b07ed204635786bb1cfa448c8a885cb210e1c140bd84ef1fe11f8e84d87e3101b4bcc84c47e38d5a11ac85180ff1cfa017407c8f17010e040c81281052112119c3f1480983621f823f1cf810fc31a2484b47dba3023ea2235c10521120a6407f8e7d00ba03e478b803b010e040c81280dd25e6426423587e1213e103ca1086ad0fb61b123f0d2f3213211ac0829089053203fc73e805d01f23c5c01d80870206409406e87e10d8e1aec3f18f911007016448f856113320fc23f2c4bb1ecd1f8e0438e7d0076240c7c847e1820640943edc1ad035e1f667f888631f510fc61f884bb087610547b341db9c364062074c6f301d2144c16381da8fa71a343fd47cd8bc244223e0cd51120e1c7a10fc2c1043e47ea259c4b312f200da3dec66721b11e6e7b481bc85bf087415f87d50fba1c74398875b051e3f8417a923d05be1dc23cbc6490cd11e367b28e2904b23dba3b7cdcb068236423aac48b0f2d1ce6132833f26de2082124cfbb043a1cd4390824886330b7410e8fe105820c62226c21d18e10b262269151028e125c96a910705924df2361c585056e4f9235ac1331279180e27790328aeb4ef45064483803e4c8a221ce831d090dde0de827186b6369413882e32696120c1bb85750c9e110a2f4c055044d15d61bb835b05c61b0a29ed26313210eae31983aa87b70d7c7cb43ab8cee3a7c45043398c9214f2174c32b05d1080e625833919de0f6c64e83810c9e080c1d58cd9088611b21d5cb87067233bc1ed8c9d0e4e17845fa8c2507561cd2221c35b06f50f6e5fa82031a422e1c1a1c2c104764b8c7dd4339970e0d0c19c8d23040634845fa82c31d62349434686470bc614d431b816d06fe15d43018c9d0faa1f7417183870e3a1d6c3dc856b07b60e621a1cbf50e720ce65c3834304c60ce431b816d17ea3b841bf908b0faa1f7438e87310eb63eec912856b193a33641c68b0686872fd419c8ee1223e1c943ee908a86730ce468f85d9040634844b6896902da17847b582630bd617a45fa82c30886349434687f306c60e5c3a9867f0e7e0d0c9768cd888870b0c31d865711421a9471187ef0fea1fe438e86a70eb60a2c3f4841d01c2110c35a43db86ba2c1a1bdc2e321260d4a19cc54d00cd01ce03987dc8407080c033425f888a0f6a101c25f0bc2312c1018b870b4e34945fa82699ebe09a4884420398960dec328853904be17e42f8875505c60e1c19c8f3b0b42080ca2d838d101d1d565fa825f0be21ce66918cd9170e1c36160875486f72fd45c3870d0e7234941bd8cef1896087464e8fbb0e6a1c8463882630582097c2fc85f11a461d5466c8c2925b239521bdcbf5170e0b043248c9d04be05b41c98c4b11ae18dc10e8fbb06f61cd439b873119b21c8433b87530be206f42b58b068e732fd412f85e1228e3d7c5c3470d97ea097c2f085a7170e34948a38f5e84bf1ce46928c4b17ea097c7c78d1e84bf312c5fa876f0bb23dac131878d0ca216945c38233043a0b04638825f0e1a1c7a3c6cc4b17ea32743c687ef0e623eec5c3478d8e7234946c68c9c8e2b0884638871f23521eb47f0861f0e291dbe5c3876f19de1c9c3b78cef0f1a019c32686911b161a2c23d837d0cd51e3664e876f19de312c11980670c9a1a443f3868b1a4a0d8c6fe8d8c8edf0b1c1c980670fce34942f28bf500ce14e43268d2318961d5466c82e300ee18c4101857f162d1d5610e8d51255e309203bcfbf070e01da39cc7e700cd001620680048a6f14dc39c474d918a39cc208840b1cdd1ce65bf82c117dd1c467349063081e41a2002c00500e91c1e6fc83588dff282c4fb88e313e501e607380788da70adc938858f0b0a0c2472a45578aae1b4a365c6950049151e8de84bd095e151a360c07f0bc91176047809508b91afe6bc8cc704762eba354c697256d19ae78284008c8b18dc70c4623944a09945314621818a030c1c845c7843209761f5802a84b7)) (q (ReplayFast.packedGroup 6 0x3c5a007c00f00263d9c01f8f17013e00140bf817d204a05647f8403f8002114c9f8400f801e3c5c2298e09002612f2007c00f017a4092007d09f012a004c7b380071cfa45c484c840f0e96003c7f8817d00b600fc002400f89de45a400384ef1cfa427c8b89099081e11dc06f909d000a05dc7bd91671f5212fc231800109de0624294889311de0a44019800f206645bc0db925f068a425a05ec0131ece05fc37e8004813f00040a34097a08e0a0c844809705020a9c00082d0800b004c7b3809f213a03940098f670082425473e8005213649849da4005a12a39f484e80e500263d9c020809722e242643688004813f042c08687d880b7004c7b3817d021a1ab435786e10d76056c0098f6702fa00040da909708ee250445880e8809b105478b404381da4a2a01fc4db22a100ee0098f67039206fc0e28fa9204a3fc40bc8422802712ec84f803b25e6426401f909d0e663c5c021909b00b639f4026801280b700fc05e4043807e427497990990976427c03e8e7d081e00fc84e807d1cfa00ec3998f1725e642643a586b30df21e4425d909f0076010c28684d31f520464927889300b500fe979803e80b73fc43849024807f426425d805b213d00ee01d8f1712d600fa03cc07d1cf900fe000803f00763c5c0cc902503263fc40d680430a1a05dc84e80ef03ae1bec3c586f70d62067c000806d013e01e49669047248e365c06e8b912652249206ec43b08a60764248409f81e6427201dc04302ee14340248e7d01ba409401d909d013e03ce20880f8807700ec7f880dd204a012473e804301e603e625d909e81e7024406f81770a1a00049799099081e1d2c35786b30d761be40eb81b1212e11c43748db901d3421c38290888077037481280491cfa00ec06f804302ee143400087090dee1bd435886bb0e96027421d900b25e635fa06ec04902ee010c0c681df03ce3fc43f185271cfa037c02e8087213a03a406e846308c242648b8909a81d3427473e80df0d721ab49da874b213645c46bf40dd83661b5437086c523e24ecc148836d05ee0cdc1c89096817b01f484e409f81de00ec3a586af0d661aec37c809d276a1c2421d88128087010c406409b8002104401f40438976427c021909d00b7102c101804d897e49547d44043808600044e94043808642641f392e68027103c009404387d612ec84f800100ce103c01fc0831cf9004e9a9874a801317ac851400781060006004815d204a012c07f80f9213a03740098e7d01fa03cc8448f17010e000484f92f32132018c2318007007e01247b381a1008203a404d86b910061b1484b829900b500fe0ae9025002639f40798f170002427c00380fd2112002407f80f9213a037406180c5007e05441a58fa91fe24a5402690a0807f42248129097077e2c02003c17f0fc900060098e7d01e63c5c07e908900120574812804b01fe03e484e80dd0186144c021817702f600fc7f8909b01d22cec230809f066e0d3c00080070602421a021c0131cfa03cc78b800902ba409402580f9213a42fc37d878b017a010c1ea83d72132426c21f8d46817b03e484e815d204a002402590bf0dea1aec28980131cfa03cc78b80fd211203743af809d022610fc1eb909a809706c40d7909702a23ea2021c0f31e2e0024314862f017e010c02090471ece0474025403f82fe02f2013c4bf0849004e0ae902502463ea40d7806d00ba002407c909d01ba4bcc84c8463020e03dc0299089007e1ac436490870426009c046808921363fc40938012804f01b40ae902525e6426408380f7211201740918fa9035e03e484e846300a600fc358819d212e009c02dc689214500fe036800901f2427401f805b04124e8a0cec06d02ba40949799099020e03dc84480f9213a118c02e80ff1f021ab401f86bd00b5048e004812324a1057605f80c7018a377484480c31b823c5c07d8e7d001218a431780ff01f242743a586ad2442080421d843f21360f5c301904b1fe216cc089880702fa3d9c08e8057006e1c2c10990472732421a089c009018a02fc141827f208e421c10480591bf209ca074c0090c5a18a431780c504fe39c4843405b9cfa03fc3a580791e2e03dc492400982263c5c07c909d01ee42241f880f9213a067484c846302263c5c2c3909f001239f407a902501ee422407f805b284201e400187e100ba06c47c080e880b703e484e81131e2e161c84f80f5204a144c07b908901ba1acc37c868900b6425a089c15d017e031c0628113204a377484480091cfa080607f8f55050609fc823908700b20eec2b090a083b3118484d415d817e031c0628113204a377484480f9213a0fc421d80f9213a10fc84d8e0902b9044e0048e7d0076161c84f80ff01f2427428994210d5e1acc35b86bb0df21e2c3848ff1022610ec21f8366822703fc07c909d01ba030c20a809d09223d9c2308292817b0fdc7b3400981f24274004909901fa42242ff90a304024282004c0f31e2e021c07d902501fa42242c3909f01f2427406e8009087610fc84d83d723fa180c26d8ff102f606b405e815b0212044c9288fa8817b118c031851323e61b8405e86f3057a0762004c0f9213a118c07d902501e63c5c2c3909f01fe030c6a387890f0e1d943ba86bb082a3d9c166800907f612fc3ed42cd81e63c5c07d9025082a3d9c06e80c3013a0f3c0bb817b09b6) (q (ReplayFast.packedGroup 6 0x2762031d2d90d41016e51e805b0c6628a450686910e4e2fc43458a2700fe0d8c1708a3700ba28ec9f683eb009901762ec908526621e1458b921a80b728c451e863d145219cc02d805d009a228202ec541275a176c3c285a480b728f45158a0d145228ec2f2826513e60cd416782bf04ee42da025c4fb13b213cc519850d009a20cc506879b02d2012c5148a3b147a016c515805d146e1f9c7a68a3880bb28a450689f304fa0afc8fd405b87b628dc10f89f2809713ec4ec84f3146620cc026816900960f6c39386c1146d012e2798a3309f62764419816907d6012c51b40538c7a28c2025ca310c7a012a026ca2f1f8a13e42808a34809728ac32b87f50d4e1fbc3e18a3b0a6617943278a0d2116178402585bd04c6099403b8a28809728ac51d86570fde1fd435387f90eb628343378e5d21161c74418882d08d216d463f9373083a44b43f485e701ca06c40c191ea80870b1c4f9400fa4f6003a01ec38706a500ee31b807a802f18dc10e837f016a44da009c2cf0452005c01d803d00863e3c00982c305822d3a021c017007600f40218229059e0cd482f82c718122ef2021cc09166900fe32b863d168100f613e803b8a6e08a4167833520be00ce50f8a37043a2812013d06720c6009c7cf4017859e08a444e858900270cd482f400f8d220b446d7838a8013094c3268fec800f1a443ac4005a16644642b7910c80034bcc0039025000a06ec004814f0a46001c81280010b3a07ca004c007204a00140dd8013029e0aa425e4005a132001c81280011f5200ec00484bf213e4a8c0bb80471e2e01f40024009a132003c84d8fa9001200fc00b86d70eea1de426d86dd078e1aec3718f89000e409400081bf007a0d04843804b00861a2484b804d1fe205c4477801d00660d6c40c404d853a0e4c0d99314809705dc026804b1fe101360bb8007204a004c7b38091031e36f478b90890082038c04e404b800e40940df80010682421c0098f6702164c143f0403da132003c84d83cd08ce3ea4004803f07fe005c36b8775084214d43bc86dd078e3e2401d80131ece042c031808d0002371c6e490a3111a17b42b69205208e011434e81fd007a137c7f84043800e40940df8001009900f6031800f213602340098f6702160f34022869d03ee001c81281bf08ce1dd421085b30ef2136c000803d212e06dc021804b009b07c442d8523213a102c84f404b80263d9c02291df0d76001c8128177031e04bc78b821b0141010e1c98371066e42bc6b6403d869a31ea00bc00f213642647d48009079a119c01d80131ece042c031808d0002050c0a0913d05ee3fc484b9205208e011401e84210eee005c0fb81fb2726421a01ec001012236ec0039025001e16cc01e403f80263d9c007909b079a119c003902500021d8c3b3877522fe10840a18141227a16cc17b8ff1212e02446dd803d911a0a549ca834d075e1a1c13d403b9f524264007909b00263d9c73e803d0076010c01f8f88808735fc0039161204900ee73e80091f5242640039025097e427c01d91611afd00ee00390250a4606fc0098f67007a003c84d9099079a119c01d909d01d601d435687610eba45d43bc8043084100ee84c8007204a003c84d91690076136c22c87791e2e11ac3bb40438bc6136c8aa90a2807f1d9c3b5917f0d6e02c463e40098012427421d8007204a000429389d28077001c9999024801310ec007909b000210fc9f88f16800f003c84d800708ce2032003c007007600fc004909c807f01348518007213e00ec408807880770134851804b212e06c4003909f001e426c04680131ece000401f8e7d007a039ca10805d0d66202c37c8341008600ec78b8513011d00fe02690a30096425c000803f00b6014c14b880b2112498c1a0405b80c6203201fc0e1007d014e02690a30096425c0d8800f2136023436286f3007e010e0d880131ece05fc02d804303aa42241c98768809b012c84b81b1001e426c04680131ece0a940268f170082038402d805300f2017602e809a80a7001c84f809700a639f204bc04d1e2e016c0098f6701c2012c84b82a50362003c84d808d25e6426403186c70d764af404b889a809b001c0268009011d026e8ea9420809b012c84b82a5000e427c979909900c60134047c96b213901360d8800f2136023400080ef0a264b948f5878b02ee0374055404b809601e4003909f009a014e207880c809b004c7b3803d0396000402584711b96421ca1086af0d7625ac78b817f0e0a422415593348097001c84f80131ece000484e805b01de144c78b804b1cfa00f420894210d6e014c3c580dd0151012e02d803e8013026c84f4007a5e6001c004805b007e35fa004c0010165001e0098f670002001c73e803d01ce01d435786bb001211c428f849908761164026400980263d9c0038e7d007a039c03a86ad0dc21b54007909b25e642642338063011a016c78b804b1f52042c0d7813f0d8a00240e281cb1fe2425c1b692b48097016c78b8053011e080c9799099001e426c23383cd00263d9c0038e7d007a039c03a86ad0ec20ff43208063099202340008dc71b92072400481ad009606c47f8909702424e5c6dd831d21460f642b4803703ee1a6408781110f1e12a2004c08f001e426c23383cd0ec20ff4031808d00021b1414880db08fe002202dc0131ece05fc002403f808e) (ReplayFast.packedGroup 6 0x25e1f780128103026427e848711f2112c30b877f0f5a153a03dc5b30c6e2a8406f84a51db901ce31b800c80b70fac545404d9546297454484f9112d00c6264869107d600c48a685d9009a04dc02d80690aba20dc4da40698a02385428289cd0711016e348837d037a38448068024809b0d7c2a38093037900c626483eb001a00c48de84bd0946189c315862f095e013403d91fd1176016c428802b238e205c40f8069043215842b1892d0132034479f891b01c1016e5318b1901562a844f78a8b1502055424384e30895013626483eb006246f445d8691106e485c8df85a7212a16e42b0855d21e60ee48e693710cfe23bc1d985c111fe04cc4f2403187de132409c811d023621540188647106e15547be403187de04e408e8031097202b402689b50a023f044b388a6809b0fa4264822d086e09e417d804d0056156c3188fdd0c722282026cab10156037c3118f20801b003451b83eb009a003451b404d80b628f43238073233a0134516849705f228c48e6938b147101d619685b900ed01ce2b08a2f00b628f451684870b4e01d4040836300e628e451689f3106628c48e683f9012d01ce4f98a2b00e6039a04bc1cb07020e0c2dc90ab00fa36c41894081945e016c51e856100ea28b424385a7147227cc3f985e11462190409d87b30fae181c1608a0c80eb169c51c89f3046608ec513807500f30cac2ce407593e6169c51c823b144e08cc5168647106628ac07387d70fba1db43ad918906c628c48e683ef212a0fa41fc9125179a0c4c51a832923ce190a035ceb7070e0b8c11a81251b09014e3489428809b19242d3919d0b4e28c451a83eb145e28b43f385f91c3a28ec324883300d628cc284804b8a7233ac1f783e91a8a409c7798df9041e12cc59d40438b4e1e5a006c04d147a20cc3238097001a03bc02980432086012c074835d0a0204c4281850517fa03142fb82a30ede15242b8404b809a135c51e4043809a28f426b8a2b00ea010c02540758ce201e2025c04d147a18d433b93790eb612041ce81cd21a900360268a3d0d1a191c51a804b277228d451584c900ea05dc0068a2f05f228b42e284f90f4a1e9c3d487b10ee61db435385530896105c79c813c80eb18d45168a3513b228ac72c84c9091622b428e8a0c801b014c0068a39009a28f451a804b0d1a28ac31a925f00ea28a41ae89d91cb207bca2484c9145a473451888ad07f236d203ac053001a28e40268a3d146a012c513868d0c8e28ac33982e1277214c431a8833099228b45188149115a03aa006c04d147a17c4626800d0a16072c3f94053947628ac0268a3d141a0b0c67e934713e5013603a865300a601345178c4d014a28e2029ca330ce2020402984f310be28c2040c653010203ca029ca3500ea014c03c4075947628c44f9863d1cc22832029c0f900ea1fbc02940f98ca603ce0268a2e80eb18d433888330c9e0f8c063877d0d1e176c03a83e7014a10041918a38809b10ec0268a3509f209bc51e404d947a28c4280804d0c7a3b5c51940ef945e28b42808a331f8a19c431a8a2b105627ca073c4870086182204bca2d0a9a20cc04b8a3913e6039c5178a0d058203b451a848b0c121f543d89347147613046958c4d093903b65f884d70136435428282f2812f15340768a0d0c6a03bc51a8097202234ac1ad89d9145213ec3398d350d01025e51a8a3b012e115451484fb037a2762077c54d0a0228c432080ef0bb628ec2f18033085503be51883f91466159c8e6854d1c7e0ea451488ef13b205542d6901a81db039c517405380a6195a074c9d909ee01e2025c8330a1a012c51d80e909f213ec2798a2f01d727640b48a3281d314345158635141a03a407683630fe6178488040e9941a28ac16186710ce628cc5148b8d03de39641678db2809728d431a85b30cde03a407585e10e4e1fcc0258a2b06c615d2076cebd13e503ae51a8a290a6618d40768a2b01d64a947ca87cb0f861d6c3ea87e9141903b6514883305d2276427d8f9501d7099450640e9946a28ec33786350a9a06f44ec84fb0fbe1eb401993c081cf28dc21d80e906b6039c51e807f00223efc39382710432098c2f087291475039e07489f3146e03040738a2681d327cc5168033141a08a407480eb0c8e20cc0768a3509ae46742a585ad0a0a140c1608bf1013619ac06d8711020a4352076ca37145219cc27c917881d710ec1c08bf706561a7c67c8a2d146a08a4019848520dd03a651b843b147a01fc00882191cfe28e49a58a3b0a66014c89d40e786fa1fcc2f080e714721304516887f1475039e2cd9387286d016e02d8a2f13b213f4518863d0ca618cc51684870ab2133c3f787f518224fe435385e11452182415d804314561c9c1cd405b945a28bc07387f50d4e22442f0805a81cf1564518405b945e121c3298609008628ac0738a3b0bc628e4348864d0d160df402d40e788e6343451a846f0cb50396323919c81c7189c31784af02950386526841b148d037e83f8ab081bb01642b240bd9e263c7412c8e0c816f14d421985728167094c9fb8eae8163472c925866481572a2c88889ee81434b3c5a58b3704462daa019c27d0065027e2c49072813b0f9c667409b83d207845f88dd2812f0b4c6c780b6811f48a48a2814c80bb17c45f8864d00b901ee407885480f3140451940778476000203ac4f71f6a))))) (q (q (q (ReplayFast.packedGroup 6 0x52452a83e725e20fac52e8075029611141118fa314c21eec27b9117094e277416d8a5f17fa253c51f414b8bb6020452d81470d1a191c2a680750646297c4a9858b05b628fa0a4ca59209e13d48a584871dba2984a0484190bc2213452e8fa31421020652b807301020bec0a489dd09f600e426586808103051c0a58837099205244ee84fb0072122c0a68a5d0c6a02043408a55209e37bc626842925ce295c1228a5e829b00e4245850d028e387452f91cd07d6295c24b938a8297052c52e814d07d629520a6c1470072122c286843b092e05343338ddb02a1053684a814c82a305244ee81470296297401c850d0876125c24585a714be13ec264868114ae3f2c1fc8de2829b14340a3814b14ba10ec24b8039091603ac2d38a5f0292277434686470cda117c528832b147e3a2411d91cd0885052e31a814913ba13ec01c808114aa05340a58680829b00e40a3904f189a295c8e68a5f09960fe46f386671bb1020601c8635029227740408a108297132c52b414994ae00e4265848b0296297c1fc91cd02922984039850d029a295424b84f91bca1a020a6ca110072132c24581471a56294479c87d70eda104a0a5c14914c200340a38e1d14ba00e450884450faa05320a4c1490296297a0a4c147029229743f385e1028e169c337850d0072122c1f58a55092e13e41e44149942205243d887d5007205362458609058203aa0a5ca57053e00e20a4d34701d5051e531800d0c66295c31e814714ba0524280868f14b2052c32786570fe2394452a814d13ba0f6c508879914a1053653181490a0229643198a570c7a195c3f8904f09ee1f7a0a5c0ad147d052652b814714ba0034531825d0432296c21387ef0e620bbc30d83eb1ade29520a3ca63001a3e3c5084107951a13dc4f2407584fa154c03a8a2101d609f43db8737244a28443ad86930a02041c3f984e50bc2288c4d083f50c26284c6c182ea820f0d8c1be9189142501d6075827d00721a4c29893890f5e1edc3a787371432041c2bb92250bc2283c4178a108073003403380391502171c01c8a8100ea1cdc3fc85a90cad01d601c8a811236290c0a38a7f244a0bbc529861504e229940828a1480c746a43f8894705dd00e60a38a7f02da01d4006863700c6290c0608a5305ba2854033853b0bb203ac9c1821d1fc20b041af88970e6a2784390857909ee31c4539803914ed018e17b800d028e29fc0758a15068608747dd82c114fa1cd4390828704c6019c2ec851700c501d60a4814714fe019c70e8a7d05ee01d40754149801a29940a38a7f148628540a480670a763874075814b14a63094630873506c61a9c3e687f2829719ec325835d070e327c75b806b101e02ca0a4c14714fe019c3468ed2828f051c521814901d6285488487d50e623eec0064147828e05260a48066828f03ac50a82c1028e05b488487d50e3a1cc43e18067029629f42d3859514ca0b3c6eb9101001a08747f082df051e187c220414b942a03ac88487dd0eb61f543e1871d028e05b41698d5d14a6098c06082e314ca31741b18351001a0d7431b89e10ad644020a4c1470bc2178c3f38a7c828f2a040b6868300ce051c2d98a81108e052453b84f309ea29e4539868f07b639347e68a650bca090450a8a531e9a29f20a4c50114f213e41f58a72828f2a044f0800d00ce12540b681438b8e0eaa052c16b0149050602b81ff02723c042aa811e827f38540f3896b244503ae09d80eb13fa13e427a8a030a022802075c13d0c8e1a3409d800d0266281441280eb09ae140414285050a06360c4f8803317fa27dc06282dd0ede39b4964852f0a6228249d685f1140d03ae09e86470d1a04ec0068133140a209450184fb09e6275450087d313ee27c4019816905ba28242998f150e821f14075413d941600340998a050066302209dc133140a00340198e8c8267012c09d8a0b0c6627fc4fd8c510ab21fc4280868f140219c472889fd02663f341428928826704ec50589fb18a227fc31e81328277003431b813b140e012c2808a0107d627f427a89ff094a19c44fd848709c2282429d85d9281210f476e413b81ca012e4ff813b0c8e27ec501848b001a18dc41283dd1402142409e8e1d07d6169c283804a827b04fc4fd8a030916003431b83dd140204f44128a07239a0fe414f8a0902d227f424b8140827f04ec50189d513fe27ec245813d001a18dc1f589fd092e04fc5048e1d1f96281c1fc81419bca40b209fc9fb1406122c006863709f604f433791f8827b27ec50184cb13fd04ee82a8a0b001a280c12e821907d63cac4fe41339416171c37f413180664892097c3bd03b504ae312824e824f37e409541258c5e0d5a091c3b1165104863129022814f079c05340658a020192089c4c50ea104461388cf281cb169c072410f86ba0d42086c35f2705041e3208962820b195c3f787f50e3a1a9c05ad11f016a422a02ec5f10c9a001c02e40ff885a097207ec35f0d221fac1e281bf171503e607c822305860a3c31b80fd05ea05fc0c292e881fb1cdc39886770ea6060c20e40f9844618dc38f87250e4246a43ab82f505de107430d81810ced03ce0c485450afd03be1ad837d0c9a1a2c2f8870305c6429c1a940eb8e021e5419d40e984b6146a073c261244903867bb86671f09034611088a90cb102b6705825c814b12ac27884511de5) (ReplayFast.packedGroup 6 0x6ae0449215249a0df44a8418d810e022c9b3898b1041048e46488f5024a11cc4e3808b0e2a247208ac91d024a29d415d8087011604544a885bb0e861c8414588f4822b049408a8a7506be063449c864f071a0b8c01e8271041a048a0c6c1251ec604520a0c5bb123904960928141031a26b404681ab224e266a0d5c141024a063434889ad09e60a2448e879f0e8e16ec9b88950833b3eec464418d8112215c2798289031a213c921879f0e8e16ec71f883e831b00c4264808d12121d54482418592ee16ea092c9bf0112022c00681850182296c4bf812511cd061649888b9001a021c12488e6828321740c2891d028225442dd87430e421e040c6889511ea06660468087011620844e3834707d6263a0c6c91d028225442dd87430e42021c045818d138e208447a418d86be1a441ed867f131e13e414441418d220d6c1be84ed028222540b58911098e0d5434585cb0d9d050627d8140830b00344148185031a13ec1448199033a1a44255937112421c9c373832b0b3a07040cfc5851391067641481850332191c042808701160cdc2dd87430e42208443088390b2a0cac0e383028333063427d82891f0620fc2dd874123523eec411418d810e063443e80c110f20924436418d8b760b743a091a91fc221b20c2c8290d220214044808706be0ba433f828909f2212c1ed87d3202201cc43088390e72219a0a0c2890cfd049610e88b8821b194c00940ed9cf237e2068c00d0e7a01ca04ec3d51e01026e3a6844304ae096449e85cf0625024e40c82b906a9020e2e888a30ba901f6177800c80d300dc875813880cb0774012403180d21a5441b8031009b15748a64031a37e00c403e92d5012500c690b806900fa1a5404d8043116e0dcc8df9217006201f4032809b0d2a01a4021804d0e5a20dc32f88b7187e441c1af809d0c5e2fec6fa83d51f6a425404180eb011e1ad416b9313074a340a04ecf7d07b23c940d4404d813601f434a804300ca013204dc837021a01a2026c033001a01cc201804c810701a41af86950452158c33f4069a42e019403484ab230e020c1d293170fe5020e03486950c4e19a4256926f0105024e2dc8bf10499020e01891bf21e601f40758695212a4bc435a85b900862fc496a824c80d312f403e86950c8e0504334404f901e013a032c069242e425401891bf1e3e03ac34a8065076e0ecc9c18083008647342dc86b5195a497403a8ece810746fc03e921700ca01a434a822f0c4e19a41d383b3030a026c2d640658d2a14b4281807d0936031401891bf1e3e425403492d9201a03ac032804304a61ad4656925d01a23b3a032c6950a0601f490b8031237e3c7c84a806925b24034075822f0452189c2558c790d6a19a42dc83bd00ca15143f985df073d01a6049813703ce01f434a900d0e1e01a203ec00d07d6027409292f300fa031c249808300661d3401c407d831a01f49798031237e485c04e90f3024a03ac22b8e3f0772137435a80ed0b710636979809d024a46fc34a9217006243cc075852d1aca0e9c1db81e925761ad443d82b70fe504961f58228823b191c1ef409d87d606340cc8805006600e4241811d282612ac04e411da42e00e424191bf024a137425c809da42e425401891bf245203ac34a809d023a06743a6845707721ad412680c524a506768e6864922fa19a2092c4830d2a0d6c92f9041024a2fec6484199a12a0f9c1f58229033238fc01c803302ba4bc43a6419987d600c48de818d00e600cc91287350e5e1ed48d8855313d22a8c7998a9a831b1a541af87fb031a0dbc22d914c831b063409686950ff60d7c95b8d2b01d600cc6cc873500e61ed42a98a1f0e1a2aa20c6c12d0d2a0d7c95b8d2b01d646fc96782f50e6a1ed452593c11499060e1af8695256d00c607591bf001a00c41108a4505b62072018c0310d2a192433485a71521040e29391e481a315842d640758abe16b2018c00d01a246fc52280751b521cd43da8a93047638bc54885b9242e00c47b690b50cbe0fac0a04075952646fc522823b01a227940969095239a0634081873303063c6c0bf817d20523fdc0dc8074830744a434d86eb19f62862081c0d1040627940969095237a2a4c8df8a450476040c0c69169030506368df82030b72110a0c1c20313ca42540c6873303050636101812d212a46fc329939700ea035406b81ab04a63eac63e86df0f264cbc26a4183825a37fc6fb4103a37a0314061825308861ccc0818e01226212f2068c837030646fc54985a7001a29140688a90830b34e426e4183906e159c086c5ad0aba04320bdc14300ed057622b849682870ad437583c0820f2904337815d020e00e462b8143001905b61d58a3a82bb09bc083cc270a0208c408383eb13e9041e08384f5103d041e08382391d5a2a7a083cc27020e057454d82390cae1fd435387ef0e3a207c12e82190ac60ea48e38a6922164194896415d87d6019c2678d54820f05b42a68107099e019a083c15d020d05b60ae816d02f62c6c58e84f507d62c320bdc4fd09ee34ec1f58d5482db057426784b707d6019a0aec501184d056e2e485fc82b30ab42e94151918e03aa0a6cb3f05862de20a5c29b0d6a18620a4cbd900fe2f72040c37d1e5e014c34580c5014e07b203ad33f097901ce03980390102296c2808a59209e051c346884109ae295c252800d0a0a)) (q (ReplayFast.packedGroup 6 0x5a05cc05f154227bc27b808b8ce200342278a0a80bf022c02f80af87d62aaa045c501154e003431b8a8b09f202bc558866f0cee1cdc280808b001902be057814700be2aac512853b0a0221ac1f782c307d237e467584d91d9202bc0a385010726003432784c7149e407c4d340af80be2aac2808aa7001a02bc09683eb151613e46c340af8a023b9202fc05f1516140455384f9001a153425580af09b212f40968d870e5a051a057c50109b227bc02f8a8b0a022a9c27c800d237a04b437880ab0315017e280800d00be01cc33982dd015e325c77240af8a0240c4006805f00e621ac5128169034e2ac202fc50100be1e6c818405f8a021364255854d10d60f9c5fd805f1d4902a610e8a0a81172a2c55384f915622a5c26c807b095646f47798bfb025a046c09c816b01a1021e2d18adf064d005633e845b0649000e006800301521fbc32b80af002a036c30a80870116171c05c4015802a0b0c05740db815e000c05487ef0cae18f44ca8f8f121102be00180a90fde195c31e88de81531c7400a808701164dcc41440a585c60e344078358811b14e432780d90bf6092c49740898cde1df200ac003002a022431f863d1255022600180890cad00560018089002a02949a586570c76182a044c015011a000c03f87ef0f861cfc044808b015235749bb860b0bc202bc49a88eb067e1a443268759128902be00185c70e621c7406d80af119d036e043808b051902a6001807f0fde1c74043808b0152270c47885c7051902a6001807f015223ac467825d0fde1cc410c80af9c8e232a054c00300fe1fbc38e808701160a2c14682c1043222f402e8c66811b00543f7871d010e022c05480af113e023446540af8fde1cfc2dd87f50d4e02bc39385e1114a442446840af84e21c9c2f088c3221223c2054c7c320f24dda00ac90111aa021c04580a90fde1c7400a828c8153000c32b863d12b10296083865a800704540018842811b0b0414540039052208c001821d0019000e001800d0c6e0b0c043808b26e61c843ab839d0e3e46a405c82f50c3606040524003822a000c440887101120234043808b26e61c6c8d880a9111613a444440a98a02000c08a8881111e21c4043808b11064dcc39287dd1e71021631a86768007000c054871b236202bc4d69215028225441ae88f5010a04544b280db09ea263c3478e4d1b06271a06dc67101120234052860d09cd02be28080848153000c47a811513822592042c00311ea000c48e8003137e02144d684f30ce204544b28637014b021c04587c6810b000c044808b123a02144a8897f043a2322042c003010a2e3449c40858006247400188f5000604544b28087011606740928734800704540528003010a1a343e980af133a1e0c05440af80061f4c34680af09e602a2057c98509ea02a61448fb4810b000c0b581bd09620d7404286470d1a19fc2e180ed19d5005610e88aa800702bc0018089011605bc3a4801501523f6407a8983031102a604580891ffa022404582cf1ff20e5446a82c111550056044808b015e000c0b78749015200548018689200a072c23b8647010a142c0ab83e50146036c15585ff1ff1055e0ab8089011618c40c283071ff506160458089200a4da418d8fef0e2e182c854856f1ffd02a600180af02de1a240ab808b011240140e5874908ee191c042850b207210bc0c285d10c6219f473c80a9179a18820c2c089011615042a4860b21523ffc2b78c691fdd05be23b868d0c8e3fa42e587f3039610e439540af82de000e346864702ee02bc001808d011606140cc81ab032e064c0c781c30cfe0a241e883210e5625ac7d98f71031a40aa0d5c199030a1a343238089011a022c8008fe923421cac158801f035608542ed80a90956461a0d5c6890333061434686470112023404587f30332400480a87851fd2259c8a188011fea081c18285251fd63f7c8048257072a22aa0ccc7f3030a1a340bb80af0006023404581970326063c0e2867f0512450c7b8902b064225ac7d9818da18e14443d041858d1a191c046808701163c841a48fe9030a1fcc41e91431002394a0c2c647010e02340458f2106920a5439540b78c6e4632052c115001a135c0cc8d97051206146cb8693010e022c0d5818d256e176402180a50c1602dc4ab898d26e6262c6ae40b7811613d44b7899313520fe432085e3016d06360c6895f132a06b421d84f50e5a268a0d6c69301120234043808b1312497c9b980a50e36268c8d884e8831b1a4c043808b0a9a06344108d830e3e1cb48d481ad131a392c6ca8926835b021c04588210e3e1eb427a890f116506ae0d688eb1b06236c39681aa835b4adc2ec88db014a06ae27a88e0830b135c0c281ab1276270439287210fba1d5c34982c3083a07342df419986ba06620c2c089011a237c46885bb030a1d14096879d26fa13a447041ab8112021c04585bb12fe1d0c10e872126e622aa0ccc0870116210c414883f0b761d0c092c72126e5045609281150247135c0184115822a225447a812313a204940d5808905fe24744a88199249906ae09189d1022a225409286970cfa247414484fd131e4adc47a818d138d048e48e8115112a23d40d5812306b625442dd81998e861c843c0819883570a242ed84fd131d048e8a98124822b045447a812313a2232448e8087011608740d5871b0519) (q (ReplayFast.packedGroup 6 0x113202fc35b08e629d40f3901725fa17a202dc01d06ee1482029c647065e13ac1d0404fa21643945f64029819e0042010c64f0c8e0cc2008c6470c9e0cc401086910c9a193c0a183c307820404323867f05a249ec2ee82ad0052158c008402987d22abc204855d180d008601086910c9a193c0a183c30c8e16ac95492ea80430084280864d0c9e191c31c862900523d3c027807f1b9e30dc64480a111c5013e5578cd316de30e44d98c8c80530084348864d0c9e050c00083c30c8e00a46698b6f187208842d5822920e500a628081cd0c9e193403f8029196e3c2425040218d22193432781430786191c01092a9009e16ac975802300fe292a027c0210c8e008c3488021256e0f04326864f078607840f38101028600449e69297002e0404326862505a249ec8e582ad059610d4204810722d2148c4be40299afa2ec411d8cc88043191c010805b16be193c5b7869107860f043268143169218e40e68029009e000435f805f1c962ed425292b700a62e6c561818702aa459c342847702a62ddc42686ce80bf191c5af864f16de0b6c25286710c4a1cbc39b8e7b083e14d45da8bb70bb225c202dc64d0c9e191c3488143000200841e181cd0c7200a4027823b18722f7410e805b0452459c342847b1d41016e32380210c9e1a441e183c10c9a050c5ee8639039a00a400086bf094a4adc658805315ea02640c391670d0a11dc0a98155109a1b3c646405383ba49ec28540218d220f0c0e6864d0c9e050c31c86470052013c000807f004208ec0298bf30942330495b8fa480a71a441e181cd0c9a193c0a186390c8e00a40278021000208ec03f8cbf001a2f5c6648671043a4adc7d283aa8043193c03f86390c9a191c34883c3039a00a40298b69001a1a441e1864d0c9e18e40e68647005201fc0298bb1174e19c431992b704ba008410c89ca80a72fcc2508ba9256e0082027c6470c9e19345578053001a013c5d98bf31755014e6658bf31985013e3268647155e18e402789ab183d013e5f984cd1c6a305a014c1430052013c5578ba3181a319465c821d1235013e3388001009e18cc0298b9f09e648b2029c67104762f4c65a8c31043a13cc1d5404f997a01dc5d240299aae32cc03b8b9c803b193c34b835b04e20b8c1cc8bea802f05cc0b8801d0125002e0118aa7001a18dc0058ab1002e2a2c27c866f0cee1cdc01484ab00a6106427884d9237a013c096920f01a1014e0118aa7002e2a2c0058ab10cde003431b88e88053002c5588023154e005c54584f9001a01ec54b401787d6005c5388a250d22008c0058ab1155600a43fd8073043e282a014caab00460034512800b156240c474840238052008c055800b0a02037c54589ef09fa2ac4337800d0072121c05b844680531404005802301be09b400b8a7103ce0d7c5458039200e1dec8d8802902a6068c25d813e8053002c0118aa1151600a4558402380162ac4006805b144a017c555802300a5017e00b8a7100b60d7c354405b80162ac400683eb1556016c03981a71449016e0058ab107d62aac2998a970072005c53885890aa21ebc3a784a705d62aba029c1a700e500a6a078a96801700a44f7800b1556014c27e805a80a7002c5558029001a014c03986730c6e0fac01c8a8b0156248a014c00b1556005c538802907b62a2a014c01714e2002c5558473154e003402980730ce6176431b8029091223a4224940880a7002c555801714e200341388a4f144a0174054400b802e29c4006854d0d22017c0458a4f0016051c1ad85891d6a1bb438f925f0a9a1624512801714e20df41ad89ef001a2a2c05584fd1c7a391413182bb06aa2524029400b8116293c02f89ef002e29c434880af0be21934345836300160214545400b815e193400b8a710d2217c4345836300be27bc0068167189a002c1318aa108324bb427b81550ddd021600684fd010a2a9c2808aa111322a5a042c4fd0ce618dc24485191b0e02140bc874721f902be006808b149e0b6c057408b802e29c4006934b04e22abc03982dd2872282a02fc01714e2003402f807305ba022c9a580af955e50e409e408b801a293c512808b01532abc1a18a0a8117289402f8073002e29c4348886b0a8217c4326868b06c6022c6d7857f08ee1512045c00d03c60c6409e405f802e29c4348854d001a0df41388a4f05b61624a0b88f7155d00a600b8a7109fa13e44f783a9154d005e00b8ab100be2a84338800d00522aac0458a250b120b0c07c87c113de008c0a3408b802e2ac402f8aa10ce2003431b8a8b04da1ffc8d887cf152d00a600b8ab1001a289401480730e1a282a014ca250586017c5508671001a0e4c31b808b151602a40578677205e191489b875b0e4a1cdc1b18263083a0a3c177817f005102be02f8aa109e613dc553816113dd02a6054800c8117289400680a9001a0e4c31b805f154219c427a902f06c619dc3928e5123520b0c177911f0af2022a00bc05f002e003431b826d154219c4545877d0faa04f416393431501022e131802993de0b640874017802e022c1b18073001a0b7402f8aa1144a0fac55585890b16225c55784f309ca00a2045c073001a289416183970ea61cc491283eb0b11005e05780170bb60d7402f8aa1011613cc95c8aa68117017c0458aa0802f017c55089ef09ee19c4006839301722aac512813b113a) (ReplayFast.packedGroup 6 0x17640088aaf1a3616bc3318145239a00142fa853b0bb2037433186910162089c8a684831dc90076008800a802f07840f484c30a0217643488f750d160fa40904011804a007400b8011005600a402a80510bb214ec4968e0900c245cc5438da080a3005c0158051020e005c00880291ea2015401582190d22016c03d8f1880b72b7c7078aea80ab005c02e838117ee00ac00e80110d2201543dc83ef01610156393838101960adc8e58cad184601645e640518ac614aa014c01d08da016c391401d8052014400b802500560074008835f00be01542828dcd05ae1a1c53a4029802e009401591cb002e0094015801d0c9e1934314801100b201f403f8da10a0a05cc0a781070056016472782190c4a194c043812d1af6019c2b18205066200a203fc017004a00ac0088cc50bb2048203ed24b1851014600b80250056158c0284067841605cc6bd803680a3007432781e1002e009401581e700a2193431280110ca632b434d833102e200a60008653066216bc06e90131e6a04e47bc817d0be604ca012c3eb002d007600b864d003a004463391cb004a1e8c1f58da0804b005c00e864d0c521a441ad837d10aa319c656853d005100760838639003a3c64327864d002219c43378c5325b6415c6bb834317590076326801700221a4410b83eb0ac645340b24017844a007403f802500ce00449478017025a01f200bc025002e0d7c033852b037a194c22d84d906dd01f608389291e7a20547a04067802e0d7c348925f0449019623f868a804b005c3e88011044a0094032838306fa0e240518dd280cb194c00b801d1d8d0096348838524c6019200ec01706be0044348864f17ee0e0439380250fa2079c53a801d00ce08941af9263001e36fc051923f02bd009639383810c9e005c00886910a5601f41bb914312861c9c1c0835f0d223f9401292631dd203dc115407d802e0e04327835f00221a444a183c280cf0ab405d401780fa02a4052807f19a2019c00886330cae1fd43f887bf019e005c5988b23163a129c7288b33061e2c4a00bc0a9019e01f4052807f19a2195c3f7837d06b61c740088633044a0c3c94785050d9e1df400b84f704c62ea4635844d1829033e00880a500fe01f466880df0cad02a632984d9014a01fc6e791e901b502968f48653014a33c44da82290066420a052c07d04ce039203ec07d007e1fbc39880110222194c052407d80fa2fc400880cf0be203b41ad837d0ffa141405440ed802201fc06785f1251e178407680ef01ea03c429f40f5916a2932078c63304ca3e5430881071e3103be32988b5029103b6008807f1eae18fc083865501bf037c3f740cf80fe19348f480110d221a2c1b1837d181e3bd40788233020e03b47ab86550fde1fb453d80ce81db041c73a8ef51e3101f600880ed00fe03bc1be8e751a2601f403340f18b062a92077c69100ce1934076807f0022344c34585f1251e01f2076d1e900ce0044329869107021c9c9a580ed01de23bc07a85970c3a06946a680f081eb00448f480ef26960e045f880f481df1a4407740f580ce353432988ef047e03c626c89c500e503b65fb80112305037e03989e90c663a6c54d40cf8c6631ac5738e9b187901f649484d11e85004606780df00221404076807f001a3bd40338dcf0caa1fbc39880f10e76296c7248c1d00f903c67848ced1c1d03b600880cf01cb194c072803e81bf194c06780df020e004432d80e58fde1cc405240df81e2033c112403d8bbe4532008c37d10de13b41ad86530d22004406f868b06620b8c1bd858f0079037e00883ac80f718cc30886390c7a18fc69f816d190a01ec5e940db8ca62c12067c25d00b21a4406791bd0ac6453499240cf8ca60de205cc0310cba10b2052c00d0262051a02ec0b904ba0fac02e408d99b602aa02ec5390ca20b8c318805d070e02343e480a48173003401f87ef0e62097410c92250ca6051a02ec5f10bb214e4171831f1e7500fe32b865b0c7218f431d8107007e01746328c63019e02e202ec6570cb6041c31c8653017201749a58013019f1394281850107d617c44268113062e10c202ec65b020e00fc32b8d610c7618f412e805d181902e6613865a807f153401f86570c7a196c083863b18ca4d2c086403fa69e3e3c01f40b786ea0f1c050405d8432018c3eb871f0ca6176429d8071016a02e405b924b01ba16bc02e85f116fa4ae41e98ea28173193c21683eb1f8101c613480630bc21c7c03840b7816e4d8401c84d10916196c3fb87ab017219d428a40b98916134432d87f50d4e18042f08727015e0b0c8818e6512522adc27c84f3029a05a402740b78c9e00e4268848b015e196c88182c30fea1a9c30085e10e4e2e04337892909e603fc02740af89a2462a055c3ab0c1e186c90940a982e23a5c00b4003800647b2050c0030d9901de001921880e301dc7b5406f81262a6c07281231e4e00e48e6847d14d22a3454e83f9059e00e450082c7001a18dc42c85050a1a1a3432380a121b63744264864307d617bc7db8a851d320d94157806f00e21e841f783e90aaa3dcc5e68f7c81431ef486d40999d72199c75d405386560e040294093801a286c0498a690586111412f87531c59024e01884d71532024c1608a00812700e42458609088a1f52045c6e7269616b2042c031289101ee16e8d4880bf0df402f407784c6)))) (q (q (ReplayFast.packedGroup 6 0x5e015801704ba193c008865300ba0cd40718406808300a468b403f80b24b5a01ec663118e4cac3dc401f89ae021497985050c86012c01f80410fe6485c41b85050062191c0f580bf007a0c242c289c90da60f649fb801f101e1c1c1b08475257100f690b80410fe621a429380eb212a00f4026c09b007100fe07580410fe6485c41b90950a0a00f402581cd10d2079401f86b50062299c3f985e11712286201fc7f32482161401f404b81d601043f98837212a00f401885010c8e1a4c296876922a200e400680e90e2200cc10e80430aaa286435a82b70aba4fdc2ea87b88083485c18592c306c600f40188039212a0b3c075809b0d6a120453392ab143100fe2758247135d00f6937883680770f64780402598522fc413a401d804a487c008802b07d2009402c801d0056005c2ec803f02c600ac012803b002e14ec2ec801d0082194c199803d26c217642b082071b4e012c0a781272571012e01c80d722723f52020c03f264e009200ec03b007e009410c8041172e0072020c02b0072134400680ad149100760128219003900fe0158017007600943298039007e11cc24b8561243e0cc45ed91711f8d00fe015801700760094329803f092e0ccc01c83e90ac20104103921f17b63dac7e38479080101061f78226807f00ac00b803b004a0fa41f78227005600942ec853b040e00f6280808280770fac015402584ba00aa011cd110415007638c800c8033008c534801d0032024c54d4019803a00c40758025007a00fc54c84f9007212140068a470876006424b86671bde00ec50d4019803a1a5400c835f004a014419c8a9c807f048c00e403d803a00c426b801d0d2a006401e87fb150900f6542801d0032060c695801d012631ac6728ba91ae61c3460a4025803a006401e86950dce01340128a9a807b29a4011c023001900a61f4836a804b024c00e40238726007450d809300462a6c52394490586009454f8e1d153a0d0c0754025803a286c00c85b30d56012c0394023804604cc5d44023804600e410e82c300322a6479c87d50e3a1cc41438c2504c60e34039402380de007600e8013001a008c00e80250072013c00c800b003a179401f87ef0e62489401e87f50d4e18cc0bb86091d6202bc243848f00521cc438e828f01120bd402084fe807b002c00e85e5007e1fe43ad87ef0e3a00646838c1919ce3d1488f835d05c64e42012c5c70015008e0058023007a00945b380ad16ad00960058023003a009464a8d8d0fde1cc400e8c411f762fb2012c00b007a008c12e821900a618fc48d802480a7002c12e82191866018c38f87d7016a2f5201ec01d0025008e50d800b003a008c00e80130016310401e8b7a8047004c01f87f50d4e1fbc38e80b50432014a00cc01900b601bc01140198032074c01f87ef0ca6003402a813c803300344f38a9b003218cc02f81170432018401f87ef0ff21fc4398875b05ea0bbc30d8243011a02ac7d08cf680c3017c08b8219015a329c055405f80b6006402f83611c99017e11c8019066e29a44298a1b0586195c0568e230b9a1a943fc8465054a1d6c1ce81d1039e02da02dc05b003229a202dca9913ce00e4245805b046e0b1c1618b4280b7122c265845f1739006600c801c80ab0884765405380ba23f200cc0550656167400c805280ab007401884d7153200c401c84c9001a279c52384fb0276122c28a87a50e623eec50d40518ace05ea025c4d7037900f610e8070806b41ac99e8e7680570044086402980ba305a012c1051789005e00885e4800b191c00b8031018211b429183b706fa1fcc13581bf000a3bfc05384ed1fa64b64004869106b6191c018867f08da199c04094150bbd005e95d8029232e00c400b80250a46191c0028691026600d4105802b00ea00f47ba87b8807b06fc32380c501b250b472b403597ee1c9c9ba83028057191c2dc820b0322240a014c0250062148c00b81bf074e0edc19586670b7200a446381328053191c216919e804b005c002864700624b5488384b500a60f8200dc0eb05f23a9c867401797e2005c00c824d00361f9c96a401b97e2005c00c824d006a002441e8031000a148c0df85f9106a142a00cc6e70b0a1c9a00bc079006206fc323800500361fcc92080251716064407e80170cce191c33585a1282a006200bc1bf004a2e2c3238031000a1a4419c88f3002d009677e8030803700c429183a700361a4419c81bf000a00f40f6401b8d220e9c19c80310d12191c00280c703c619ac70280198a86005e2919187106a441c7de40058d2200143268bf10a824d2c2f8868b06fa005c063801d003219ac70240198a8a382400440178c9a1a442f8868b074e0e8c1be8f4b0a822fc40798e56800b001400b801900360044114809e8037005c00285aa8033005c00285ab002e00643938330803317d408181bf076e0014114801b003207a483a40198bee17d400b81bf1b8200141db80110036162483a8f13210203ec0f18b9b03ea231c9fb8018802f001434880310c8e06fc00b80c106fa3a2c23685b90d16064483a866701f600a200bc005011600940df8647006200141058f93032241d407d80170cce00a61148150802f001400b4025800a1fcc1d380178b5a465a002c017000a4d8432381910bb24254348867f1eea0ecc8cb80531286094405c89030095001600b84970a76) (ReplayFast.packedGroup 6 0x1b0c188805324be19fc16a85d9004d00260008045061a072400340058002006484a80eb003612d49798005001100660008045096a16640208d17019201c41838006802b007c044809123b60682008c00106163afc02a4009802e231a003c01f008e0192002c00106161b4c02a4003804600060038001001200fc1b4803f003e00040228009096a0054389800310c600ec0088043005e0012001c009096a007c01080d708ee006402c80028043007c01083e7000900860048001096a00fc00a8713003e12ec021803700ea3bb42c980190116000e01080028087007c1f68004807f01ec004403b800e0004095833d0001000e00b8229183a4cdc82f4001a12a00ec0018085000a0f9c20280eb11ba000201dc03f00760204004909501d612d42cc8017120500ee004803f011a161425a92ad00a9001624b82f90009000e00180088043013c0024011825246e2005c011000a0084023800b00fe012c25c803b0bc215ec16c86010faa1cc4178800c80770014008800b0046008400f804700fe012c25c91bb0e26015c021803b07ce017c02489bd00d200f202fc57d25b20334651404980fe001400880490042002c011801f008e010c01d83e709721c4c02b8079137a150402f8069826a1b6c034867d08b900ee01d809d0c5a0c244de400b80220014010801f008e01fc025800b0b5901e672f80792079002e02584b90046015c2ae855507d219fc3189231032a0b945e683071be200649b0800a80ff12ec00840678ac246d2000c00100fd002e033800a80bf000402f409182b2002a034c00100d1010e021800a811f0474005408d80024c2c005406b80d6002a045c2c900150226000850e810f000412d40858b72002a00ec01d0015020e70f800a80f73bf40054077800221da037d2410015018e41b800a80b7254c00540558fe6002a029c00106c1012e334800a808f1a3400540458c96002a01fc649001500f600081ee807300044ef4035800229aa018c5a70015008e000832c8037199c005401780020b3a008c00b1f0e03849798f7f00a24254712400f8002299a004d2170015001e8cb800a800b00040748a6e8007135c0054001801600140188001212a199c330832b097612d400181230d2a2fc400484071a8a1d449798e550b3e3d6c2fc80070022008c1d883b722ee498c1dc800f00de03ac2ef80f70b26005c21d8451017a01ec0848770802342540a84005801600c400090950cce198419584b502461a540088407000a27b40a84005801600c425a80010cc2101c34a832b002242543338151001600c425a80010cc21a541958011212a199c15d83b902b203ac94d803d001600c40008667239a08a401980348003000400188bb07d61ccc0238005003616b2000c0010037002c029883a8003002c00081231a5200562d68229006641ca000c00b006212d484a80050cba014c2d6855507d20fbc31880011dfa2f32000c00b0062425400280530b5a0fac32e84b502463ebc00d800b00624254002865d096a014c7d780010b5a155431884751c7e12ec0019263076a2cec77d85f301d50016005883b239a016a001c00b06be4e0c0058031097612d41af81230d2a021437380870cc2000c0028539256e17646a2806321ae06f431891c50b220bb2002c00b000600c41af8087097626ec00283730029001600580030062021c33080850dce12ec25a835f220e4b542ef854121ae18c472a82ed22e20f547e8834f0bad000e005812302ba002c01f835f0d2a00e41e28003256e0012001c00b0072000c01880870cc212d404286e71f5e00fc2cc905101d500fe0058087006212ec1af83b7010500e60058031010e198425a80850dce3ebc1af8fa7074a0e9c00a80eb118e158c01f4003801600c40438661096a021437391cd06be3e9c04784bb0246132434a8003256e1764920868b000a346436540039c763ebc044804b27d63a1c7148e4305fa3b14759819b0216311423181b7054239dc02a8077008a07e401c8002809738ec0448e871c52390c17e8ec51d663a4c0858c4508c606dc1508055014201dc8ee804b0589022604c800a810f002c042883b239a0d7c0918fa702ba016e02d90ee810b002c0298474810706a400a83ca8103002c32485a71a8901fe87789251ad2016a013c00b00620b3c07480331cd240840138e1e80fb002c01882cf01d6002c01881ef0295007e00f800a80e30244038407ba1ea0062032c0650b25014e2d386490062048c333909500a630ec4f6822922c20efc02c801300fe01ea029d2f30062169c0918667212a08a403e808100a639aa040c04f183901f6114807c80ff16dc2c6407d806641ba03dc90301d501e6028903680b7016c75540758c9e2d42038c0950031014e029906c806b00d4840805320f901be81f903b00a6398a033c68d24821ee406a859280c71924a0a89b10a72395409786791fce18c2030c3e7092d017e0198e03001a3bbc36c405d802612f202dc05321f10166238859280730fcc01c4055891a00e2029c40d007101462078038809f122c01c404b87f200e2012c4db02e900662788018800f001c012402b8566056a00ec01f0c09001e2f8864d000d005e114878c8023471412a400b8022002a009c4ab0031004600b865300220074327802b0026176429d825d07d6472c925842d010500ae0088653012d)) (q (ReplayFast.packedGroup 4 0x3c6308a1880034254009800d001601cc16e80eb06c6001c002800104320bbc3978731242a1d4c010831500b900060008013060e023c186801f0022001403e4013802600640038011000a494411a84bc80330004008804505ce354c1944013800e004400280450c5a0ca4004805c801700440028063008a0b8c1c3806b00de0154194862b0af600ac01640078002006c09a8137003a00140968063008e011403980d10e621d4c0098067000e0064038800b060e08f402d400b800a004400f8d8505ca2f3415182f900c2002a003c00500c642540758011003e0114011806f00aa001c06980c324c6127c0264023801a03ac00f80228027007406887310ea6003403980eb0022007c31780131b0a008e1b19189006a13cc6c3401b800a04b4008800d01d6006c09c8bfb0c5618bc009806b1b0a01cc06883630b021cc40aa87530043462401c401b83fe00440028063003e011408f81190aae4254978807c803300140318013008a01c42aa80291ef90046000800500c601141858055033e471425c8001008a0014031830b00aa067c8e28011003a20f42c28047056e1ee4108820d00de007c02e8077000e19f40df85d50342114c351401180020014031830b00aa067c2419095008a017400382b70b0a471440780b3003e00f400880470f72) (q (ReplayFast.packedGroup 1 0x21c114803301ce020c036805125e60c4a000c00b00e603ac0068001000e0044002806300ba12f42578013239a002484a8363071e009400a926f0d6a) (ReplayFast.packedGroup 0 0x1800b00e603ac00680050002018c0188011002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35065 : (runProg 6 (evenMask 217) (s35065,get4 s35065 0) p35065).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h52 h54 h56 h64 h76 h84 h86 h90 h98 h100 h106 h107 h110 h111 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u34 := (R u98 Z1712 98)
  have u42 := (R u106 Z2136 106)
  have u47 := (R u111 Z2401 111)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s35065 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3874,Z7337,(R u1 Z3 1)⟩,⟨(R u1 Z825 1),(R (R (R Z4760 u12 12) u76 76) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5260 u86 86),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z6720,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z4071,(R Z7559 u52 52),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1082,(R (R (R Z4847 u12 12) u76 76) u100 100),Z1082,Z1082⟩,⟨Z2030,(R Z5419 u100 100),Z2030,Z2030⟩,⟨(R u127 (R u111 Z3245 111) 127),Z6811,(R u127 (R u111 Z3245 111) 127),(R u127 (R u111 Z3245 111) 127)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4263 u90 90),Z7778,(R u71 Z368 71)⟩,⟨Z1361,(R Z4979 u100 100),Z1361,Z1361⟩,⟨(R u127 (R u111 Z2430 111) 127),(R Z5623 u107 107),(R u127 (R u111 Z2430 111) 127),(R u127 (R u111 Z2430 111) 127)⟩,⟨Z3498,Z6928,Z3498,Z3498⟩⟩,⟨⟨Z665,Z4524,Z665,Z665⟩,⟨(R u127 Z1586 127),(R Z5123 u84 84),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2644,Z5845,Z2644,Z2644⟩,⟨Z3675,Z7154,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z3978 u12 12) u76 76) u84 84),Z7400,(R u65 Z23 65)⟩,⟨Z879,(R (R (R Z4779 u12 12) u76 76) u86 86),Z879,Z879⟩,⟨Z1894,(R Z5294 u86 86),Z1894,Z1894⟩,⟨(R u57 Z2947 57),Z6741,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z272,(R (R Z4128 u84 84) u90 90),(R (R Z7595 u28 28) u52 52),Z272⟩,⟨(R u7 Z1146 7),(R (R Z4881 u12 12) u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z5447 u100 100),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z3326,(R Z6837 u52 52),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z424 65),Z4315,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1389,Z5029,Z1389,Z1389⟩,⟨(R u111 Z2486 111),(R (R Z5675 u100 100) u107 107),(R u111 Z2486 111),(R u111 Z2486 111)⟩,⟨Z3531,Z6976,Z3531,Z3531⟩⟩,⟨⟨(R Z700 u110 110),Z4626,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1634,(R (R Z5159 u84 84) u107 107),Z1634,Z1634⟩,⟨Z2663,Z6151,Z2663,Z2663⟩,⟨Z3749,Z7208,Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3996 u12 12) u76 76),(R Z7484 u52 52),(R u1 Z40 1)⟩,⟨Z940,(R (R Z4800 u12 12) u76 76),Z940,Z940⟩,⟨Z1933,(R Z5344 u90 90),Z1933,Z1933⟩,⟨(R u57 Z3032 57),Z6760,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4171 u84 84),(R Z7641 u52 52),(R u71 Z319 71)⟩,⟨(R u56 Z1195 56),(R Z4917 u84 84),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2204,Z5482,Z2204,Z2204⟩,⟨Z3378,(R Z6872 u52 52),Z3378,Z3378⟩⟩,⟨⟨(R Z515 u12 12),Z4392,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1473,(R (R (R Z5064 u84 84) u86 86) u107 107),Z1473,Z1473⟩,⟨(R u121 Z2544 121),Z5725,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3593,Z7027,Z3593,Z3593⟩⟩,⟨⟨(R u71 Z742 71),Z4675,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1654,(R (R Z5197 u86 86) u90 90),Z1654,Z1654⟩,⟨Z2749,Z6379,Z2749,Z2749⟩,⟨Z3801,(R Z7253 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4027 u12 12) u76 76),Z7513,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z4822 u12 12) u76 76),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1981 7),(R (R Z5383 u90 90) u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3107,Z6789,Z3107,Z3107⟩⟩,⟨⟨(R u7 Z336 7),(R Z4223 u86 86),(R Z7728 u52 52),(R u7 Z336 7)⟩,⟨(R u57 Z1248 57),(R (R Z4943 u90 90) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2316 u47 47),(R Z5554 u107 107),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3441,Z6896,Z3441,Z3441⟩⟩,⟨⟨Z626,Z4451,Z626,Z626⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R Z5090 u84 84) u100 100),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u98 Z2602 98),(R Z5802 u107 107),(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3642,Z7088,Z3642,Z3642⟩⟩,⟨⟨Z794,(R (R (R Z4739 u12 12) u76 76) u100 100),Z794,Z794⟩,⟨(R u65 Z1701 65),(R Z5227 u86 86),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2825,(R Z6595 u52 52),Z2825,Z2825⟩,⟨Z3835,Z7303,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3878,Z7347,(R u1 Z7 1)⟩,⟨(R u65 Z845 65),(R (R (R Z4764 u12 12) u76 76) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1817 u107 107),(R (R Z5278 u86 86) u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),Z6726,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4087 u107 107),(R Z7578 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1099 u54 54),(R (R Z4853 u12 12) u76 76),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u56 Z2044 56),Z5425,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u127 (R u111 Z3257 111) 127),Z6817,(R u127 (R u111 Z3257 111) 127),(R u127 (R u111 Z3257 111) 127)⟩⟩,⟨⟨Z387,(R (R Z4279 u90 90) u107 107),Z7819,Z387⟩,⟨Z1369,(R Z4994 u100 100),Z1369,Z1369⟩,⟨(R u127 (R u111 Z2443 111) 127),Z5632,(R u127 (R u111 Z2443 111) 127),(R u127 (R u111 Z2443 111) 127)⟩,⟨Z3505,(R Z6936 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R Z677 u30 30),Z4531,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u127 Z1594 127),(R (R Z5130 u84 84) u100 100),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2648,Z5959,Z2648,Z2648⟩,⟨Z3691,Z7166,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z3983 u12 12) u76 76) u86 86),Z7419,(R u65 Z27 65)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z4785 u12 12) u76 76) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨Z1902,(R Z5308 u86 86),Z1902,Z1902⟩,⟨(R u121 Z2957 121),(R Z6746 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4138 u84 84),Z7612,(R Z296 u86 86)⟩,⟨(R u71 Z1161 71),(R (R Z4890 u12 12) u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2099 57),Z5457,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3339,(R Z6844 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z431 65),Z4328,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1393,Z5034,Z1393,Z1393⟩,⟨(R u111 Z2490 111),(R Z5681 u100 100),(R u111 Z2490 111),(R u111 Z2490 111)⟩,⟨Z3546,Z6985,Z3546,Z3546⟩⟩,⟨⟨(R Z704 u110 110),Z4635,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1639,(R Z5166 u84 84),Z1639,Z1639⟩,⟨(R (R Z2713 u100 100) u120 120),Z6245,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,⟨Z3761,(R Z7217 u28 28),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4006 u12 12) u76 76),Z7492,(R u65 Z63 65)⟩,⟨Z958,(R (R Z4806 u12 12) u76 76),Z958,Z958⟩,⟨(R (R Z1949 u34 34) u54 54),(R (R Z5352 u90 90) u100 100),(R (R Z1949 u34 34) u54 54),(R (R Z1949 u34 34) u54 54)⟩,⟨(R u121 Z3046 121),Z6768,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4183 u84 84),(R Z7683 u52 52),(R u71 Z324 71)⟩,⟨(R u56 Z1201 56),(R Z4924 u86 86),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨Z2242,Z5488,Z2242,Z2242⟩,⟨Z3385,Z6880,Z3385,Z3385⟩⟩,⟨⟨(R Z540 u76 76),Z4403,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1484,(R (R Z5071 u84 84) u86 86),Z1484,Z1484⟩,⟨(R u121 Z2551 121),Z5730,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3609,Z7049,Z3609,Z3609⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),Z4688,(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1658,(R (R Z5202 u86 86) u90 90),Z1658,Z1658⟩,⟨Z2758,(R Z6411 u28 28),Z2758,Z2758⟩,⟨Z3808,Z7274,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4042 u12 12) u76 76),Z7518,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1046,(R (R Z4830 u12 12) u76 76),Z1046,Z1046⟩,⟨(R u7 Z1993 7),(R Z5390 u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3118 u122 122),Z6795,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4228 u86 86),(R (R Z7739 u28 28) u52 52),(R u7 Z340 7)⟩,⟨(R u121 Z1279 121),(R Z4947 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2321 u47 47),Z5567,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3447,Z6903,Z3447,Z3447⟩⟩,⟨⟨Z632,(R (R Z4477 u100 100) u107 107),Z632,Z632⟩,⟨Z1558,(R Z5095 u84 84),Z1558,Z1558⟩,⟨Z2625,(R Z5812 u107 107),Z2625,Z2625⟩,⟨Z3649,Z7100,Z3649,Z3649⟩⟩,⟨⟨Z804,(R (R Z4745 u12 12) u76 76),Z804,Z804⟩,⟨(R u106 (R u98 Z1746 98) 106),(R Z5231 u86 86),(R u106 (R u98 Z1746 98) 106),(R u106 (R u98 Z1746 98) 106)⟩,⟨(R u56 Z2831 56),(R Z6647 u52 52),(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨Z3841,Z7313,Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3903 u84 84),(R Z7358 u28 28),(R u1 Z15 1)⟩,⟨(R u65 Z853 65),(R (R (R Z4770 u12 12) u76 76) u86 86),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1836,(R (R Z5283 u86 86) u107 107),Z1836,Z1836⟩,⟨(R u57 Z2939 57),Z6731,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4100,Z7584,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1129,(R (R (R Z4870 u12 12) u76 76) u107 107),Z1129,Z1129⟩,⟨Z2052,Z5432,Z2052,Z2052⟩,⟨(R u127 (R u126 Z3294 126) 127),Z6824,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4289 u90 90),Z7829,(R u1 Z396 1)⟩,⟨Z1375,Z5005,Z1375,Z1375⟩,⟨Z2469,Z5641,Z2469,Z2469⟩,⟨Z3517,Z6955,Z3517,Z3517⟩⟩,⟨⟨Z681,Z4548,Z681,Z681⟩,⟨Z1600,(R Z5140 u84 84),Z1600,Z1600⟩,⟨Z2655,Z6029,Z2655,Z2655⟩,⟨Z3729,(R Z7178 u28 28),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z3987 u12 12) u76 76) u90 90),(R Z7448 u28 28),(R u65 Z31 65)⟩,⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R (R Z4790 u12 12) u76 76) u90 90) u107 107),(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨Z1919,(R (R Z5318 u90 90) u107 107),Z1919,Z1919⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6750,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4146 u84 84),Z7623,(R u7 Z304 7)⟩,⟨(R u71 Z1169 71),(R (R Z4899 u12 12) u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2126 121),Z5462,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3353,Z6852,Z3353,Z3353⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),Z4343,(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5042,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2509 57),(R Z5687 u100 100),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3564,(R Z6996 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z713 7),Z4650,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1643,(R Z5172 u84 84),Z1643,Z1643⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z6295,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,⟨Z3776,Z7227,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4016 u12 12) u76 76) u107 107),(R Z7499 u52 52),(R u65 Z67 65)⟩,⟨(R Z967 u84 84),(R (R Z4813 u12 12) u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u98 Z1956 98),(R (R Z5357 u90 90) u100 100),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u121 Z3059 121),Z6775,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4199 u86 86),(R Z7693 u28 28),(R u71 Z328 71)⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),(R Z4930 u86 86),(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R (R Z1231 u84 84) u86 86) u120 120)⟩,⟨Z2259,Z5494,Z2259,Z2259⟩,⟨Z3413,Z6887,Z3413,Z3413⟩⟩,⟨⟨(R Z545 u107 107),Z4415,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1495 u125 125),(R (R (R Z5076 u84 84) u90 90) u100 100),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2582 u52 52) u54 54),Z5741,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3614,(R Z7058 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z772,Z4715,Z772,Z772⟩,⟨(R u1 Z1675 1),(R Z5211 u86 86),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2767 u125 125),Z6507,(R Z2767 u125 125),(R Z2767 u125 125)⟩,⟨Z3825,(R Z7285 u52 52),Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z160,(R Z4055 u86 86),(R Z7527 u28 28),Z160⟩,⟨Z1067,(R (R Z4836 u12 12) u76 76),Z1067,Z1067⟩,⟨(R u111 (R u71 Z2012 71) 111),(R Z5395 u90 90),(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6800,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4239 u86 86),(R Z7754 u28 28),(R u7 Z344 7)⟩,⟨(R (R Z1311 u28 28) u30 30),Z4959,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5591 u100 100),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3458,Z6912,Z3458,Z3458⟩⟩,⟨⟨Z647,(R Z4484 u100 100),Z647,Z647⟩,⟨(R Z1577 u63 63),(R (R Z5103 u84 84) u100 100),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2633,Z5823,Z2633,Z2633⟩,⟨Z3658,Z7112,Z3658,Z3658⟩⟩,⟨⟨Z808,(R (R (R (R Z4751 u12 12) u76 76) u84 84) u86 86),Z808,Z808⟩,⟨(R (R u98 Z1761 98) u100 100),(R Z5245 u86 86),(R (R u98 Z1761 98) u100 100),(R (R u98 Z1761 98) u100 100)⟩,⟨(R u127 Z2862 127),(R Z6695 u52 52),(R u127 Z2862 127),(R u127 Z2862 127)⟩,⟨Z3860,(R Z7322 u28 28),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3974 u12 12) u76 76),Z7379,(R u65 Z19 65)⟩,⟨Z864,(R (R (R (R Z4775 u12 12) u76 76) u86 86) u107 107),Z864,Z864⟩,⟨Z1871,(R Z5288 u86 86),Z1871,Z1871⟩,⟨(R u57 Z2943 57),Z6735,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z267,(R (R Z4122 u84 84) u86 86),(R Z7590 u28 28),Z267⟩,⟨(R u7 Z1139 7),(R (R Z4876 u12 12) u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2078 u100 100),Z5439,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3317,Z6832,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z415 65),(R Z4299 u90 90),(R Z7848 u52 52),(R u65 Z415 65)⟩,⟨Z1379,Z5010,Z1379,Z1379⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z5658 u100 100),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3524,Z6964,Z3524,Z3524⟩⟩,⟨⟨Z689,(R Z4614 u107 107),Z689,Z689⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5144 u84 84),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2659,Z6075,Z2659,Z2659⟩,⟨Z3737,Z7197,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z35,(R (R Z3991 u12 12) u76 76),Z7470,Z35⟩,⟨Z922,(R (R (R Z4794 u12 12) u76 76) u90 90),Z922,Z922⟩,⟨Z1923,(R Z5325 u90 90),Z1923,Z1923⟩,⟨Z3018,(R Z6754 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z315 7),(R Z4163 u84 84),Z7636,(R u7 Z315 7)⟩,⟨(R u71 Z1175 71),(R Z4910 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u106 (R u98 Z2171 98) 106),(R Z5476 u107 107),(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨Z3372,Z6865,Z3372,Z3372⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4363,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1461,(R (R Z5059 u84 84) u86 86),Z1461,Z1461⟩,⟨(R u121 Z2535 121),(R Z5703 u100 100),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3572,Z7017,Z3572,Z3572⟩⟩,⟨⟨(R u71 Z733 71),Z4659,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1650,(R (R Z5193 u86 86) u90 90),Z1650,Z1650⟩,⟨(R Z2741 u54 54),Z6335,(R Z2741 u54 54),(R Z2741 u54 54)⟩,⟨Z3784,Z7243,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z4020 u12 12) u76 76),Z7506,(R u98 (R u65 Z71 65) 98)⟩,⟨Z973,(R (R Z4818 u12 12) u76 76),Z973,Z973⟩,⟨(R u98 Z1963 98),(R Z5366 u90 90),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6783 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4208 u86 86) u100 100),Z7714,(R u71 Z332 71)⟩,⟨Z1235,(R Z4937 u90 90),Z1235,Z1235⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R Z5523 u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3425,(R Z6891 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z620,(R Z4435 u107 107),Z620,Z620⟩,⟨(R Z1499 u125 125),(R (R Z5081 u84 84) u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u98 Z2592 98),(R Z5792 u107 107),(R u98 Z2592 98),(R u98 Z2592 98)⟩,⟨Z3618,Z7070,Z3618,Z3618⟩⟩,⟨⟨Z782,(R (R (R Z4735 u12 12) u76 76) u90 90),Z782,Z782⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5216 u86 86),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R u126 Z2803 126),(R Z6543 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3829,Z7295,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4063,Z7547,(R Z166 u12 12)⟩,⟨(R Z1074 u86 86),(R (R (R Z4842 u12 12) u76 76) u100 100),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u71 Z2019 71),(R Z5401 u90 90),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3201 126),Z6806,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4255 u90 90),(R (R Z7761 u28 28) u52 52),(R u71 Z364 71)⟩,⟨Z1352,Z4971,Z1352,Z1352⟩,⟨(R u62 Z2362 62),Z5601,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3472,Z6920,Z3472,Z3472⟩⟩,⟨⟨Z653,(R Z4498 u100 100),Z653,Z653⟩,⟨Z1581,(R Z5116 u84 84),Z1581,Z1581⟩,⟨(R Z2638 u52 52),Z5830,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3670,(R (R Z7135 u28 28) u52 52),Z3670,Z3670⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1773,(R (R Z5251 u86 86) u100 100),Z1773,Z1773⟩,⟨(R u127 Z2868 127),Z6716,(R u127 Z2868 127),(R u127 Z2868 127)⟩,⟨Z3864,Z7332,Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3875,Z7338,(R u1 Z4 1)⟩,⟨(R u1 Z827 1),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1814 u100 100),(R Z5261 u86 86),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z6722,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z4075 u100 100),(R Z7562 u52 52),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1088,(R (R (R Z4850 u12 12) u76 76) u107 107),Z1088,Z1088⟩,⟨Z2031,Z5420,Z2031,Z2031⟩,⟨(R u127 (R u111 Z3247 111) 127),Z6813,(R u127 (R u111 Z3247 111) 127),(R u127 (R u111 Z3247 111) 127)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4266 u90 90) u100 100),(R Z7780 u52 52),(R u71 Z369 71)⟩,⟨(R Z1363 u28 28),Z4986,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u127 (R u111 Z2435 111) 127),Z5625,(R u127 (R u111 Z2435 111) 127),(R u127 (R u111 Z2435 111) 127)⟩,⟨Z3500,Z6932,Z3500,Z3500⟩⟩,⟨⟨Z667,Z4526,Z667,Z667⟩,⟨(R u127 Z1588 127),(R Z5125 u84 84),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2645,Z5848,Z2645,Z2645⟩,⟨Z3677,(R Z7156 u52 52),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R (R Z3979 u12 12) u76 76) u84 84),Z7412,(R u65 Z24 65)⟩,⟨Z882,(R (R (R Z4780 u12 12) u76 76) u86 86),Z882,Z882⟩,⟨Z1895,(R Z5296 u86 86),Z1895,Z1895⟩,⟨(R u57 Z2948 57),Z6742,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z288,(R Z4131 u84 84),(R Z7596 u28 28),Z288⟩,⟨(R u7 Z1148 7),(R (R Z4883 u12 12) u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,(R Z5452 u100 100),Z2083,Z2083⟩,⟨Z3328,(R Z6839 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z427 65),Z4316,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1390,Z5030,Z1390,Z1390⟩,⟨(R u111 Z2487 111),(R (R Z5676 u100 100) u107 107),(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3533,Z6978,Z3533,Z3533⟩⟩,⟨⟨(R Z701 u110 110),Z4627,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1635,(R (R Z5160 u84 84) u107 107),Z1635,Z1635⟩,⟨Z2664,Z6179,Z2664,Z2664⟩,⟨Z3756,Z7210,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3999 u12 12) u76 76),Z7489,(R u1 Z41 1)⟩,⟨Z942,(R (R (R Z4801 u12 12) u76 76) u100 100),Z942,Z942⟩,⟨Z1939,(R Z5345 u90 90),Z1939,Z1939⟩,⟨(R u57 Z3033 57),(R Z6762 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4175 u84 84),(R Z7648 u28 28),(R u71 Z320 71)⟩,⟨(R u56 Z1197 56),(R Z4919 u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2209,Z5483,Z2209,Z2209⟩,⟨Z3380,Z6874,Z3380,Z3380⟩⟩,⟨⟨(R Z517 u12 12),Z4396,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1475,(R (R Z5065 u84 84) u86 86),Z1475,Z1475⟩,⟨(R u121 Z2547 121),Z5726,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3594,(R Z7032 u52 52),Z3594,Z3594⟩⟩,⟨⟨(R u71 Z745 71),Z4679,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1655,(R (R (R Z5199 u86 86) u90 90) u107 107),Z1655,Z1655⟩,⟨Z2751,Z6383,Z2751,Z2751⟩,⟨Z3803,(R (R Z7255 u28 28) u52 52),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4030 u12 12) u76 76),Z7515,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,(R (R Z4824 u12 12) u76 76),Z1023,Z1023⟩,⟨(R u7 Z1984 7),(R (R Z5384 u90 90) u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3115,(R Z6791 u52 52),Z3115,Z3115⟩⟩,⟨⟨(R u7 Z337 7),(R Z4224 u86 86),(R Z7734 u28 28),(R u7 Z337 7)⟩,⟨(R u121 Z1274 121),(R Z4944 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2318 u47 47),Z5559,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3443,Z6897,Z3443,Z3443⟩⟩,⟨⟨Z628,Z4455,Z628,Z628⟩,⟨Z1553,(R Z5091 u84 84),Z1553,Z1553⟩,⟨(R u98 Z2605 98),(R Z5803 u107 107),(R u98 Z2605 98),(R u98 Z2605 98)⟩,⟨Z3644,Z7090,Z3644,Z3644⟩⟩,⟨⟨Z798,(R (R Z4740 u12 12) u76 76),Z798,Z798⟩,⟨(R u65 Z1703 65),(R Z5228 u86 86),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u56 Z2826 56),Z6633,(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3837,Z7308,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3879,Z7349,(R u1 Z12 1)⟩,⟨(R u65 Z847 65),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1823,(R (R Z5279 u86 86) u107 107),Z1823,Z1823⟩,⟨(R u57 Z2935 57),Z6727,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4091,Z7581,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z4857 u12 12) u76 76),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u56 Z2047 56),Z5427,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u127 (R Z3259 u125 125) 127),Z6818,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4281 u90 90),Z7823,(R u1 Z389 1)⟩,⟨Z1372,(R Z4995 u100 100),Z1372,Z1372⟩,⟨(R u111 (R Z2449 u107 107) 111),Z5633,(R u111 (R Z2449 u107 107) 111),(R u111 (R Z2449 u107 107) 111)⟩,⟨Z3506,Z6939,Z3506,Z3506⟩⟩,⟨⟨(R Z678 u30 30),Z4535,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u127 Z1595 127),(R (R Z5131 u84 84) u100 100),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2649,Z5975,Z2649,Z2649⟩,⟨Z3696,(R Z7168 u52 52),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z3984 u12 12) u76 76) u86 86),Z7428,(R u65 Z28 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R (R Z4786 u12 12) u76 76) u90 90),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1903,(R Z5313 u90 90),Z1903,Z1903⟩,⟨(R u121 Z2961 121),Z6747,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z297 u86 86),(R Z4139 u84 84),Z7613,(R Z297 u86 86)⟩,⟨(R u71 Z1163 71),(R (R Z4892 u12 12) u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5458,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3341,(R (R Z6846 u28 28) u52 52),Z3341,Z3341⟩⟩,⟨⟨Z436,(R Z4335 u107 107),Z436,Z436⟩,⟨Z1427,Z5036,Z1427,Z1427⟩,⟨Z2498,(R Z5682 u100 100),Z2498,Z2498⟩,⟨Z3547,Z6987,Z3547,Z3547⟩⟩,⟨⟨Z705,Z4636,Z705,Z705⟩,⟨Z1640,(R Z5167 u84 84),Z1640,Z1640⟩,⟨(R (R Z2714 u84 84) u120 120),Z6247,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3762,Z7220,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4007 u12 12) u76 76),Z7494,(R u65 Z64 65)⟩,⟨Z961,(R (R Z4807 u12 12) u76 76),Z961,Z961⟩,⟨(R (R Z1950 u34 34) u54 54),(R (R (R Z5354 u90 90) u100 100) u107 107),(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R u121 Z3048 121),(R Z6769 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4191 u86 86) u90 90),(R Z7688 u28 28),(R u71 Z325 71)⟩,⟨Z1203,(R Z4926 u86 86),Z1203,Z1203⟩,⟨Z2247,Z5489,Z2247,Z2247⟩,⟨Z3386,Z6884,Z3386,Z3386⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4404,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1485,(R (R Z5073 u84 84) u90 90),Z1485,Z1485⟩,⟨Z2556,Z5732,Z2556,Z2556⟩,⟨Z3610,Z7054,Z3610,Z3610⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),Z4695,(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1659,(R (R Z5203 u86 86) u90 90),Z1659,Z1659⟩,⟨Z2761,(R Z6443 u52 52),Z2761,Z2761⟩,⟨Z3809,(R Z7276 u52 52),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4044 u12 12) u76 76),(R Z7520 u52 52),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1049,(R (R Z4831 u12 12) u76 76),Z1049,Z1049⟩,⟨(R u7 Z1996 7),(R Z5391 u90 90),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3119 u122 122),(R Z6796 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4231 u86 86),(R Z7749 u28 28),(R u7 Z341 7)⟩,⟨(R u121 Z1280 121),Z4955,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u111 Z2332 111),Z5573,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3451,Z6905,Z3451,Z3451⟩⟩,⟨⟨Z635,(R (R Z4478 u100 100) u107 107),Z635,Z635⟩,⟨Z1559,(R Z5096 u84 84),Z1559,Z1559⟩,⟨Z2629,Z5817,Z2629,Z2629⟩,⟨Z3651,Z7102,Z3651,Z3651⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4746 u12 12) u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u106 (R u98 Z1755 98) 106),(R (R Z5235 u86 86) u100 100),(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,⟨(R u56 Z2832 56),Z6675,(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨Z3854,Z7314,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3907 u86 86),(R (R Z7360 u28 28) u52 52),(R u1 Z16 1)⟩,⟨(R u65 Z854 65),(R (R (R Z4771 u12 12) u76 76) u86 86),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1839 u34 34) u52 52),(R Z5285 u86 86),(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨(R u57 Z2940 57),Z6732,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4103,(R Z7586 u52 52),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z4871 u12 12) u76 76) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2058,(R Z5434 u107 107),Z2058,Z2058⟩,⟨(R u126 Z3302 126),(R Z6827 u52 52),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4291 u90 90),(R Z7838 u52 52),(R u1 Z398 1)⟩,⟨Z1376,Z5006,Z1376,Z1376⟩,⟨Z2472,(R Z5655 u100 100),Z2472,Z2472⟩,⟨Z3519,(R Z6957 u52 52),Z3519,Z3519⟩⟩,⟨⟨Z683,(R Z4591 u107 107),Z683,Z683⟩,⟨Z1606,(R Z5141 u84 84),Z1606,Z1606⟩,⟨Z2656,Z6031,Z2656,Z2656⟩,⟨Z3732,Z7181,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z3988 u12 12) u76 76) u90 90),(R Z7449 u28 28),(R u65 Z32 65)⟩,⟨Z917,(R (R (R Z4791 u12 12) u76 76) u90 90),Z917,Z917⟩,⟨Z1920,(R Z5319 u90 90),Z1920,Z1920⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6751,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4159 u84 84),(R Z7625 u52 52),(R u7 Z306 7)⟩,⟨(R u71 Z1171 71),(R (R Z4904 u84 84) u86 86),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2128 121),(R Z5473 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3355,(R Z6854 u52 52),Z3355,Z3355⟩⟩,⟨⟨(R (R Z464 u12 12) u42 42),Z4344,(R (R Z464 u12 12) u42 42),(R (R Z464 u12 12) u42 42)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5043,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u57 Z2512 57),(R Z5688 u100 100),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3566,(R Z6997 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z716 7),Z4651,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1644,(R Z5173 u84 84),Z1644,Z1644⟩,⟨Z2719,Z6307,Z2719,Z2719⟩,⟨Z3778,Z7232,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z4017 u12 12) u76 76),Z7501,(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z968 u84 84),(R (R (R Z4814 u12 12) u76 76) u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u98 Z1957 98),(R (R Z5361 u90 90) u100 100),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z3071,Z6779,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z329 71),(R Z4200 u86 86),(R (R Z7695 u28 28) u52 52),(R u71 Z329 71)⟩,⟨(R (R Z1232 u86 86) u120 120),(R Z4931 u86 86),(R (R Z1232 u86 86) u120 120),(R (R Z1232 u86 86) u120 120)⟩,⟨(R (R Z2264 u12 12) u42 42),Z5497,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3415,Z6888,Z3415,Z3415⟩⟩,⟨⟨Z599,Z4416,Z599,Z599⟩,⟨(R Z1496 u125 125),(R (R Z5077 u84 84) u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R (R Z2586 u34 34) u52 52) u54 54),Z5748,(R (R (R Z2586 u34 34) u52 52) u54 54),(R (R (R Z2586 u34 34) u52 52) u54 54)⟩,⟨Z3615,Z7061,Z3615,Z3615⟩⟩,⟨⟨Z774,Z4716,Z774,Z774⟩,⟨(R Z1680 u34 34),(R (R Z5213 u86 86) u107 107),(R Z1680 u34 34),(R Z1680 u34 34)⟩,⟨(R Z2769 u125 125),Z6513,(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨Z3826,(R Z7288 u52 52),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4057 u90 90),(R (R Z7529 u28 28) u52 52),(R Z162 u12 12)⟩,⟨(R Z1070 u86 86),(R (R (R Z4838 u12 12) u76 76) u100 100),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u71 Z2013 71),(R Z5397 u90 90),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6801,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4246 u86 86),(R Z7755 u28 28),(R u71 Z361 71)⟩,⟨(R Z1312 u28 28),Z4960,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u62 Z2351 62),(R Z5592 u100 100),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3469,Z6913,Z3469,Z3469⟩⟩,⟨⟨Z649,(R Z4486 u100 100),Z649,Z649⟩,⟨(R Z1578 u63 63),(R (R Z5106 u84 84) u107 107),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2634 u52 52),Z5824,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3661,Z7121,Z3661,Z3661⟩⟩,⟨⟨(R Z809 u76 76),(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1767,(R (R Z5247 u86 86) u100 100),Z1767,Z1767⟩,⟨Z2863,Z6713,Z2863,Z2863⟩,⟨Z3861,Z7325,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3975 u12 12) u76 76),(R Z7381 u52 52),(R u65 Z20 65)⟩,⟨Z869,(R (R (R Z4776 u12 12) u76 76) u86 86),Z869,Z869⟩,⟨Z1879,(R Z5290 u86 86),Z1879,Z1879⟩,⟨(R u57 Z2944 57),Z6737,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z268,(R (R Z4123 u84 84) u86 86),(R Z7591 u28 28),Z268⟩,⟨(R u7 Z1141 7),(R (R Z4877 u12 12) u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z5443 u100 100),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3318,Z6833,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z418 65),(R Z4300 u90 90),(R Z7851 u52 52),(R u65 Z418 65)⟩,⟨Z1381,(R Z5021 u107 107),Z1381,Z1381⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z5661 u100 100),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3527,Z6967,Z3527,Z3527⟩⟩,⟨⟨Z690,(R Z4615 u107 107),Z690,Z690⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5146 u84 84),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2660,Z6079,Z2660,Z2660⟩,⟨Z3738,Z7202,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3992 u12 12) u76 76),(R Z7472 u52 52),(R u1 Z36 1)⟩,⟨Z926,(R (R (R Z4795 u12 12) u76 76) u90 90),Z926,Z926⟩,⟨Z1924,(R Z5332 u90 90),Z1924,Z1924⟩,⟨(R u57 Z3020 57),Z6757,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4164 u84 84),Z7637,(R u7 Z316 7)⟩,⟨Z1182,(R Z4914 u84 84),Z1182,Z1182⟩,⟨(R u106 (R u98 Z2177 98) 106),(R Z5477 u107 107),(R u106 (R u98 Z2177 98) 106),(R u106 (R u98 Z2177 98) 106)⟩,⟨Z3373,(R Z6867 u52 52),Z3373,Z3373⟩⟩,⟨⟨Z506,Z4371,Z506,Z506⟩,⟨(R Z1469 u30 30),(R (R Z5060 u84 84) u86 86),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u121 Z2538 121),(R Z5717 u107 107),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3579,Z7018,Z3579,Z3579⟩⟩,⟨⟨(R u71 Z736 71),Z4660,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1651,(R (R Z5194 u86 86) u90 90),Z1651,Z1651⟩,⟨(R Z2743 u54 54),Z6351,(R Z2743 u54 54),(R Z2743 u54 54)⟩,⟨Z3786,Z7244,Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4022 u12 12) u76 76),Z7508,Z88⟩,⟨Z976,(R (R Z4819 u12 12) u76 76),Z976,Z976⟩,⟨(R u98 Z1969 98),(R Z5367 u90 90),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6786,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4211 u86 86),(R Z7716 u52 52),(R u71 Z333 71)⟩,⟨(R u57 Z1239 57),(R Z4938 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2295,Z5534,Z2295,Z2295⟩,⟨Z3427,Z6892,Z3427,Z3427⟩⟩,⟨⟨Z621,Z4439,Z621,Z621⟩,⟨(R u126 Z1530 126),(R (R Z5082 u84 84) u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u98 Z2596 98),(R Z5796 u107 107),(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3619,(R Z7072 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4736 u12 12) u76 76),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5218 u86 86),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R u126 Z2806 126),(R Z6551 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3830,(R Z7297 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4064,Z7548,(R (R Z188 u76 76) u84 84)⟩,⟨Z1075,(R (R (R Z4843 u12 12) u76 76) u100 100),Z1075,Z1075⟩,⟨(R u111 (R u71 Z2021 71) 111),(R Z5404 u90 90),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u126 Z3203 126),Z6807,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4256 u90 90),(R (R Z7764 u28 28) u52 52),(R u71 Z365 71)⟩,⟨Z1355,Z4972,Z1355,Z1355⟩,⟨(R u62 Z2364 62),Z5606,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3475,(R Z6922 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z654,(R Z4500 u100 100),Z654,Z654⟩,⟨Z1582,(R Z5119 u84 84),Z1582,Z1582⟩,⟨Z2640,Z5833,Z2640,Z2640⟩,⟨Z3671,Z7140,Z3671,Z3671⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R (R Z4756 u12 12) u76 76) u84 84) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1787,(R (R Z5252 u86 86) u100 100),Z1787,Z1787⟩,⟨(R u127 Z2869 127),Z6717,(R u127 Z2869 127),(R u127 Z2869 127)⟩,⟨Z3866,(R Z7333 u28 28),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3876,Z7342,(R u1 Z5 1)⟩,⟨(R u65 Z840 65),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5262 u86 86),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z6724,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨Z194,(R Z4076 u100 100),Z7567,Z194⟩,⟨(R Z1097 u30 30),(R (R Z4851 u12 12) u76 76),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2041,(R Z5422 u107 107),Z2041,Z2041⟩,⟨(R u127 (R u111 Z3254 111) 127),Z6814,(R u127 (R u111 Z3254 111) 127),(R u127 (R u111 Z3254 111) 127)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4267 u90 90) u100 100),Z7787,(R u71 Z370 71)⟩,⟨(R Z1364 u28 28),(R Z4991 u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u127 (R u111 Z2437 111) 127),Z5626,(R u127 (R u111 Z2437 111) 127),(R u127 (R u111 Z2437 111) 127)⟩,⟨Z3501,Z6933,Z3501,Z3501⟩⟩,⟨⟨Z670,Z4527,Z670,Z670⟩,⟨(R u127 Z1589 127),(R (R Z5127 u84 84) u100 100),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2646,Z5858,Z2646,Z2646⟩,⟨Z3679,Z7163,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z3980 u12 12) u76 76) u84 84),(R Z7413 u28 28),(R u65 Z25 65)⟩,⟨Z887,(R (R (R Z4782 u12 12) u76 76) u86 86),Z887,Z887⟩,⟨Z1897,(R Z5301 u86 86),Z1897,Z1897⟩,⟨(R u121 Z2955 121),Z6743,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4135 u84 84),Z7598,(R Z294 u86 86)⟩,⟨(R u7 Z1149 7),(R (R Z4885 u12 12) u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2095 57),(R Z5455 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3333,(R Z6841 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z428 65),(R Z4322 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1391,Z5031,Z1391,Z1391⟩,⟨(R u111 Z2488 111),(R (R Z5678 u100 100) u107 107),(R u111 Z2488 111),(R u111 Z2488 111)⟩,⟨Z3534,(R Z6980 u52 52),Z3534,Z3534⟩⟩,⟨⟨(R Z702 u110 110),Z4628,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1637,(R (R Z5163 u84 84) u107 107),Z1637,Z1637⟩,⟨Z2665,(R Z6195 u28 28),Z2665,Z2665⟩,⟨Z3759,Z7211,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4002 u12 12) u76 76) u100 100),Z7490,(R u1 Z43 1)⟩,⟨Z943,(R (R (R Z4804 u12 12) u76 76) u107 107),Z943,Z943⟩,⟨(R (R Z1945 u34 34) u54 54),(R Z5346 u90 90),(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩,⟨(R u57 Z3034 57),Z6764,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4176 u84 84),(R (R Z7650 u28 28) u52 52),(R u71 Z321 71)⟩,⟨(R u56 Z1198 56),(R (R Z4921 u86 86) u90 90),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R Z2210 u47 47),Z5484,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3382,(R Z6876 u52 52),Z3382,Z3382⟩⟩,⟨⟨Z519,Z4399,Z519,Z519⟩,⟨Z1476,(R (R Z5066 u84 84) u86 86),Z1476,Z1476⟩,⟨(R u121 Z2548 121),Z5727,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3595,Z7037,Z3595,Z3595⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),Z4686,(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1656,(R (R Z5200 u86 86) u90 90),Z1656,Z1656⟩,⟨Z2755,(R Z6395 u52 52),Z2755,Z2755⟩,⟨Z3805,Z7260,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4032 u12 12) u76 76),Z7516,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1032,(R (R (R Z4826 u12 12) u76 76) u100 100),Z1032,Z1032⟩,⟨(R u7 Z1987 7),(R (R Z5385 u90 90) u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3116,Z6793,Z3116,Z3116⟩⟩,⟨⟨(R u7 Z338 7),(R Z4226 u86 86),(R Z7736 u28 28),(R u7 Z338 7)⟩,⟨(R u121 Z1276 121),(R Z4945 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2319 u47 47),Z5560,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3445,(R Z6899 u52 52),Z3445,Z3445⟩⟩,⟨⟨Z629,Z4463,Z629,Z629⟩,⟨Z1554,(R (R Z5093 u84 84) u107 107),Z1554,Z1554⟩,⟨(R Z2608 u122 122),(R Z5805 u107 107),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3645,(R Z7093 u52 52),Z3645,Z3645⟩⟩,⟨⟨Z799,(R (R (R Z4742 u12 12) u76 76) u107 107),Z799,Z799⟩,⟨(R u65 Z1704 65),(R Z5229 u86 86),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u56 Z2828 56),Z6635,(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3839,Z7309,Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3881,(R Z7355 u28 28),(R u1 Z13 1)⟩,⟨(R u65 Z849 65),(R (R (R (R Z4768 u12 12) u76 76) u86 86) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1825,(R (R Z5280 u86 86) u107 107),Z1825,Z1825⟩,⟨(R u57 Z2936 57),(R Z6729 u52 52),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4092,Z7582,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z4868 u12 12) u76 76) u107 107),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2048,Z5429,Z2048,Z2048⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z6819 u28 28),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4283 u90 90),(R Z7825 u52 52),(R u1 Z392 1)⟩,⟨Z1373,(R Z5003 u107 107),Z1373,Z1373⟩,⟨Z2454,Z5634,Z2454,Z2454⟩,⟨Z3510,Z6942,Z3510,Z3510⟩⟩,⟨⟨Z679,Z4539,Z679,Z679⟩,⟨(R u127 Z1597 127),(R (R Z5132 u84 84) u100 100),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2651,Z6005,Z2651,Z2651⟩,⟨Z3716,Z7174,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z3985 u12 12) u76 76) u90 90),Z7437,(R u65 Z29 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R (R Z4787 u12 12) u76 76) u90 90) u100 100),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1905,(R Z5314 u90 90),Z1905,Z1905⟩,⟨(R u121 Z2962 121),Z6748,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z298 u86 86),(R (R Z4142 u84 84) u100 100),Z7614,(R Z298 u86 86)⟩,⟨(R u71 Z1165 71),(R (R Z4894 u12 12) u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5459,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3351,(R Z6847 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z440,Z4340,Z440,Z440⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5037,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2506 u110 110),(R Z5683 u100 100),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3550,Z6988,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z707 7),Z4643,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1641,(R Z5168 u84 84),Z1641,Z1641⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z6255 u28 28),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,⟨Z3763,Z7222,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R (R Z4014 u12 12) u76 76) u107 107),Z7496,(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z964 u84 84),(R (R Z4809 u12 12) u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u98 Z1951 98),(R (R Z5355 u90 90) u100 100),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6770,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4192 u86 86) u90 90),(R Z7690 u28 28),(R u71 Z326 71)⟩,⟨(R (R Z1229 u84 84) u86 86),(R (R Z4928 u86 86) u107 107),(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨Z2248,Z5490,Z2248,Z2248⟩,⟨Z3388,Z6885,Z3388,Z3388⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4407,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1487,(R (R Z5074 u84 84) u90 90),Z1487,Z1487⟩,⟨Z2560,Z5734,Z2560,Z2560⟩,⟨Z3611,Z7055,Z3611,Z3611⟩⟩,⟨⟨Z758,Z4703,Z758,Z758⟩,⟨(R u1 Z1672 1),(R (R Z5204 u86 86) u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2764,(R Z6455 u28 28),Z2764,Z2764⟩,⟨Z3823,Z7278,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z141,(R Z4051 u84 84),(R Z7524 u28 28),Z141⟩,⟨Z1060,(R (R Z4832 u12 12) u76 76),Z1060,Z1060⟩,⟨(R u71 Z2007 71),(R Z5392 u90 90),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z3120 u122 122),Z6797,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4235 u86 86),(R Z7750 u28 28),(R u7 Z342 7)⟩,⟨(R Z1282 u90 90),(R Z4957 u107 107),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u111 Z2334 111),(R Z5587 u100 100),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3454,Z6906,Z3454,Z3454⟩⟩,⟨⟨Z644,(R (R Z4479 u100 100) u107 107),Z644,Z644⟩,⟨Z1564,(R Z5097 u84 84),Z1564,Z1564⟩,⟨Z2630,Z5819,Z2630,Z2630⟩,⟨Z3654,Z7103,Z3654,Z3654⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4747 u12 12) u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u106 (R u98 Z1756 98) 106),(R Z5239 u86 86),(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,⟨Z2838,(R Z6681 u52 52),Z2838,Z2838⟩,⟨Z3858,(R Z7318 u52 52),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3939 u107 107),Z7364,(R u1 Z17 1)⟩,⟨(R u65 Z856 65),(R (R (R (R Z4772 u12 12) u76 76) u86 86) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1842 u34 34) u52 52),(R Z5286 u86 86),(R (R Z1842 u34 34) u52 52),(R (R Z1842 u34 34) u52 52)⟩,⟨(R u57 Z2941 57),Z6733,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4115,Z7587,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1135 7),(R (R (R Z4872 u12 12) u76 76) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2071,Z5435,Z2071,Z2071⟩,⟨(R u126 Z3303 126),(R Z6829 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4292 u90 90),(R Z7844 u52 52),(R u1 Z401 1)⟩,⟨Z1377,Z5007,Z1377,Z1377⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z5656 u100 100),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3521,Z6959,Z3521,Z3521⟩⟩,⟨⟨Z684,(R Z4599 u107 107),Z684,Z684⟩,⟨Z1614,(R Z5142 u84 84),Z1614,Z1614⟩,⟨Z2657,Z6047,Z2657,Z2657⟩,⟨Z3733,Z7183,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3989 u12 12) u76 76),(R (R Z7451 u28 28) u52 52),(R u65 Z33 65)⟩,⟨Z918,(R (R (R Z4792 u12 12) u76 76) u90 90),Z918,Z918⟩,⟨Z1921,(R Z5320 u90 90),Z1921,Z1921⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6752,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4160 u84 84),(R Z7628 u52 52),(R u7 Z308 7)⟩,⟨(R u71 Z1172 71),(R (R Z4905 u84 84) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u106 (R u98 Z2164 98) 106),(R Z5474 u107 107),(R u106 (R u98 Z2164 98) 106),(R u106 (R u98 Z2164 98) 106)⟩,⟨Z3357,Z6863,Z3357,Z3357⟩⟩,⟨⟨(R u106 Z473 106),Z4347,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5057 u84 84) u86 86) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2518 57),(R Z5689 u100 100),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3568,(R (R Z6999 u28 28) u52 52),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z719 7),Z4654,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1646,(R Z5181 u84 84),Z1646,Z1646⟩,⟨Z2735,Z6323,Z2735,Z2735⟩,⟨Z3780,(R Z7238 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4018 u12 12) u76 76),Z7503,(R u65 Z69 65)⟩,⟨Z969,(R (R Z4815 u12 12) u76 76),Z969,Z969⟩,⟨Z1960,(R (R Z5364 u90 90) u107 107),Z1960,Z1960⟩,⟨(R (R Z3092 u52 52) u64 64),Z6780,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4203 u86 86),Z7698,(R u71 Z330 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z4932 u86 86),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R Z2265 u12 12) u42 42),Z5504,(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨Z3422,Z6889,Z3422,Z3422⟩⟩,⟨⟨Z609,(R Z4423 u100 100),Z609,Z609⟩,⟨(R Z1497 u125 125),(R (R (R Z5079 u84 84) u90 90) u107 107),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u98 Z2589 98),(R Z5790 u107 107),(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3616,Z7068,Z3616,Z3616⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R Z4733 u12 12) u76 76) u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z5214 u86 86),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R Z2770 u125 125),Z6515,(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨Z3827,Z7293,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4059 u90 90),(R Z7530 u28 28),(R Z163 u12 12)⟩,⟨(R Z1072 u86 86),(R (R (R (R Z4840 u12 12) u76 76) u100 100) u107 107),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u71 Z2016 71),(R Z5398 u90 90),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z3182 62),Z6802,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4247 u86 86),(R (R Z7757 u28 28) u52 52),(R u71 Z362 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z4964,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u62 Z2356 62),(R Z5596 u100 100),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3470,Z6918,Z3470,Z3470⟩⟩,⟨⟨Z651,(R Z4492 u100 100),Z651,Z651⟩,⟨(R Z1579 u63 63),(R Z5109 u84 84),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2635 u52 52),Z5826,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3663,(R Z7130 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R Z810 u76 76),(R (R (R Z4753 u12 12) u76 76) u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1768,(R (R (R Z5249 u86 86) u100 100) u107 107),Z1768,Z1768⟩,⟨(R u127 Z2865 127),Z6714,(R u127 Z2865 127),(R u127 Z2865 127)⟩,⟨Z3862,Z7326,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3976 u12 12) u76 76),(R Z7393 u52 52),(R u65 Z21 65)⟩,⟨Z875,(R (R (R Z4777 u12 12) u76 76) u86 86),Z875,Z875⟩,⟨Z1883,(R Z5292 u86 86),Z1883,Z1883⟩,⟨(R u57 Z2945 57),(R Z6738 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z269,(R (R Z4124 u84 84) u86 86),(R Z7592 u28 28),Z269⟩,⟨(R u7 Z1143 7),(R (R Z4878 u12 12) u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2080 u120 120),(R (R Z5445 u100 100) u107 107),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3319,Z6834,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z421 65),(R Z4307 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1386,(R Z5023 u107 107),Z1386,Z1386⟩,⟨(R Z2480 u64 64),(R (R Z5672 u100 100) u107 107),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3528,(R Z6969 u52 52),Z3528,Z3528⟩⟩,⟨⟨Z692,Z4623,Z692,Z692⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5157 u84 84) u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2661,Z6115,Z2661,Z2661⟩,⟨Z3739,Z7203,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3994 u12 12) u76 76),Z7479,(R u1 Z37 1)⟩,⟨Z928,(R (R (R Z4797 u12 12) u76 76) u90 90),Z928,Z928⟩,⟨Z1926,(R Z5334 u90 90),Z1926,Z1926⟩,⟨(R u57 Z3021 57),Z6758,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4167 u84 84),Z7638,(R u7 Z317 7)⟩,⟨(R u56 Z1191 56),(R Z4915 u84 84),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z5479 u107 107),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3375,Z6868,Z3375,Z3375⟩⟩,⟨⟨Z512,(R Z4376 u100 100),Z512,Z512⟩,⟨(R Z1470 u30 30),(R (R (R Z5061 u84 84) u86 86) u100 100),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 Z2541 121),(R Z5720 u107 107),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3589,(R Z7020 u52 52),Z3589,Z3589⟩⟩,⟨⟨(R u71 Z739 71),Z4666,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1652,(R (R Z5195 u86 86) u90 90),Z1652,Z1652⟩,⟨(R Z2744 u54 54),(R Z6363 u28 28),(R Z2744 u54 54),(R Z2744 u54 54)⟩,⟨Z3787,(R Z7250 u28 28),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4023 u12 12) u76 76),(R Z7510 u52 52),(R u7 (R u1 Z89 1) 7)⟩,⟨Z982,(R (R Z4820 u12 12) u76 76),Z982,Z982⟩,⟨(R Z1974 u110 110),(R Z5371 u90 90),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3105,Z6787,Z3105,Z3105⟩⟩,⟨⟨Z334,(R (R Z4218 u86 86) u107 107),Z7723,Z334⟩,⟨(R u57 Z1242 57),(R Z4939 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2304,Z5535,Z2304,Z2304⟩,⟨Z3428,Z6894,Z3428,Z3428⟩⟩,⟨⟨Z623,Z4442,Z623,Z623⟩,⟨(R u126 Z1536 126),(R (R Z5083 u84 84) u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u98 Z2598 98),(R Z5798 u107 107),(R u98 Z2598 98),(R u98 Z2598 98)⟩,⟨Z3620,Z7075,Z3620,Z3620⟩⟩,⟨⟨Z787,(R (R Z4737 u12 12) u76 76),Z787,Z787⟩,⟨(R u65 Z1698 65),(R Z5220 u86 86),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2815 126),(R Z6555 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3832,Z7300,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4067,(R Z7550 u52 52),(R (R Z189 u76 76) u100 100)⟩,⟨Z1077,(R (R (R Z4844 u12 12) u76 76) u100 100),Z1077,Z1077⟩,⟨(R u71 Z2022 71),(R Z5406 u90 90),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3208 126),(R Z6808 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4259 u90 90),(R Z7765 u28 28),(R u71 Z366 71)⟩,⟨Z1358,Z4973,Z1358,Z1358⟩,⟨(R u62 Z2368 62),(R Z5618 u107 107),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3489,Z6925,Z3489,Z3489⟩⟩,⟨⟨Z657,(R Z4506 u100 100),Z657,Z657⟩,⟨(R u127 Z1583 127),(R Z5120 u84 84),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2642,Z5838,Z2642,Z2642⟩,⟨Z3672,Z7141,Z3672,Z3672⟩⟩,⟨⟨(R u1 Z819 1),(R (R (R Z4757 u12 12) u76 76) u84 84),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1788,(R (R Z5256 u86 86) u100 100),Z1788,Z1788⟩,⟨(R Z2874 u120 120),Z6718,(R Z2874 u120 120),(R Z2874 u120 120)⟩,⟨Z3868,Z7334,Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3877,Z7346,(R u1 Z6 1)⟩,⟨(R u65 Z843 65),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5266 u86 86),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),Z6725,(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4080,(R Z7568 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4852 u12 12) u76 76),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u56 Z2042 56),Z5424,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u127 (R u111 Z3256 111) 127),(R Z6816 u52 52),(R u127 (R u111 Z3256 111) 127),(R u127 (R u111 Z3256 111) 127)⟩⟩,⟨⟨Z386,(R Z4272 u90 90),(R Z7792 u52 52),Z386⟩,⟨Z1368,(R (R Z4993 u100 100) u107 107),Z1368,Z1368⟩,⟨(R u127 (R u111 Z2441 111) 127),Z5628,(R u127 (R u111 Z2441 111) 127),(R u127 (R u111 Z2441 111) 127)⟩,⟨Z3503,Z6934,Z3503,Z3503⟩⟩,⟨⟨(R Z676 u30 30),Z4528,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u127 Z1592 127),(R (R (R Z5129 u84 84) u100 100) u107 107),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2647,Z5957,Z2647,Z2647⟩,⟨Z3690,(R Z7165 u52 52),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z3982 u12 12) u76 76) u86 86),Z7416,(R u65 Z26 65)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z4784 u12 12) u76 76) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z1900,(R Z5303 u86 86),Z1900,Z1900⟩,⟨(R u121 Z2956 121),Z6744,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z295,(R Z4136 u84 84),Z7601,Z295⟩,⟨(R u71 Z1158 71),(R (R Z4887 u12 12) u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2097 57),Z5456,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3335,(R Z6843 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z430 65),Z4327,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1392,Z5032,Z1392,Z1392⟩,⟨(R u111 Z2489 111),(R Z5680 u100 100),(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3545,(R Z6982 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R Z703 u110 110),Z4631,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1638,(R Z5165 u84 84),Z1638,Z1638⟩,⟨Z2694,(R Z6227 u52 52),Z2694,Z2694⟩,⟨Z3760,Z7216,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4004 u12 12) u76 76) u100 100),(R Z7491 u28 28),(R u65 Z62 65)⟩,⟨Z954,(R (R Z4805 u12 12) u76 76),Z954,Z954⟩,⟨(R Z1948 u54 54),(R Z5348 u90 90),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6766,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4182 u84 84),Z7673,(R u71 Z322 71)⟩,⟨(R u56 Z1200 56),(R Z4922 u86 86),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R Z2212 u47 47),Z5486,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3384,(R Z6879 u52 52),Z3384,Z3384⟩⟩,⟨⟨Z531,Z4400,Z531,Z531⟩,⟨Z1481,(R (R Z5067 u84 84) u86 86),Z1481,Z1481⟩,⟨(R u121 Z2550 121),Z5728,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3596,Z7048,Z3596,Z3596⟩⟩,⟨⟨(R u71 Z748 71),Z4687,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1657,(R (R Z5201 u86 86) u90 90),Z1657,Z1657⟩,⟨Z2757,(R Z6409 u28 28),Z2757,Z2757⟩,⟨Z3806,Z7273,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4035 u12 12) u76 76),Z7517,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1044,(R (R (R Z4829 u12 12) u76 76) u107 107),Z1044,Z1044⟩,⟨(R u7 Z1990 7),(R (R Z5388 u90 90) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3117,Z6794,Z3117,Z3117⟩⟩,⟨⟨(R u7 Z339 7),(R Z4227 u86 86),(R Z7737 u28 28),(R u7 Z339 7)⟩,⟨(R u121 Z1277 121),(R Z4946 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2320,Z5562,Z2320,Z2320⟩,⟨Z3446,Z6900,Z3446,Z3446⟩⟩,⟨⟨Z631,(R Z4472 u100 100),Z631,Z631⟩,⟨Z1555,(R Z5094 u84 84),Z1555,Z1555⟩,⟨Z2613,(R Z5807 u107 107),Z2613,Z2613⟩,⟨Z3647,(R Z7097 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z800,(R (R Z4743 u12 12) u76 76),Z800,Z800⟩,⟨(R u106 (R u98 Z1743 98) 106),(R Z5230 u86 86),(R u106 (R u98 Z1743 98) 106),(R u106 (R u98 Z1743 98) 106)⟩,⟨(R u56 Z2829 56),Z6639,(R u56 Z2829 56),(R u56 Z2829 56)⟩,⟨Z3840,(R Z7310 u28 28),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3895 u12 12) u76 76),(R Z7357 u28 28),(R u1 Z14 1)⟩,⟨(R u65 Z851 65),(R (R (R Z4769 u12 12) u76 76) u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1827,(R (R Z5281 u86 86) u107 107),Z1827,Z1827⟩,⟨(R u57 Z2938 57),Z6730,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4095,Z7583,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z4869 u12 12) u76 76) u107 107),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u56 Z2049 56),(R Z5431 u100 100),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z6822,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4288 u90 90),(R Z7828 u52 52),(R u1 Z395 1)⟩,⟨Z1374,Z5004,Z1374,Z1374⟩,⟨Z2467,Z5636,Z2467,Z2467⟩,⟨Z3512,Z6954,Z3512,Z3512⟩⟩,⟨⟨Z680,Z4547,Z680,Z680⟩,⟨(R u127 Z1598 127),(R (R Z5134 u84 84) u100 100),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2652,Z6007,Z2652,Z2652⟩,⟨Z3722,Z7175,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z3986 u12 12) u76 76) u90 90),Z7440,(R u65 Z30 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R (R Z4788 u12 12) u76 76) u90 90),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1914,(R Z5316 u90 90),Z1914,Z1914⟩,⟨(R u121 Z2963 121),Z6749,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4144 u84 84) u100 100),(R Z7616 u52 52),(R u7 Z302 7)⟩,⟨(R u71 Z1167 71),(R (R Z4896 u12 12) u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5460,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3352,Z6849,Z3352,Z3352⟩⟩,⟨⟨(R Z461 u12 12),Z4342,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5038,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2507,(R Z5685 u100 100),Z2507,Z2507⟩,⟨Z3563,(R Z6990 u52 52),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z710 7),Z4644,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1642,(R Z5170 u84 84),Z1642,Z1642⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z6271,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,⟨Z3775,Z7223,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4015 u12 12) u76 76) u107 107),Z7497,(R u65 Z66 65)⟩,⟨(R Z966 u84 84),(R (R Z4811 u12 12) u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1954,(R (R Z5356 u90 90) u100 100),Z1954,Z1954⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6772,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4195 u86 86),(R Z7692 u28 28),(R u71 Z327 71)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u120 120),(R Z4929 u86 86),(R (R (R Z1230 u84 84) u86 86) u120 120),(R (R (R Z1230 u84 84) u86 86) u120 120)⟩,⟨Z2250,Z5492,Z2250,Z2250⟩,⟨Z3390,Z6886,Z3390,Z3390⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4408,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1490,(R (R Z5075 u84 84) u90 90),Z1490,Z1490⟩,⟨(R (R (R Z2581 u34 34) u52 52) u54 54),Z5736,(R (R (R Z2581 u34 34) u52 52) u54 54),(R (R (R Z2581 u34 34) u52 52) u54 54)⟩,⟨Z3613,Z7056,Z3613,Z3613⟩⟩,⟨⟨Z761,Z4714,Z761,Z761⟩,⟨(R u1 Z1674 1),(R (R Z5210 u86 86) u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2766 u125 125),Z6471,(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z3824,Z7283,Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z157,(R Z4052 u84 84),(R Z7526 u28 28),Z157⟩,⟨Z1064,(R (R Z4834 u12 12) u76 76),Z1064,Z1064⟩,⟨(R u71 Z2010 71),(R Z5393 u90 90),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6799,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4238 u86 86),(R (R Z7752 u28 28) u52 52),(R u7 Z343 7)⟩,⟨(R (R Z1310 u28 28) u30 30),Z4958,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u111 Z2336 111),(R (R Z5589 u100 100) u107 107),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3455,Z6910,Z3455,Z3455⟩⟩,⟨⟨Z646,(R Z4483 u100 100),Z646,Z646⟩,⟨Z1574,(R Z5100 u84 84),Z1574,Z1574⟩,⟨Z2632,Z5821,Z2632,Z2632⟩,⟨Z3656,(R Z7105 u52 52),Z3656,Z3656⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4749 u12 12) u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u106 (R u98 Z1758 98) 106),(R Z5241 u86 86),(R u106 (R u98 Z1758 98) 106),(R u106 (R u98 Z1758 98) 106)⟩,⟨(R Z2851 u63 63),(R Z6683 u52 52),(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨Z3859,Z7320,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3973 u12 12) u76 76),Z7377,(R u1 Z18 1)⟩,⟨Z859,(R (R (R Z4773 u12 12) u76 76) u86 86),Z859,Z859⟩,⟨(R (R Z1844 u34 34) u52 52),(R Z5287 u86 86),(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u57 Z2942 57),Z6734,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z247,Z4116,(R Z7588 u28 28),Z247⟩,⟨(R u7 Z1137 7),(R (R (R Z4874 u12 12) u76 76) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2077 u100 100) u120 120),Z5436,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u126 Z3306 126),Z6830,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4295 u90 90),Z7845,(R u1 Z402 1)⟩,⟨Z1378,Z5008,Z1378,Z1378⟩,⟨(R (R Z2477 u47 47) u64 64),(R Z5657 u100 100),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3522,(R Z6961 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z686,(R Z4603 u107 107),Z686,Z686⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5143 u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2658,Z6073,Z2658,Z2658⟩,⟨Z3735,(R Z7186 u52 52),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3990 u12 12) u76 76),Z7469,(R u65 Z34 65)⟩,⟨Z919,(R (R (R Z4793 u12 12) u76 76) u90 90),Z919,Z919⟩,⟨Z1922,(R Z5321 u90 90),Z1922,Z1922⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6753,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4162 u84 84),(R Z7633 u28 28),(R u7 Z314 7)⟩,⟨(R u71 Z1174 71),(R Z4908 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u106 Z2166 106),(R Z5475 u107 107),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3359,Z6864,Z3359,Z3359⟩⟩,⟨⟨(R u106 Z484 106),Z4356,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1447,(R (R Z5058 u84 84) u86 86),Z1447,Z1447⟩,⟨(R u57 Z2524 57),(R Z5691 u100 100),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3570,Z7002,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z722 7),Z4655,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1649,(R Z5188 u84 84),Z1649,Z1649⟩,⟨(R Z2740 u54 54),Z6331,(R Z2740 u54 54),(R Z2740 u54 54)⟩,⟨Z3783,Z7241,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z4019 u12 12) u76 76),Z7505,(R u98 (R u65 Z70 65) 98)⟩,⟨Z971,(R (R (R Z4817 u12 12) u76 76) u107 107),Z971,Z971⟩,⟨(R u98 Z1962 98),(R Z5365 u90 90),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6782,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4206 u86 86) u100 100),Z7713,(R u71 Z331 71)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u120 120),(R Z4933 u86 86),(R (R (R Z1234 u84 84) u86 86) u120 120),(R (R (R Z1234 u84 84) u86 86) u120 120)⟩,⟨(R u106 Z2280 106),Z5513,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3424,Z6890,Z3424,Z3424⟩⟩,⟨⟨Z615,Z4427,Z615,Z615⟩,⟨(R Z1498 u125 125),(R (R Z5080 u84 84) u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2590,(R Z5791 u107 107),Z2590,Z2590⟩,⟨Z3617,Z7069,Z3617,Z3617⟩⟩,⟨⟨(R Z780 u12 12),(R (R (R Z4734 u12 12) u76 76) u86 86),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5215 u86 86),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R Z2771 u125 125),(R Z6525 u52 52),(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3828,Z7294,Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z164,(R Z4060 u90 90),Z7532,Z164⟩,⟨(R Z1073 u86 86),(R (R (R Z4841 u12 12) u76 76) u100 100),(R Z1073 u86 86),(R Z1073 u86 86)⟩,⟨(R u111 (R u71 Z2018 71) 111),(R Z5399 u90 90),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),(R Z6804 u52 52),(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4248 u86 86),(R Z7759 u28 28),(R u71 Z363 71)⟩,⟨Z1341,Z4968,Z1341,Z1341⟩,⟨(R u62 Z2358 62),Z5600,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3471,Z6919,Z3471,Z3471⟩⟩,⟨⟨Z652,(R Z4495 u100 100),Z652,Z652⟩,⟨Z1580,(R Z5113 u84 84),Z1580,Z1580⟩,⟨(R Z2637 u52 52),Z5828,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3665,(R Z7132 u28 28),Z3665,Z3665⟩⟩,⟨⟨Z811,(R (R (R Z4754 u12 12) u76 76) u84 84),Z811,Z811⟩,⟨Z1770,(R (R Z5250 u86 86) u100 100),Z1770,Z1770⟩,⟨(R u127 Z2866 127),Z6715,(R u127 Z2866 127),(R u127 Z2866 127)⟩,⟨Z3863,Z7328,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3977 u12 12) u76 76) u84 84),Z7398,(R u65 Z22 65)⟩,⟨Z877,(R (R (R Z4778 u12 12) u76 76) u86 86),Z877,Z877⟩,⟨Z1893,(R Z5293 u86 86),Z1893,Z1893⟩,⟨(R u57 Z2946 57),Z6739,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z270,(R (R Z4127 u84 84) u90 90),(R Z7593 u28 28),Z270⟩,⟨(R u7 Z1145 7),(R (R Z4879 u12 12) u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z5446 u100 100),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z3321,Z6835,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z422 65),(R Z4308 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1388,(R Z5024 u107 107),Z1388,Z1388⟩,⟨(R u111 Z2485 111),(R (R Z5674 u100 100) u107 107),(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3530,Z6975,Z3530,Z3530⟩⟩,⟨⟨Z695,Z4624,Z695,Z695⟩,⟨Z1633,(R (R Z5158 u84 84) u107 107),Z1633,Z1633⟩,⟨Z2662,Z6149,Z2662,Z2662⟩,⟨Z3741,Z7204,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3995 u12 12) u76 76),(R Z7481 u52 52),(R u1 Z38 1)⟩,⟨Z938,(R (R Z4799 u12 12) u76 76),Z938,Z938⟩,⟨Z1928,(R (R Z5340 u90 90) u100 100),Z1928,Z1928⟩,⟨(R u57 Z3022 57),Z6759,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4168 u84 84),Z7639,(R u71 Z318 71)⟩,⟨Z1193,(R Z4916 u84 84),Z1193,Z1193⟩,⟨Z2198,Z5481,Z2198,Z2198⟩,⟨Z3376,Z6870,Z3376,Z3376⟩⟩,⟨⟨(R Z514 u12 12),Z4379,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1472 u30 30),(R (R Z5062 u84 84) u86 86),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 Z2542 121),(R Z5723 u107 107),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3591,(R Z7025 u52 52),Z3591,Z3591⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),Z4667,(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1653,(R (R (R Z5196 u86 86) u90 90) u100 100),Z1653,Z1653⟩,⟨Z2748,Z6375,Z2748,Z2748⟩,⟨Z3789,(R Z7252 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4026 u12 12) u76 76),(R Z7512 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z4821 u12 12) u76 76),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1977,(R (R Z5382 u90 90) u107 107),Z1977,Z1977⟩,⟨Z3106,Z6788,Z3106,Z3106⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4219 u86 86) u107 107),(R Z7725 u52 52),(R u7 Z335 7)⟩,⟨(R u57 Z1245 57),(R Z4941 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2313,Z5536,Z2313,Z2313⟩,⟨Z3430,Z6895,Z3430,Z3430⟩⟩,⟨⟨Z625,Z4447,Z625,Z625⟩,⟨(R u126 Z1542 126),(R (R Z5086 u84 84) u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2599,(R Z5800 u107 107),Z2599,Z2599⟩,⟨Z3627,Z7077,Z3627,Z3627⟩⟩,⟨⟨Z788,(R (R Z4738 u12 12) u76 76),Z788,Z788⟩,⟨(R u65 Z1700 65),(R Z5224 u86 86),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2821 u86 86) u120 120),(R (R Z6563 u28 28) u52 52),(R (R Z2821 u86 86) u120 120),(R (R Z2821 u86 86) u120 120)⟩,⟨Z3833,Z7301,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4068,Z7557,(R (R Z190 u84 84) u100 100)⟩,⟨Z1079,(R (R (R Z4845 u12 12) u76 76) u100 100),Z1079,Z1079⟩,⟨(R u111 (R u71 Z2023 71) 111),(R Z5413 u90 90),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z6809,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4260 u90 90),(R (R Z7768 u28 28) u52 52),(R u71 Z367 71)⟩,⟨Z1359,Z4974,Z1359,Z1359⟩,⟨(R Z2370 u42 42),(R Z5619 u107 107),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3491,Z6926,Z3491,Z3491⟩⟩,⟨⟨Z663,Z4523,Z663,Z663⟩,⟨Z1585,(R Z5121 u84 84),Z1585,Z1585⟩,⟨Z2643,Z5841,Z2643,Z2643⟩,⟨Z3674,Z7153,Z3674,Z3674⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R (R Z4759 u12 12) u76 76) u84 84) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1791,(R (R Z5259 u86 86) u107 107),Z1791,Z1791⟩,⟨(R u56 Z2888 56),Z6719,(R u56 Z2888 56),(R u56 Z2888 56)⟩,⟨Z3873,Z7336,Z3873,Z3873⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35065 ok35065)
