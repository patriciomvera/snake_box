import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s35156 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109960491499544) (lf 57349) (lf 57349)) (node (lf 58827831894059) (lf 109963377180726) (lf 58827831894059) (lf 58827831894059)) (node (lf 57730333745221) (lf 1130494775867523092) (lf 57730333745221) (lf 57730333745221)) (node (lf 2007219) (lf 7969687071156861091852) (lf 2007219) (lf 2007219))) (node (node (lf 1155085) (lf 13422911560) (lf 1155085) (lf 1155085)) (node (lf 106114751783085) (lf 1144016568389910586) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916739) (lf 1130525563401519142) (lf 14295916739) (lf 14295916739)) (node (lf 14093884496544902529118) (lf 7231862348601457147924) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 116558232961156) (lf 864791188308672536) (lf 116558232961156) (lf 116558232961156)) (node (lf 105016045559979) (lf 136352864600136) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610379350171) (lf 999880490264281108) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326251) (lf 972878685319921696) (lf 3326251) (lf 3326251))) (node (node (lf 14966579351) (lf 105564659515436) (lf 14966579351) (lf 14966579351)) (node (lf 869299194305118384) (lf 15301689444) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 108203214755541699262988326) (lf 909823890879496240) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3277145) (lf 1071957878195994672) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1597575) (lf 954857688331354156) (lf 1597575) (lf 1597575)) (node (lf 59926403964965) (lf 100062672371766) (lf 59926403964965) (lf 59926403964965)) (node (lf 1044953874296242312) (lf 138001058545686) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 8523817079) (lf 7969732107153134878732) (lf 8523817079) (lf 8523817079))) (node (node (lf 1433739) (lf 1117009264881107028) (lf 1433739) (lf 1433739)) (node (lf 12282388627) (lf 1116994970223198266) (lf 12282388627) (lf 12282388627)) (node (lf 119311307415701) (lf 138001461477438) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260675) (lf 101165002522644) (lf 3260675) (lf 3260675))) (node (node (lf 819742003734659206) (lf 12885426200) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953559213) (lf 981901273845153876) (lf 12953559213) (lf 12953559213)) (node (lf 1810651) (lf 720660611901685786) (lf 1810651) (lf 1810651)) (node (lf 3408183) (lf 7969741127546529169444) (lf 3408183) (lf 3408183))) (node (node (lf 2886000675) (lf 954857685848326188) (lf 2886000675) (lf 2886000675)) (node (lf 15235342531) (lf 1144050653250650218) (lf 15235342531) (lf 15235342531)) (node (lf 136904835899593) (lf 972881982244192318) (lf 136904835899593) (lf 136904835899593)) (node (lf 3539301) (lf 1044943977549987910) (lf 3539301) (lf 3539301)))) (node (node (node (lf 10000343173) (lf 100064886964278) (lf 10000343173) (lf 10000343173)) (node (lf 103915728511117) (lf 100062672502838) (lf 103915728511117) (lf 103915728511117)) (node (lf 14765605004) (lf 1130525562596212762) (lf 14765605004) (lf 14765605004)) (node (lf 206716307161176) (lf 5903633724897170210836) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 9731940489) (lf 15301927012) (lf 9731940489) (lf 9731940489)) (node (lf 105015777091763) (lf 1144019866924793920) (lf 105015777091763) (lf 105015777091763)) (node (lf 103367511432038389123694614) (lf 1130534361642156102) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3326223) (lf 828750302432985110) (lf 3326223) (lf 3326223))) (node (node (lf 981886983751221386) (lf 119852807929880) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 106115691372703) (lf 1117009263874359380) (lf 106115691372703) (lf 106115691372703)) (node (lf 6913040483) (lf 999887087334047776) (lf 6913040483) (lf 6913040483)) (node (lf 3440961) (lf 7969876235535350530084) (lf 3440961) (lf 3440961))) (node (node (lf 368677) (lf 11543593004) (lf 368677) (lf 368677)) (node (lf 14295834821) (lf 138001461084222) (lf 14295834821) (lf 14295834821)) (node (lf 7315693613) (lf 1044946173352017994) (lf 7315693613) (lf 7315693613)) (node (lf 3391859) (lf 8781650082664010203198) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1630343) (lf 102263910350906) (lf 1630343) (lf 1630343)) (node (lf 7449468967) (lf 109963645616186) (lf 7449468967) (lf 7449468967)) (node (lf 14966972615) (lf 134702523777060) (lf 14966972615) (lf 14966972615)) (node (lf 2056411) (lf 8781343814799604269076) (lf 2056411) (lf 2056411))) (node (node (lf 10403111059) (lf 9329000550) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651826838) (lf 116561655005256) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564360392) (lf 720652915320291340) (lf 14564360392) (lf 14564360392)) (node (lf 3391773) (lf 828750302701420570) (lf 3391773) (lf 3391773))) (node (node (lf 4228128799) (lf 139646433312792) (lf 4228128799) (lf 4228128799)) (node (lf 9371806279240076607646) (lf 139646433312854) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 128108474425509) (lf 855775197792813094) (lf 128108474425509) (lf 128108474425509)) (node (lf 3244363) (lf 972878685722574886) (lf 3244363) (lf 3244363))) (node (node (lf 88859811120685952352403462) (lf 102266795671606) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821735768226848774) (lf 1130491476795719692) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1900720) (lf 7010429357724455305228) (lf 1900720) (lf 1900720)) (node (lf 3441021) (lf 8781650087062056714310) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 286739) (lf 5771558923) (lf 286739) (lf 286739)) (node (lf 90068884532267569981440010) (lf 9150485880549023481910) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 110514274869385) (lf 1130507970007253012) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023603) (lf 828750301761896460) (lf 2023603) (lf 2023603))) (node (node (lf 11610988677) (lf 1117002668079775816) (lf 11610988677) (lf 11610988677)) (node (lf 12953460909) (lf 981886980462428218) (lf 12953460909) (lf 12953460909)) (node (lf 981901281160872082) (lf 1130507971483648042) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 140204310388959) (lf 8191093040436098662420) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 47830836387863) (lf 1026920777309929496) (lf 47830836387863) (lf 47830836387863)) (node (lf 103916399583387) (lf 9371972920119112007752) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610245066907) (lf 738672811387944982) (lf 122610245066907) (lf 122610245066907)) (node (lf 3457325) (lf 882793493264105504) (lf 3457325) (lf 3457325))) (node (node (lf 4362346521) (lf 7822320301741961707564) (lf 4362346521) (lf 4362346521)) (node (lf 869298094524989600) (lf 16643981414) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 57731273498697) (lf 104465953783870) (lf 57731273498697) (lf 57731273498697)) (node (lf 3490139) (lf 104465953325118) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1335443) (lf 11543830572) (lf 1335443) (lf 1335443)) (node (lf 11068262641749675245580) (lf 981884781170737206) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12175328513094792527882) (lf 1130525562327777302) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8523800679) (lf 7453232280287582666764) (lf 8523800679) (lf 8523800679))) (node (node (lf 1695879) (lf 1138774) (lf 1695879) (lf 1695879)) (node (lf 20669939748) (lf 109964048269376) (lf 20669939748) (lf 20669939748)) (node (lf 9002984002601856041108) (lf 134705745166440) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3449251) (lf 1071957876316946452) (lf 3449251) (lf 3449251))) (node (node (lf 48930482233365) (lf 954873077803057176) (lf 48930482233365) (lf 48930482233365)) (node (lf 69823350956091) (lf 125358553464916) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825364418639) (lf 855768600723046426) (lf 69825364418639) (lf 69825364418639)) (node (lf 3391803) (lf 828759099465662500) (lf 3391803) (lf 3391803))) (node (node (lf 11476967587) (lf 981879282807259180) (lf 11476967587) (lf 11476967587)) (node (lf 1613893) (lf 137998776729622) (lf 1613893) (lf 1613893)) (node (lf 61030211084331) (lf 909834885995774020) (lf 61030211084331) (lf 61030211084331)) (node (lf 3457383) (lf 999917876880851032) (lf 3457383) (lf 3457383)))) (node (node (node (lf 11074117765) (lf 100064618659894) (lf 11074117765) (lf 11074117765)) (node (lf 846773498580123788) (lf 1144014369366818870) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5436465227) (lf 1130493677161185312) (lf 5436465227) (lf 5436465227)) (node (lf 136905775325369) (lf 675621313334919188) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 11879456905) (lf 835595) (lf 11879456905) (lf 11879456905)) (node (lf 135802505339063) (lf 9371927879724791709760) (lf 135802505339063) (lf 135802505339063)) (node (lf 48934106603545) (lf 1130534361910591562) (lf 48934106603545) (lf 48934106603545)) (node (lf 3277079) (lf 7969741119849947774998) (lf 3277079) (lf 3277079))) (node (node (lf 6241394715) (lf 7114244120) (lf 6241394715) (lf 6241394715)) (node (lf 105015911309487) (lf 119853613269078) (lf 105015911309487) (lf 105015911309487)) (node (lf 15369789603) (lf 792723703497883684) (lf 15369789603) (lf 15369789603)) (node (lf 3178821) (lf 8560181053094384680996) (lf 3178821) (lf 3178821))) (node (node (lf 6778363941) (lf 1026915280154820652) (lf 6778363941) (lf 6778363941)) (node (lf 125907571875973) (lf 16845439056) (lf 125907571875973) (lf 125907571875973)) (node (lf 69826438324303) (lf 999917873659625560) (lf 69826438324303) (lf 69826438324303)) (node (lf 3375481) (lf 8560181070686570725444) (lf 3375481) (lf 3375481)))) (node (node (node (lf 109960357789828) (lf 102263910383674) (lf 109960357789828) (lf 109960357789828)) (node (lf 12819243183) (lf 9150485882748046737466) (lf 12819243183) (lf 12819243183)) (node (lf 1513254010252492816) (lf 137999715794980) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 893021) (lf 828750302298767380) (lf 893021) (lf 893021))) (node (node (lf 14161240211) (lf 139647305891946) (lf 14161240211) (lf 14161240211)) (node (lf 136352328261814) (lf 9371900862525073948744) (lf 136352328261814) (lf 136352328261814)) (node (lf 136354006204616) (lf 693635715602530324) (lf 136354006204616) (lf 136354006204616)) (node (lf 3178785) (lf 7969714100451206758426) (lf 3178785) (lf 3178785))) (node (node (lf 6375596059) (lf 8412535047308448284716) (lf 6375596059) (lf 6375596059)) (node (lf 175926223028256) (lf 14630600794) (lf 175926223028256) (lf 175926223028256)) (node (lf 1099005867797004452) (lf 91268592566310) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3211601) (lf 8191210143922015158310) (lf 3211601) (lf 3211601))) (node (node (lf 100067236438150) (lf 9150422830154240180278) (lf 100067236438150) (lf 100067236438150)) (node (lf 109964519030918) (lf 1130507969470382092) (lf 109964519030918) (lf 109964519030918)) (node (lf 974899) (lf 666609716033650700) (lf 974899) (lf 974899)) (node (lf 3359103) (lf 1044957166320730192) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1106053) (lf 1138712) (lf 1106053) (lf 1106053)) (node (lf 783720904639398026) (lf 116560447045686) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 128107668906181) (lf 1103509461987557396) (lf 128107668906181) (lf 128107668906181)) (node (lf 1859795) (lf 7453205258689818394636) (lf 1859795) (lf 1859795))) (node (node (lf 647215) (lf 1026937272333533268) (lf 647215) (lf 647215)) (node (lf 1466419) (lf 12483084346) (lf 1466419) (lf 1466419)) (node (lf 12544200348022960848916) (lf 138000118448170) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1148555360443678942) (lf 747678907372978196) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 84023517546404981246148614) (lf 864793387331960856) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 102816351084699) (lf 1117002666804592712) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956933029609626) (lf 101165137199126) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326257) (lf 7969885240535582031904) (lf 3326257) (lf 3326257))) (node (node (lf 12886220958) (lf 900814490319781932) (lf 12886220958) (lf 12886220958)) (node (lf 5033746499) (lf 139654620758136) (lf 5033746499) (lf 5033746499)) (node (lf 7047274569) (lf 12349145168) (lf 7047274569) (lf 7047274569)) (node (lf 3318163) (lf 891820490707484740) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1089541) (lf 94565113888779) (lf 1089541) (lf 1089541)) (node (lf 97318390292645) (lf 125356540198966) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698504387) (lf 1130494776270176282) (lf 14698504387) (lf 14698504387)) (node (lf 7986798647) (lf 828759097855049740) (lf 7986798647) (lf 7986798647))) (node (node (lf 7600842271574581133446) (lf 136348770959446) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1499191) (lf 116561118134336) (lf 1499191) (lf 1499191)) (node (lf 52232775720983) (lf 138001460625470) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178765) (lf 891794095449096212) (lf 3178765) (lf 3178765))) (node (node (lf 6107389979) (lf 109958276907032) (lf 6107389979) (lf 6107389979)) (node (lf 96111964126363120197550110) (lf 139652204838996) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 140202699612367) (lf 738678308946083872) (lf 140202699612367) (lf 140202699612367)) (node (lf 3522875) (lf 855785095276511268) (lf 3522875) (lf 3522875))) (node (node (lf 12013854883) (lf 94565114232876) (lf 12013854883) (lf 12013854883)) (node (lf 55531042021381) (lf 137999447818272) (lf 55531042021381) (lf 55531042021381)) (node (lf 58830516477995) (lf 1044942874817134660) (lf 58830516477995) (lf 58830516477995)) (node (lf 3391851) (lf 1071984267011932264) (lf 3391851) (lf 3391851)))) (node (node (node (lf 13221798021) (lf 1116992772475125814) (lf 13221798021) (lf 13221798021)) (node (lf 3288719403) (lf 8043645209526441345082) (lf 3288719403) (lf 3288719403)) (node (lf 5302214727) (lf 138001058627616) (lf 5302214727) (lf 5302214727)) (node (lf 1121531563521802424) (lf 6272586620770541846548) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1543675923) (lf 16644104312) (lf 1543675923) (lf 1543675923)) (node (lf 105015642841239) (lf 136352327729216) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426865737) (lf 1044953869060997208) (lf 66526426865737) (lf 66526426865737)) (node (lf 3490073) (lf 999900282413105174) (lf 3490073) (lf 3490073))) (node (node (lf 6241394701) (lf 15301640216) (lf 6241394701) (lf 6241394701)) (node (lf 140200551866527) (lf 868438) (lf 140200551866527) (lf 140200551866527)) (node (lf 57731139018789) (lf 891802895300214820) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162439) (lf 8781695104366632828964) (lf 3162439) (lf 3162439))) (node (node (lf 94569074278532) (lf 1116987273641771052) (lf 94569074278532) (lf 94569074278532)) (node (lf 125908377182341) (lf 134705744773224) (lf 125908377182341) (lf 125908377182341)) (node (lf 17114718415) (lf 5534689831825006821388) (lf 17114718415) (lf 17114718415)) (node (lf 3473785) (lf 8560262135479863541828) (lf 3473785) (lf 3473785)))) (node (node (node (lf 106507) (lf 12885426187) (lf 106507) (lf 106507)) (node (lf 16040452267) (lf 954865382698156090) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 1130496976098770982) (lf 1728595) (lf 1728595)) (node (lf 2007261) (lf 7453205263087864905748) (lf 2007261) (lf 2007261))) (node (node (lf 204821) (lf 94563771711512) (lf 204821) (lf 204821)) (node (lf 1531963) (lf 1144024264971305032) (lf 1531963) (lf 1531963)) (node (lf 52232909905995) (lf 792714907404861460) (lf 52232909905995) (lf 52232909905995)) (node (lf 3309863) (lf 8560262112390119358490) (lf 3309863) (lf 3309863))) (node (node (lf 10805829787) (lf 9371765739143089799212) (lf 10805829787) (lf 10805829787)) (node (lf 106115691421857) (lf 1026940568922259546) (lf 106115691421857) (lf 106115691421857)) (node (lf 57731273482311) (lf 1071947979906990118) (lf 57731273482311) (lf 57731273482311)) (node (lf 3391829) (lf 8781559997477323096102) (lf 3391829) (lf 3391829))) (node (node (lf 7046832167) (lf 864791189785149494) (lf 7046832167) (lf 7046832167)) (node (lf 44535120453701) (lf 1130485979774369812) (lf 44535120453701) (lf 44535120453701)) (node (lf 811091) (lf 8781316788803793485836) (lf 811091) (lf 811091)) (lf 3473791)))) (node (node (node (node (lf 1597573) (lf 7113736199) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 9150539923744552026166) (lf 1417261) (lf 1417261)) (node (lf 1044953874296258756) (lf 1130491477466808342) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 2040053) (lf 6272631652368769122316) (lf 2040053) (lf 2040053))) (node (node (lf 1302673) (lf 116557561512020) (lf 1302673) (lf 1302673)) (node (lf 417811) (lf 1026922976736215098) (lf 417811) (lf 417811)) (node (lf 119311307530389) (lf 138001058758704) (lf 119311307530389) (lf 119311307530389)) (node (lf 3162371) (lf 7969786154746709934100) (lf 3162371) (lf 3162371))) (node (node (lf 819742003734659206) (lf 102261695397912) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9224218816401005428890) (lf 116555346788436) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6241869909) (lf 82472499544086) (lf 6241869909) (lf 6241869909)) (node (lf 3473717) (lf 1044923081460154400) (lf 3473717) (lf 3473717))) (node (node (lf 1335331) (lf 954857684774584364) (lf 1335331) (lf 1335331)) (node (lf 14161584323) (lf 9372063007504822370404) (lf 14161584323) (lf 14161584323)) (node (lf 8121032777) (lf 130854232850542) (lf 8121032777) (lf 8121032777)) (node (lf 3391845) (lf 1071964475802632260) (lf 3391845) (lf 3391845)))) (node (node (node (lf 2483200005) (lf 954863185621057590) (lf 2483200005) (lf 2483200005)) (node (lf 95119232770189) (lf 139650191573046) (lf 95119232770189) (lf 95119232770189)) (node (lf 14832722061) (lf 1130507970409906202) (lf 14832722061) (lf 14832722061)) (node (lf 17114783927) (lf 8560181039900245147660) (lf 17114783927) (lf 17114783927))) (node (node (lf 5435957261) (lf 119855827959898) (lf 5435957261) (lf 5435957261)) (node (lf 65425170161703) (lf 9150539929242110165056) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232641372183) (lf 1130534361105285182) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211535) (lf 1044916484390387732) (lf 3211535) (lf 3211535))) (node (node (lf 120409073868947) (lf 14227767320) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691405495) (lf 9371972926716181774420) (lf 106115691405495) (lf 106115691405495)) (node (lf 139652943790238) (lf 855771899257929760) (lf 139652943790238) (lf 139652943790238)) (node (lf 3309887) (lf 999900283352629284) (lf 3309887) (lf 3309887))) (node (node (lf 8338730055520019054755) (lf 981879283612598316) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907571876035) (lf 138000118906922) (lf 125907571876035) (lf 125907571876035)) (node (lf 109412288167125515646877738) (lf 999907978054975558) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3309935) (lf 891817185193279550) (lf 3309935) (lf 3309935)))) (node (node (node (lf 581639) (lf 12483354682) (lf 581639) (lf 581639)) (node (lf 3154468903) (lf 9150449853951027707962) (lf 3154468903) (lf 3154468903)) (node (lf 7449731143) (lf 1130525562998865952) (lf 7449731143) (lf 7449731143)) (node (lf 1007723) (lf 7305604288900155785236) (lf 1007723) (lf 1007723))) (node (node (lf 10134659219) (lf 17046683659) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 105560230641728) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691760790363645214744) (lf 1130534363923857512) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3277083) (lf 999881586957221910) (lf 3277083) (lf 3277083))) (node (node (lf 1279072873855746060) (lf 17046683672) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 9371810785588751548590) (lf 125351439925334) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 13134550210374361710628) (lf 1044925282631090212) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3293511) (lf 882806693175001126) (lf 3293511) (lf 3293511))) (node (node (lf 125355869642884) (lf 9372062976718496792620) (lf 125355869642884) (lf 125355869642884)) (node (lf 47834058006599) (lf 666609718919331852) (lf 47834058006599) (lf 47834058006599)) (node (lf 1949928) (lf 6124985642184786214924) (lf 1949928) (lf 1949928)) (node (lf 3219847) (lf 999907975236288582) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1155211) (lf 954873081225707592) (lf 1155211) (lf 1155211)) (node (lf 1450033) (lf 1026922976333447226) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 1130507971215212582) (lf 6107619411) (lf 6107619411)) (node (lf 2089087) (lf 8781370836397368541204) (lf 2089087) (lf 2089087))) (node (node (lf 696341) (lf 94564845453336) (lf 696341) (lf 696341)) (node (lf 32439015923739) (lf 9371927884122838220872) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584825608357357961242) (lf 891794099207192596) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3195179) (lf 855785095008075808) (lf 3195179) (lf 3195179))) (node (node (lf 10671579287) (lf 102266124582956) (lf 10671579287) (lf 10671579287)) (node (lf 106115557171377) (lf 1144034160576086106) (lf 106115557171377) (lf 106115557171377)) (node (lf 65428391780423) (lf 909820592344612906) (lf 65428391780423) (lf 65428391780423)) (node (lf 3539285) (lf 8560262121186212380714) (lf 3539285) (lf 3539285))) (node (node (lf 162734700625958) (lf 864791191127326774) (lf 162734700625958) (lf 162734700625958)) (node (lf 57729796874311) (lf 1130491477332590612) (lf 57729796874311) (lf 57729796874311)) (node (lf 2023669) (lf 828747003226963980) (lf 2023669) (lf 2023669)) (lf 100064886702104))))) (node (node (node (node (node (lf 155659) (lf 116553869885451) (lf 155659) (lf 155659)) (node (lf 90067113590792198824411146) (lf 8412616117599299239990) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57730333810761) (lf 1130496974890811412) (lf 57730333810761) (lf 57730333810761)) (node (lf 2056439) (lf 6051252709085342334988) (lf 2056439) (lf 2056439))) (node (node (lf 9887652990688889487364) (lf 109960223309896) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879702701) (lf 119859250413626) (lf 11879702701) (lf 11879702701)) (node (lf 14295916691) (lf 1130534359494672422) (lf 14295916691) (lf 14295916691)) (node (lf 14093884496544902529086) (lf 7305649324896429572116) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14228299908) (lf 954863182198259736) (lf 14228299908) (lf 14228299908)) (node (lf 105016045559963) (lf 139651399532616) (lf 105016045559963) (lf 105016045559963)) (node (lf 121510733439131) (lf 1044916486538067988) (lf 121510733439131) (lf 121510733439131)) (node (lf 3375405) (lf 999900283084193824) (lf 3375405) (lf 3375405))) (node (node (lf 14966841503) (lf 8412580083304722071596) (lf 14966841503) (lf 14966841503)) (node (lf 869299194305118368) (lf 136354743648356) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 108203214782563297027211302) (lf 96766150705200) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3359067) (lf 8560181059691454447664) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1204363) (lf 94567328825388) (lf 1204363) (lf 1204363)) (node (lf 26941055082509) (lf 1116992771199778870) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 1130507970141470742) (lf 1663051) (lf 1663051)) (node (lf 8121147495) (lf 8560027917512914272268) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695883) (lf 119856096297046) (lf 1695883) (lf 1695883)) (node (lf 12550824099) (lf 1144016568390074426) (lf 12550824099) (lf 12550824099)) (node (lf 121510330671253) (lf 16845832272) (lf 121510330671253) (lf 121510330671253)) (node (lf 3318163) (lf 972878684514615316) (lf 3318163) (lf 3318163))) (node (node (lf 18143619768341) (lf 1026926274868150296) (lf 18143619768341) (lf 18143619768341)) (node (lf 105565801365676) (lf 981901274113589332) (lf 105565801365676) (lf 105565801365676)) (node (lf 1810645) (lf 738675010411200538) (lf 1810645) (lf 1810645)) (node (lf 3424567) (lf 828755800930730020) (lf 3424567) (lf 3424567))) (node (node (lf 3422871587) (lf 954857686116761644) (lf 3422871587) (lf 3422871587)) (node (lf 14161633475) (lf 137998105640972) (lf 14161633475) (lf 14161633475)) (node (lf 16712016073) (lf 1044939576282251326) (lf 16712016073) (lf 16712016073)) (node (lf 3359079) (lf 1071965575314260038) (lf 3359079) (lf 3359079)))) (node (node (node (lf 11074084997) (lf 12214919222) (lf 11074084997) (lf 11074084997)) (node (lf 103915460010125) (lf 1116992771199909942) (lf 103915460010125) (lf 103915460010125)) (node (lf 120959836651660) (lf 1103509462390210586) (lf 120959836651660) (lf 120959836651660)) (node (lf 206716307046488) (lf 6272568606372032331796) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 10805715085) (lf 15301640203) (lf 10805715085) (lf 10805715085)) (node (lf 101717107957927) (lf 119859653066816) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777753) (lf 138002265931850) (lf 1777753) (lf 1777753)) (node (lf 3162391) (lf 828752501456273430) (lf 3162391) (lf 3162391))) (node (node (lf 8043618172539877081226) (lf 704536) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 140200686117047) (lf 1144030862041235540) (lf 140200686117047) (lf 140200686117047)) (node (lf 7181475939) (lf 1044923083607834656) (lf 7181475939) (lf 7181475939)) (node (lf 3473729) (lf 891802891542118436) (lf 3473729) (lf 3473729))) (node (node (lf 6778363941) (lf 136350985551916) (lf 6778363941) (lf 6778363941)) (node (lf 15369576645) (lf 138001863737412) (lf 15369576645) (lf 15369576645)) (node (lf 1957999) (lf 118756383326288) (lf 1957999) (lf 1957999)) (node (lf 3424627) (lf 891820483728162884) (lf 3424627) (lf 3424627)))) (node (node (node (lf 79174032212100) (lf 102261695397895) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449600047) (lf 8412616119798322495546) (lf 7449600047) (lf 7449600047)) (node (lf 16040714439) (lf 138001058660388) (lf 16040714439) (lf 16040714439)) (node (lf 2056379) (lf 6051252713483388846100) (lf 2056379) (lf 2056379))) (node (node (lf 12013723795) (lf 136348770959462) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 954873079011115080) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16644776148) (lf 747674513084563468) (lf 16644776148) (lf 16644776148)) (node (lf 3440925) (lf 7231844337501482516506) (lf 3440925) (lf 3440925))) (node (node (lf 6375612447) (lf 7379517379178834346028) (lf 6375612447) (lf 6375612447)) (node (lf 1581121) (lf 1144050653250650198) (lf 1581121) (lf 1581121)) (node (lf 125909316706469) (lf 882796795557085222) (lf 125909316706469) (lf 125909316706469)) (node (lf 3293515) (lf 999900283486847014) (lf 3293515) (lf 3293515))) (node (node (lf 819750800901554310) (lf 8412553067204515938358) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217821735768159698950) (lf 1130494775330652172) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1007735) (lf 7231790286609372577804) (lf 1007735) (lf 1007735)) (node (lf 3473789) (lf 8560262138778398425162) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 548883) (lf 119856096296984) (lf 548883) (lf 548883)) (node (lf 96218878664867) (lf 9371846809433940754486) (lf 96218878664867) (lf 96218878664867)) (node (lf 128107668906183) (lf 1103500665894404116) (lf 128107668906183) (lf 128107668906183)) (node (lf 2056419) (lf 7010483400919983849484) (lf 2056419) (lf 2056419))) (node (node (lf 774698310208405636) (lf 116557561380948) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879686289) (lf 9150566947541339553850) (lf 11879686289) (lf 11879686289)) (node (lf 48933972254741) (lf 1130511270018580522) (lf 48933972254741) (lf 48933972254741)) (node (lf 140204310388927) (lf 8560027921910960783380) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 47832447000599) (lf 100062403674136) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015911276715) (lf 109958277152840) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245001371) (lf 747680010642702358) (lf 122610245001371) (lf 122610245001371)) (node (lf 3506477) (lf 8191237162221244547104) (lf 3506477) (lf 3506477))) (node (node (lf 10625612834976808763408) (lf 900814489246040108) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1597507) (lf 17046683750) (lf 1597507) (lf 1597507)) (node (lf 7047274597) (lf 107764488667204) (lf 7047274597) (lf 7047274597)) (node (lf 3539291) (lf 972881985465417790) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1597587) (lf 11543085067) (lf 1597587) (lf 1597587)) (node (lf 11068532859376786292772) (lf 981884781439172662) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 99740291233317385788735498) (lf 1130534358420930582) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8523800663) (lf 828755799320117260) (lf 8523800663) (lf 8523800663))) (node (node (lf 1433759) (lf 9060532310) (lf 1433759) (lf 1433759)) (node (lf 20669939732) (lf 900825485436059712) (lf 20669939732) (lf 20669939732)) (node (lf 9003002017000365523092) (lf 138004682702958) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3514795) (lf 7969849205141493235732) (lf 3514795) (lf 3514795))) (node (node (lf 1261056275853262868) (lf 13422362648) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 69823350956087) (lf 14227914836) (lf 69823350956087) (lf 69823350956087)) (node (lf 12913148743045081579550) (lf 882790198487318554) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3440955) (lf 7305703376888051138596) (lf 3440955) (lf 3440955))) (node (node (lf 12013838499) (lf 11543429164) (lf 12013838499) (lf 12013838499)) (node (lf 55530236715075) (lf 134700510281754) (lf 55530236715075) (lf 55530236715075)) (node (lf 59930564976683) (lf 107761266982980) (lf 59930564976683) (lf 59930564976683)) (node (lf 3539303) (lf 1044953873154637912) (lf 3539303) (lf 3539303)))) (node (node (node (lf 13221601413) (lf 100064887095350) (lf 13221601413) (lf 13221601413)) (node (lf 846771849111306380) (lf 9372062982216054931510) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5436465223) (lf 1130494776672829472) (lf 5436465223) (lf 5436465223)) (node (lf 136904835801273) (lf 7969669061156398088212) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 11879587985) (lf 1106026) (lf 11879587985) (lf 11879587985)) (node (lf 101717107859607) (lf 125357211287616) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426882121) (lf 138003608223824) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293463) (lf 8560036930209727168534) (lf 3293463) (lf 3293463))) (node (node (lf 1812111373) (lf 136347495612440) (lf 1812111373) (lf 1812111373)) (node (lf 105015911309471) (lf 1117012562409111638) (lf 105015911309471) (lf 105015911309471)) (node (lf 125359560868002) (lf 101166076723236) (lf 125359560868002) (lf 125359560868002)) (node (lf 3195205) (lf 972867685371740196) (lf 3195205) (lf 3195205))) (node (node (lf 6778298373) (lf 9150611975841031946284) (lf 6778298373) (lf 6778298373)) (node (lf 15369674949) (lf 134704671031384) (lf 15369674949) (lf 15369674949)) (node (lf 13503516619794991923246) (lf 1044953869933412440) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3408249) (lf 972885277557784644) (lf 3408249) (lf 3408249)))) (node (node (node (lf 109960827576454) (lf 1116994971498381370) (lf 109960827576454) (lf 109960827576454)) (node (lf 16040468655) (lf 9371846811632964010042) (lf 16040468655) (lf 16040468655)) (node (lf 184723389923344) (lf 1130525563267301412) (lf 184723389923344) (lf 184723389923344)) (node (lf 208915397443676) (lf 7010483405318030360596) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 7748434236364146507923) (lf 819749693805658136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16644513974) (lf 13422477384) (lf 16644513974) (lf 16644513974)) (node (lf 1794139) (lf 720657313366802452) (lf 1794139) (lf 1794139)) (node (lf 3211559) (lf 828753601236353050) (lf 3211559) (lf 3211559))) (node (node (lf 4228112407) (lf 819749697026965548) (lf 4228112407) (lf 4228112407)) (node (lf 175926222913568) (lf 136354072559706) (lf 175926222913568) (lf 175926222913568)) (node (lf 9003056068993060733092) (lf 972868788104658982) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3244369) (lf 8560145025396877279270) (lf 3244369) (lf 3244369))) (node (node (lf 819750800901554310) (lf 9371783759039157452854) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 113263121064070) (lf 1130525561656688652) (lf 113263121064070) (lf 113263121064070)) (node (lf 1007715) (lf 7969660049559096819724) (lf 1007715) (lf 1007715)) (node (lf 3383707) (lf 8560289168072744091736) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138821) (lf 125353654517784) (lf 1138821) (lf 1138821)) (node (lf 837765199746654346) (lf 8412670160794827784246) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 119310502109321) (lf 1130531059751780372) (lf 119310502109321) (lf 119310502109321)) (node (lf 1859763) (lf 720652911562194956) (lf 1859763) (lf 1859763))) (node (node (lf 81605370723245044590002182) (lf 1026937269984591883) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 450611) (lf 12483117114) (lf 450611) (lf 450611)) (node (lf 12544200349672429617172) (lf 1130525563669954602) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1148555360443678910) (lf 7969741118750436147220) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 84023517546408279848181766) (lf 900822184887795736) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9224227824150620029098) (lf 9372062992111659581512) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224362949183415074970) (lf 855766401699790870) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3375413) (lf 8560181050895361425440) (lf 3375413) (lf 3375413))) (node (node (lf 105563922088080) (lf 900814490588217388) (lf 105563922088080) (lf 105563922088080)) (node (lf 5570617411) (lf 1117018059967348836) (lf 5570617411) (lf 5570617411)) (node (lf 66527500738633) (lf 118759604944984) (lf 66527500738633) (lf 66527500738633)) (node (lf 3342687) (lf 107764488208452) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1409392645) (lf 1116987274916986924) (lf 1409392645) (lf 1409392645)) (node (lf 103915728511147) (lf 12214648886) (lf 103915728511147) (lf 103915728511147)) (node (lf 981897982089117834) (lf 1130496975293464602) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7986667575) (lf 7969786150348663422988) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187857) (lf 14630469643) (lf 1187857) (lf 1187857)) (node (lf 34638307680295) (lf 8412670166292385923136) (lf 34638307680295) (lf 34638307680295)) (node (lf 48934106488855) (lf 1130522266477199422) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195149) (lf 7969885233938512265236) (lf 3195149) (lf 3195149))) (node (node (lf 50031738740763) (lf 1117002666804314136) (lf 50031738740763) (lf 50031738740763)) (node (lf 96114251527134608856825886) (lf 1026937270118940756) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 140202699612319) (lf 747685508200841248) (lf 140202699612319) (lf 140202699612319)) (node (lf 3211583) (lf 891813892295540772) (lf 3211583) (lf 3211583))) (node (node (lf 15235080355) (lf 1116987273641639980) (lf 15235080355) (lf 15235080355)) (node (lf 11953868501719538221060) (lf 134701181370404) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 109412288176133265261609034) (lf 909835985507401798) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3441003) (lf 7305793463174249873470) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1105927) (lf 954865384912748602) (lf 1105927) (lf 1105927)) (node (lf 3288719399) (lf 105565599039546) (lf 3288719399) (lf 3288719399)) (node (lf 6375989323) (lf 1130507970812559392) (lf 6375989323) (lf 6375989323)) (node (lf 1121530463204868280) (lf 828747003763834900) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1812111379) (lf 16643981323) (lf 1812111379) (lf 1812111379)) (node (lf 105015642742935) (lf 139650862661696) (lf 105015642742935) (lf 105015642742935)) (node (lf 48933972287513) (lf 1130534362850115672) (lf 48933972287513) (lf 48933972287513)) (node (lf 3522841) (lf 8560145016600784257046) (lf 3522841) (lf 3522841))) (node (node (lf 1279072873855795220) (lf 835608) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 140200551833775) (lf 16643981398) (lf 140200551833775) (lf 140200551833775)) (node (lf 59930162274341) (lf 909817293809729572) (lf 59930162274341) (lf 59930162274341)) (node (lf 3211591) (lf 828755801064947750) (lf 3211591) (lf 3211591))) (node (node (lf 125355869642914) (lf 1144008871808647212) (lf 125355869642914) (lf 125355869642914)) (node (lf 8412670170696942895236) (lf 138004279656552) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 17114718383) (lf 5682263784414951669772) (lf 17114718383) (lf 17114718383)) (node (lf 3506553) (lf 8560289157077627813956) (lf 3506553) (lf 3506553)))) (node (node (node (lf 221195) (lf 1026926277485690944) (lf 221195) (lf 221195)) (node (lf 12819226791) (lf 9371900854828492554298) (lf 12819226791) (lf 12819226791)) (node (lf 5839167571) (lf 134702523793446) (lf 5839167571) (lf 5839167571)) (node (lf 2007229) (lf 720657309608706068) (lf 2007229) (lf 2007229))) (node (node (lf 5704458261) (lf 981879282806915096) (lf 5704458261) (lf 5704458261)) (node (lf 34638576115755) (lf 119860189937736) (lf 34638576115755) (lf 34638576115755)) (node (lf 52232909840411) (lf 101165002981396) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375401) (lf 828752502127362080) (lf 3375401) (lf 3375401))) (node (node (lf 10805829783) (lf 7084387488397454164012) (lf 10805829783) (lf 10805829783)) (node (lf 106115691389105) (lf 9150612001129799385178) (lf 106115691389105) (lf 106115691389105)) (node (lf 61029942616135) (lf 792727002032767018) (lf 61029942616135) (lf 61029942616135)) (node (lf 3424597) (lf 8560262118987189125158) (lf 3424597) (lf 3424597))) (node (node (lf 7046832165) (lf 8043645207327418089526) (lf 7046832165) (lf 7046832165)) (node (lf 48933166964805) (lf 1130488178797658132) (lf 48933166964805) (lf 48933166964805)) (node (lf 811059) (lf 6051225687487578062860) (lf 811059) (lf 811059)) (lf 3539327)))) (node (node (node (node (lf 1138823) (lf 7113736203) (lf 1138823) (lf 1138823)) (node (lf 26941055131685) (lf 981884780365398070) (lf 26941055131685) (lf 26941055131685)) (node (lf 972888033719779464) (lf 1130493676490096662) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2007269) (lf 828752500785184780) (lf 2007269) (lf 2007269))) (node (node (lf 1433745) (lf 116557293109332) (lf 1433745) (lf 1433745)) (node (lf 3959873587) (lf 102261695758394) (lf 3959873587) (lf 3959873587)) (node (lf 117112149942421) (lf 1130507971886301232) (lf 117112149942421) (lf 117112149942421)) (node (lf 3187075) (lf 855785094202769428) (lf 3187075) (lf 3187075))) (node (node (lf 86871553228934) (lf 1144016568389681176) (lf 86871553228934) (lf 86871553228934)) (node (lf 9224227823600260169882) (lf 1117009263874195540) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 761947) (lf 972859992011636758) (lf 761947) (lf 761947)) (node (lf 3506485) (lf 8560262115688654241824) (lf 3506485) (lf 3506485))) (node (node (lf 2617548835) (lf 8043735273822407524396) (lf 2617548835) (lf 2617548835)) (node (lf 15235326147) (lf 136347495776358) (lf 15235326147) (lf 15235326147)) (node (lf 13282196222757368004680) (lf 891817188951375934) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3424613) (lf 108863999836230) (lf 3424613) (lf 3424613)))) (node (node (node (lf 4630683653) (lf 954863182198259723) (lf 4630683653) (lf 4630683653)) (node (lf 103915460059277) (lf 1026920777444524086) (lf 103915460059277) (lf 103915460059277)) (node (lf 14832672909) (lf 1130512368456482842) (lf 14832672909) (lf 14832672909)) (node (lf 2039929) (lf 7969903243938975268876) (lf 2039929) (lf 2039929))) (node (node (lf 3288604689) (lf 119856096395354) (lf 3288604689) (lf 3288604689)) (node (lf 11437512784544503578662) (lf 981890277923536960) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 65426780905495) (lf 1130514570432561222) (lf 65426780905495) (lf 65426780905495)) (node (lf 3244303) (lf 8560262109091584475156) (lf 3244303) (lf 3244303))) (node (node (lf 837756402512576650) (lf 1026937269984591896) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115691405487) (lf 116555346919508) (lf 106115691405487) (lf 106115691405487)) (node (lf 139652943691934) (lf 891800696276959264) (lf 139652943691934) (lf 139652943691934)) (node (lf 3350935) (lf 1071957877390688292) (lf 3350935) (lf 3350935))) (node (node (lf 1351717) (lf 981879283881033772) (lf 1351717) (lf 1351717)) (node (lf 14295802051) (lf 138000521560112) (lf 14295802051) (lf 14295802051)) (node (lf 109412288176132714901618730) (lf 1044943974328762438) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3342703) (lf 7969885257028256448574) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1122439) (lf 12483387450) (lf 1122439) (lf 1122439)) (node (lf 4228243499) (lf 9371810782835944980538) (lf 4228243499) (lf 4228243499)) (node (lf 13893198023) (lf 1103509462792863776) (lf 13893198023) (lf 13893198023)) (node (lf 1007707) (lf 7453178241490100633620) (lf 1007707) (lf 1007707))) (node (node (lf 10403094675) (lf 125353654534244) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 1144019866924924992) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691900403601361141784) (lf 666609719791747084) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3293467) (lf 6051252716781923729434) (lf 3293467) (lf 3293467))) (node (node (lf 1302559) (lf 125351171489816) (lf 1302559) (lf 1302559)) (node (lf 9371810785588751548574) (lf 7114375254) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 13134568224772871192612) (lf 765703205245239334) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3342663) (lf 891813892429758502) (lf 3342663) (lf 3342663))) (node (node (lf 1368103) (lf 7379535399074901999670) (lf 1368103) (lf 1368103)) (node (lf 56630687899719) (lf 1130484879725854732) (lf 56630687899719) (lf 56630687899719)) (node (lf 15973810352) (lf 6272559594774731063308) (lf 15973810352) (lf 15973810352)) (node (lf 3375485) (lf 1044943972181082182) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1269899) (lf 109960223178824) (lf 1269899) (lf 1269899)) (node (lf 4362477615) (lf 102261427191866) (lf 4362477615) (lf 4362477615)) (node (lf 6107586627) (lf 1130512369261789222) (lf 6107586627) (lf 6107586627)) (node (lf 69826975227967) (lf 6125057704176870785044) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 10000416900) (lf 94565113888792) (lf 10000416900) (lf 10000416900)) (node (lf 11585104751532957909034) (lf 125357748158536) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 104576584816600607743361050) (lf 909808497716707348) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3244331) (lf 882806692772347936) (lf 3244331) (lf 3244331))) (node (node (lf 12819095707) (lf 837764095804915756) (lf 12819095707) (lf 12819095707)) (node (lf 106115557171361) (lf 1117012562409242714) (lf 106115557171361) (lf 106115557171361)) (node (lf 61029808136231) (lf 1071950178930245674) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359063) (lf 891813893100847152) (lf 3359063) (lf 3359063))) (node (node (lf 162734700625956) (lf 9150449851752004452406) (lf 162734700625956) (lf 162734700625956)) (node (lf 57730333745223) (lf 1103472078591655956) (lf 57730333745223) (lf 57730333745223)) (node (lf 2056437) (lf 7231817308207136849932) (lf 2056437) (lf 2056437)) (lf 102263909990424))))) (node (node (node (node (node (lf 286731) (lf 116557561364504) (lf 286731) (lf 286731)) (node (lf 90068884478223274941366282) (lf 900819987877920822) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119310502125765) (lf 134702523645972) (lf 119310502125765) (lf 119310502125765)) (node (lf 2023651) (lf 6125039685380314759180) (lf 2023651) (lf 2023651))) (node (node (lf 9731940485) (lf 109960223342664) (lf 9731940485) (lf 9731940485)) (node (lf 12953460911) (lf 8412697184591615311930) (lf 12953460911) (lf 12953460911)) (node (lf 14698569923) (lf 1130500274902138922) (lf 14698569923) (lf 14698569923)) (node (lf 14093884496544902398014) (lf 738671708118220820) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1237015) (lf 100061329932312) (lf 1237015) (lf 1237015)) (node (lf 103916399648939) (lf 1026930673049174088) (lf 103916399648939) (lf 103916399648939)) (node (lf 121510733373595) (lf 1071938084302340116) (lf 121510733373595) (lf 121510733373595)) (node (lf 3391789) (lf 1044936279357980704) (lf 3391789) (lf 3391789))) (node (node (lf 8191210140627843104918) (lf 864785693569187884) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 869299194305052832) (lf 139653278580836) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1908841) (lf 972874285662797872) (lf 1908841) (lf 1908841)) (node (lf 3391835) (lf 882809992917844030) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1335435) (lf 981879286095626284) (lf 1335435) (lf 1335435)) (node (lf 59926672416781) (lf 1144014369366655030) (lf 59926672416781) (lf 59926672416781)) (node (lf 58829979607107) (lf 1130512368188047382) (lf 58829979607107) (lf 58829979607107)) (node (lf 8121147479) (lf 8781388846397831544844) (lf 8121147479) (lf 8121147479))) (node (node (lf 1302663) (lf 1106006) (lf 1302663) (lf 1302663)) (node (lf 12550824083) (lf 9372062984415078187066) (lf 12550824083) (lf 12550824083)) (node (lf 9003002018649834406084) (lf 134704671424600) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3326211) (lf 999900282278887444) (lf 3326211) (lf 3326211))) (node (node (lf 48929945346069) (lf 105560230330392) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564735) (lf 9150566961834990714964) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 747682209665957914) (lf 1826911) (lf 1826911)) (node (lf 3522871) (lf 7453250307880231714852) (lf 3522871) (lf 3522871))) (node (node (lf 6644097059) (lf 9150539918246993887276) (lf 6644097059) (lf 6644097059)) (node (lf 15235375299) (lf 134700107628564) (lf 15235375299) (lf 15235375299)) (node (lf 136355080077512) (lf 1071961174046523454) (lf 136355080077512) (lf 136355080077512)) (node (lf 3408231) (lf 118759604551760) (lf 3408231) (lf 3408231)))) (node (node (node (lf 13221568645) (lf 12214255627) (lf 13221568645) (lf 13221568645)) (node (lf 846773498580123812) (lf 1144014369366786102) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14765555852) (lf 1130531060154433562) (lf 14765555852) (lf 14765555852)) (node (lf 136905775456473) (lf 7010438369321756573716) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 11879456909) (lf 15301959780) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091751) (lf 981890278728876096) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106603593) (lf 1130525565817438282) (lf 48934106603593) (lf 48934106603593)) (node (lf 3211543) (lf 828753600967917590) (lf 3211543) (lf 3211543))) (node (node (lf 2214813717) (lf 125351037157400) (lf 2214813717) (lf 2214813717)) (node (lf 140200686117039) (lf 9372062998708729348180) (lf 140200686117039) (lf 140200686117039)) (node (lf 7181492323) (lf 747687707224096804) (lf 7181492323) (lf 7181492323)) (node (lf 3522881) (lf 7969885242734605287460) (lf 3522881) (lf 3522881))) (node (node (lf 303109) (lf 139649520484396) (lf 303109) (lf 303109)) (node (lf 13490495621) (lf 138001997955142) (lf 13490495621) (lf 13490495621)) (node (lf 69826438324327) (lf 122054918258768) (lf 69826438324327) (lf 69826438324327)) (node (lf 3539315) (lf 7969885260326791331908) (lf 3539315) (lf 3539315)))) (node (node (node (lf 900799099506311300) (lf 102263641948218) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879702699) (lf 900822186901176378) (lf 11879702699) (lf 11879702699)) (node (lf 16040845519) (lf 1130507971080994852) (lf 16040845519) (lf 16040845519)) (node (lf 1007725) (lf 6125039689778361270292) (lf 1007725) (lf 1007725))) (node (node (lf 14161207443) (lf 139647305891942) (lf 14161207443) (lf 14161207443)) (node (lf 136902151184567) (lf 954873079279550536) (lf 136902151184567) (lf 136902151184567)) (node (lf 136354006204616) (lf 101164466110476) (lf 136354006204616) (lf 136354006204616)) (node (lf 3490077) (lf 7305631313796454940698) (lf 3490077) (lf 3490077))) (node (node (lf 2080595991) (lf 7822239236948668891180) (lf 2080595991) (lf 2080595991)) (node (lf 35738356162593) (lf 125358956118106) (lf 35738356162593) (lf 35738356162593)) (node (lf 128108474179749) (lf 891803994811842598) (lf 128108474179749) (lf 128108474179749)) (node (lf 3342667) (lf 1044936279760633894) (lf 3342667) (lf 3342667))) (node (node (lf 95668720124038) (lf 837769593094619190) (lf 95668720124038) (lf 95668720124038)) (node (lf 927851487757353094) (lf 1130496974353940492) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 974947) (lf 7305577262904345001996) (lf 974947) (lf 974947)) (node (lf 3506557) (lf 999917870841004112) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 548899) (lf 1105944) (lf 548899) (lf 548899)) (node (lf 102816082665643) (lf 954863182332723254) (lf 102816082665643) (lf 102816082665643)) (node (lf 119310502125705) (lf 972858891627593748) (lf 119310502125705) (lf 119310502125705)) (node (lf 2056403) (lf 7231844329804901122060) (lf 2056403) (lf 2056403))) (node (node (lf 139275) (lf 14228185172) (lf 139275) (lf 139275)) (node (lf 12953460881) (lf 9371927876426256826426) (lf 12953460881) (lf 12953460881)) (node (lf 12544200349672429731908) (lf 1130512369530224682) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 140204310257855) (lf 828753600833699860) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 84022336846697872777953286) (lf 100062672109592) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015911276699) (lf 1117002666804559944) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224371956933029675210) (lf 765694409152217110) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3522861) (lf 8560172043696106668064) (lf 3522861) (lf 3522861))) (node (node (lf 105563922088080) (lf 8043681230626878980140) (lf 105563922088080) (lf 105563922088080)) (node (lf 4765294659) (lf 16643981418) (lf 4765294659) (lf 4765294659)) (node (lf 66527500755017) (lf 108864000294982) (lf 66527500755017) (lf 66527500755017)) (node (lf 3211615) (lf 1044939579503476798) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1597603) (lf 1026915282369413164) (lf 1597603) (lf 1597603)) (node (lf 11068532857727317475340) (lf 9150566945342316298294) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 13893198019) (lf 1130491477735243802) (lf 13893198019) (lf 13893198019)) (node (lf 8523800631) (lf 7453250294686092181516) (lf 8523800631) (lf 8523800631))) (node (node (lf 1695903) (lf 9328967766) (lf 1695903) (lf 1695903)) (node (lf 169328146415636) (lf 9150485886046581620800) (lf 169328146415636) (lf 169328146415636)) (node (lf 9003002018649834291348) (lf 1130512370872401982) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3547567) (lf 882786896194338836) (lf 3547567) (lf 3547567))) (node (node (lf 1261056276323049492) (lf 1026930672914726936) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 69823216705591) (lf 14227947604) (lf 69823216705591) (lf 69823216705591)) (node (lf 12913288357382577569822) (lf 84671522799642) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3473723) (lf 7969786163542802956324) (lf 3473723) (lf 3473723))) (node (node (lf 15235063971) (lf 1026915279752052780) (lf 15235063971) (lf 15235063971)) (node (lf 55531042021443) (lf 137999045165082) (lf 55531042021443) (lf 55531042021443)) (node (lf 61030076801099) (lf 972885280779075652) (lf 61030076801099) (lf 61030076801099)) (node (lf 3309929) (lf 1071975470918910040) (lf 3309929) (lf 3309929)))) (node (node (node (lf 11074183301) (lf 100064618692662) (lf 11074183301) (lf 11074183301)) (node (lf 846773498580074636) (lf 7379562422871689527354) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6376005711) (lf 1130496975696117792) (lf 6376005711) (lf 6376005711)) (node (lf 1121531563521933528) (lf 6051225691885624573972) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 792721505079361672) (lf 868363) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 135802102669479) (lf 12885737536) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106505241) (lf 138004682096720) (lf 48934106505241) (lf 48934106505241)) (node (lf 3326231) (lf 101165136740374) (lf 3326231) (lf 3326231))) (node (node (lf 2214764557) (lf 139646433148952) (lf 2214764557) (lf 2214764557)) (node (lf 140200551866551) (lf 15301640278) (lf 140200551866551) (lf 140200551866551)) (node (lf 1876069) (lf 855774098281185316) (lf 1876069) (lf 1876069)) (node (lf 3227973) (lf 999889283538616356) (lf 3227973) (lf 3227973))) (node (node (lf 125905692565667) (lf 9371972904725949218860) (lf 125905692565667) (lf 125905692565667)) (node (lf 14295801989) (lf 138003205914712) (lf 14295801989) (lf 14295801989)) (node (lf 13503584176538181550126) (lf 1071975467697684568) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3424633) (lf 999906875724660804) (lf 3424633) (lf 3424633)))) (node (node (node (lf 109960827576452) (lf 12885426183) (lf 109960827576452) (lf 109960827576452)) (node (lf 11745452199) (lf 8043735281518988918842) (lf 11745452199) (lf 11745452199)) (node (lf 1513254010252492816) (lf 1044925281758674980) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2056413) (lf 7231844334202947633172) (lf 2056413) (lf 2056413))) (node (node (lf 1220629) (lf 837764092583575576) (lf 1220629) (lf 1220629)) (node (lf 136352328261814) (lf 1026930672914841672) (lf 136352328261814) (lf 136352328261814)) (node (lf 52233044189259) (lf 738671711876317204) (lf 52233044189259) (lf 52233044189259)) (node (lf 3227943) (lf 101165405175834) (lf 3227943) (lf 3227943))) (node (node (lf 6375596055) (lf 819749697295401004) (lf 6375596055) (lf 6375596055)) (node (lf 106115691421881) (lf 139652607492186) (lf 106115691421881) (lf 106115691421881)) (node (lf 1099004218327990436) (lf 999890385868931110) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3342673) (lf 7453376409769309945894) (lf 3342673) (lf 3342673))) (node (node (lf 3288653861) (lf 7379562420672666271798) (lf 3288653861) (lf 3288653861)) (node (lf 113263053914246) (lf 1130534357749841932) (lf 113263053914246) (lf 113263053914246)) (node (lf 1007699) (lf 8191020978444014092300) (lf 1007699) (lf 1007699)) (node (lf 3408255) (lf 8781650096957661364312) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1204357) (lf 9060532248) (lf 1204357) (lf 1204357)) (node (lf 837764100167843978) (lf 954863183406465078) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 128106595131529) (lf 1130534358286712852) (lf 128106595131529) (lf 128106595131529)) (node (lf 1728691) (lf 7969714092754625363980) (lf 1728691) (lf 1728691))) (node (node (lf 1187979) (lf 1026937272601968724) (lf 1187979) (lf 1187979)) (node (lf 483379) (lf 136351925076026) (lf 483379) (lf 483379)) (node (lf 121510599237843) (lf 1130531061228175402) (lf 121510599237843) (lf 121510599237843)) (node (lf 1148555360443547838) (lf 7969759133148945661972) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 84023517546408279781031942) (lf 981886979388424216) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9224227824150620029082) (lf 14227783764) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956382669815962) (lf 891795198718820374) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3391797) (lf 972865486348484640) (lf 3391797) (lf 3391797))) (node (node (lf 105563922088080) (lf 9150485875051465343020) (lf 105563922088080) (lf 105563922088080)) (node (lf 13356277955) (lf 1117018059967381604) (lf 13356277955) (lf 13356277955)) (node (lf 8121032805) (lf 122058139828318) (lf 8121032805) (lf 8121032805)) (node (lf 3514795) (lf 972885284000301124) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483134469) (lf 837769595577647158) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292621) (lf 12214681654) (lf 97318390292621) (lf 97318390292621)) (node (lf 14832722117) (lf 1130500273828397082) (lf 14832722117) (lf 14832722117)) (node (lf 17114800375) (lf 101164465651724) (lf 17114800375) (lf 17114800375))) (node (node (lf 2214731789) (lf 14630871130) (lf 2214731789) (lf 2214731789)) (node (lf 34638307680279) (lf 954868680964603968) (lf 34638307680279) (lf 34638307680279)) (node (lf 52232641470535) (lf 1130525565012131902) (lf 52232641470535) (lf 52232641470535)) (node (lf 3326221) (lf 972858889278717972) (lf 3326221) (lf 3326221))) (node (node (lf 85232590957989897410068490) (lf 1144024264971190296) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 96114251527134608588390430) (lf 1026937270387376212) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 139652943790286) (lf 792721504474628128) (lf 139652943790286) (lf 139652943790286)) (node (lf 3244351) (lf 101166076264484) (lf 3244351) (lf 3244351))) (node (node (lf 12013887651) (lf 1144008871808516140) (lf 12013887651) (lf 12013887651)) (node (lf 11953940559313576148996) (lf 137999716253732) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 109412288176133265261609002) (lf 108860778610758) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3457387) (lf 882809985938522174) (lf 3457387) (lf 3457387)))) (node (node (node (lf 188423) (lf 102263910219834) (lf 188423) (lf 188423)) (node (lf 4228259887) (lf 864793389882146874) (lf 4228259887) (lf 4228259887)) (node (lf 7449731147) (lf 1130512368859136032) (lf 7449731147) (lf 7449731147)) (node (lf 2056315) (lf 7010456383720266088468) (lf 2056315) (lf 2056315))) (node (node (lf 5570207763) (lf 16644137080) (lf 5570207763) (lf 5570207763)) (node (lf 135802505322663) (lf 1026926275002662976) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526426865689) (lf 1130531064717836382) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195163) (lf 7969885235038023893014) (lf 3195163) (lf 3195163))) (node (node (lf 1279072873855795212) (lf 868376) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 140200551833759) (lf 17046683734) (lf 140200551833759) (lf 140200551833759)) (node (lf 13134568226422340206660) (lf 90169080938532) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3227975) (lf 828759099599880230) (lf 3227975) (lf 3227975))) (node (node (lf 125355399856260) (lf 1116987273641803820) (lf 125355399856260) (lf 125355399856260)) (node (lf 1630279) (lf 138004682309742) (lf 1630279) (lf 1630279)) (node (lf 139654017433774) (lf 5903624713299868942348) (lf 139654017433774) (lf 139654017433774)) (node (lf 3539321) (lf 8781560015069509140550) (lf 3539321) (lf 3539321)))) (node (node (node (lf 352267) (lf 105562445234240) (lf 352267) (lf 352267)) (node (lf 16040452263) (lf 981886979388653626) (lf 16040452263) (lf 16040452263)) (node (lf 6107603027) (lf 101166210834470) (lf 6107603027) (lf 6107603027)) (node (lf 1810621) (lf 7969714097152671875092) (lf 1810621) (lf 1810621))) (node (node (lf 5704458261) (lf 11543085080) (lf 5704458261) (lf 5704458261)) (node (lf 34638576115739) (lf 981894676775387208) (lf 34638576115739) (lf 34638576115739)) (node (lf 50033349713947) (lf 855765302188163092) (lf 50033349713947) (lf 50033349713947)) (node (lf 3408169) (lf 8560027928508030550048) (lf 3408169) (lf 3408169))) (node (node (lf 12819112095) (lf 7822257251347178405932) (lf 12819112095) (lf 12819112095)) (node (lf 106115691389089) (lf 9371972930014716657754) (lf 106115691389089) (lf 106115691389089)) (node (lf 61029942616103) (lf 855777396816068650) (lf 61029942616103) (lf 61029942616103)) (node (lf 3473749) (lf 828759099868315690) (lf 3473749) (lf 3473749))) (node (node (lf 1333122667527847972) (lf 105565330604086) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 57729259987013) (lf 1103469879568367636) (lf 57729259987013) (lf 57729259987013)) (node (lf 679987) (lf 6125012663782550487052) (lf 679987) (lf 679987)) (lf 94567328481304)))) (node (node (node (node (lf 1204359) (lf 9329000472) (lf 1204359) (lf 1204359)) (node (lf 26941055131661) (lf 12214517814) (lf 26941055131661) (lf 26941055131661)) (node (lf 1044945627757707400) (lf 1130494776001740822) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2007253) (lf 7305649320498383061004) (lf 2007253) (lf 2007253))) (node (node (lf 1695889) (lf 116555346771979) (lf 1695889) (lf 1695889)) (node (lf 12550856883) (lf 1116994970223165498) (lf 12550856883) (lf 12550856883)) (node (lf 121510599237829) (lf 1130514568956166192) (lf 121510599237829) (lf 121510599237829)) (node (lf 3195139) (lf 882806691967041556) (lf 3195139) (lf 3195139))) (node (node (lf 100065692762246) (lf 954868679756480536) (lf 100065692762246) (lf 100065692762246)) (node (lf 12953559227) (lf 119860995244116) (lf 12953559227) (lf 12953559227)) (node (lf 761941) (lf 1044917586049695766) (lf 761941) (lf 761941)) (node (lf 3522869) (lf 828753601907441700) (lf 3522869) (lf 3522869))) (node (node (lf 2885984291) (lf 116559775957036) (lf 2885984291) (lf 2885984291)) (node (lf 13624729795) (lf 139646433312870) (lf 13624729795) (lf 13624729795)) (node (lf 16712016101) (lf 909831587460890686) (lf 16712016101) (lf 16712016101)) (node (lf 3457381) (lf 972886383511928902) (lf 3457381) (lf 3457381)))) (node (node (node (lf 4630814725) (lf 954863185889493046) (lf 4630814725) (lf 4630814725)) (node (lf 103915728511141) (lf 1026920777712959542) (lf 103915728511141) (lf 103915728511141)) (node (lf 14765605060) (lf 1130514567479771162) (lf 14765605060) (lf 14765605060)) (node (lf 1693419988264484952) (lf 8560262104693537964044) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 5436088337) (lf 119853881704455) (lf 5436088337) (lf 5436088337)) (node (lf 11437512784544503578646) (lf 12885606464) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 103367511432038939215151174) (lf 138001997496390) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260687) (lf 6125012669280108625942) (lf 3260687) (lf 3260687))) (node (node (lf 981871590588432522) (lf 116555078336536) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 140200686117051) (lf 1117009263874326612) (lf 140200686117051) (lf 140200686117051)) (node (lf 1144036915530023070) (lf 87970057682976) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3375425) (lf 7305793448880598712356) (lf 3375425) (lf 3375425))) (node (node (lf 303139) (lf 125355869110316) (lf 303139) (lf 303139)) (node (lf 15369543875) (lf 16443179144) (lf 15369543875) (lf 15369543875)) (node (lf 7315742821) (lf 1071965572093034566) (lf 7315742821) (lf 7315742821)) (node (lf 3482023) (lf 8191246185913173721150) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1237127) (lf 1026922976333217803) (lf 1237127) (lf 1237127)) (node (lf 7449468971) (lf 900822185827434554) (lf 7449468971) (lf 7449468971)) (node (lf 14966972619) (lf 1130534359092019232) (lf 14966972619) (lf 14966972619)) (node (lf 1007675) (lf 693635711844433940) (lf 1007675) (lf 1007675))) (node (node (lf 12013707411) (lf 1117018061242564708) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 1144019866924957760) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136903762026697) (lf 675616919046504460) (lf 136903762026697) (lf 136903762026697)) (node (lf 3326235) (lf 6125039693076896153626) (lf 3326235) (lf 3326235))) (node (node (lf 2214846491) (lf 125351439925272) (lf 2214846491) (lf 2214846491)) (node (lf 9371810785588751483038) (lf 136347495743574) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 13134568226422339960868) (lf 792724803009511462) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3162443) (lf 909828290939273254) (lf 3162443) (lf 3162443))) (node (node (lf 6912532515) (lf 837769592020877366) (lf 6912532515) (lf 6912532515)) (node (lf 98530627489893313900199942) (lf 1130485979237498892) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1949872) (lf 6493920523659648335884) (lf 1949872) (lf 1949872)) (node (lf 3391869) (lf 8560262136579375169606) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1400971) (lf 109960491614280) (lf 1400971) (lf 1400971)) (node (lf 4362477613) (lf 102261695627322) (lf 4362477613) (lf 4362477613)) (node (lf 6107586579) (lf 1130514568285077542) (lf 6107586579) (lf 6107586579)) (node (lf 69826975096895) (lf 828752501322055700) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 14228299922) (lf 1144008871808172056) (lf 14228299922) (lf 14228299922)) (node (lf 11585104751532957909018) (lf 13422608456) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 104576584825607806998102042) (lf 81372987916308) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3260715) (lf 891813892027105312) (lf 3260715) (lf 3260715))) (node (node (lf 14966579355) (lf 9150422824656682041388) (lf 14966579355) (lf 14966579355)) (node (lf 106115557105825) (lf 1144034160576118874) (lf 106115557105825) (lf 106115557105825)) (node (lf 108203214782563847118798918) (lf 101166882029616) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408215) (lf 101166881570864) (lf 3408215) (lf 3408215))) (node (node (lf 1400875) (lf 7822320307239519846454) (lf 1400875) (lf 1400875)) (node (lf 48933703852101) (lf 738671711003901972) (lf 48933703852101) (lf 48933703852101)) (node (lf 2007267) (lf 7305604284502109274124) (lf 2007267) (lf 2007267)) (lf 109960223064088))))) (node (node (node (node (node (lf 548875) (lf 9060401176) (lf 548875) (lf 548875)) (node (lf 90068884532267570048622602) (lf 900819988146356278) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 128106595147973) (lf 138001058529300) (lf 128106595147973) (lf 128106595147973)) (node (lf 2023635) (lf 6272613637970259607564) (lf 2023635) (lf 2023635))) (node (node (lf 11611021453) (lf 1117002667811340360) (lf 11611021453) (lf 11611021453)) (node (lf 106114751766673) (lf 981886980193992762) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569875) (lf 138001058709546) (lf 14698569875) (lf 14698569875)) (node (lf 115457101795695841518534718) (lf 7969732111551181389844) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 47830433718291) (lf 12214255640) (lf 47830433718291) (lf 47830433718291)) (node (lf 103916399648923) (lf 9150611991234194735176) (lf 103916399648923) (lf 103916399648923)) (node (lf 122610245066955) (lf 720658412878430230) (lf 122610245066955) (lf 122610245066955)) (node (lf 3440941) (lf 7305793446681575456800) (lf 3440941) (lf 3440941))) (node (node (lf 1318945) (lf 9150449846254446313516) (lf 1318945) (lf 1318945)) (node (lf 869299194036617376) (lf 868454) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 66527500755045) (lf 1044931879700856880) (lf 66527500755045) (lf 66527500755045)) (node (lf 3440987) (lf 891817192172601406) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597579) (lf 11543085063) (lf 1597579) (lf 1597579)) (node (lf 59926403915789) (lf 119858981978166) (lf 59926403915789) (lf 59926403915789)) (node (lf 12175256455500754599946) (lf 1130514567211335702) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8121147447) (lf 828753600296828940) (lf 8121147447) (lf 8121147447))) (node (node (lf 1433735) (lf 704523) (lf 1433735) (lf 1433735)) (node (lf 837769598262853778) (lf 8043681241621995257920) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9003002018649834406036) (lf 138003608961118) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3416479) (lf 1044936278552674324) (lf 3416479) (lf 3416479))) (node (node (lf 48930482233367) (lf 1144019866924613656) (lf 48930482233367) (lf 48930482233367)) (node (lf 35738356244535) (lf 9371927890719907987540) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825364451415) (lf 101165405634586) (lf 69825364451415) (lf 69825364451415)) (node (lf 3359035) (lf 7969759141945038684196) (lf 3359035) (lf 3359035))) (node (node (lf 11208532131) (lf 9371900847131911159852) (lf 11208532131) (lf 11208532131)) (node (lf 8338874188302428700867) (lf 137998642511892) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61030211084363) (lf 891820487486259268) (lf 61030211084363) (lf 61030211084363)) (node (lf 3424615) (lf 122058139484240) (lf 3424615) (lf 3424615)))) (node (node (node (lf 10000375941) (lf 12214951990) (lf 10000375941) (lf 10000375941)) (node (lf 792728653582860428) (lf 1116992771199942710) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1695823) (lf 1130534358689366042) (lf 1695823) (lf 1695823)) (node (lf 136905775456441) (lf 7305586274501646270484) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10805715081) (lf 1106022) (lf 10805715081) (lf 10805715081)) (node (lf 105015777091735) (lf 981890278997311552) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426882133) (lf 1130531063375659082) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227927) (lf 7305658333195195957270) (lf 3227927) (lf 3227927))) (node (node (lf 2214813709) (lf 6845808664) (lf 2214813709) (lf 2214813709)) (node (lf 140200686117023) (lf 14630469718) (lf 140200686117023) (lf 140200686117023)) (node (lf 15369789635) (lf 765702105733611556) (lf 15369789635) (lf 15369789635)) (node (lf 3547567) (lf 8191246171619522560036) (lf 3547567) (lf 3547567))) (node (node (lf 827429) (lf 1026915279886385196) (lf 827429) (lf 827429)) (node (lf 125908377215173) (lf 138002266390602) (lf 125908377215173) (lf 125908377215173)) (node (lf 61030076833839) (lf 127552476479568) (lf 61030076833839) (lf 61030076833839)) (node (lf 3252619) (lf 8191246189211708604484) (lf 3252619) (lf 3252619)))) (node (node (node (lf 900799099506311300) (lf 102261695397899) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879702695) (lf 900822187169611834) (lf 11879702695) (lf 11879702695)) (node (lf 1513254010252492816) (lf 1130514568150859812) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1007709) (lf 6272613642368306118676) (lf 1007709) (lf 1007709))) (node (node (lf 12013756563) (lf 139647037456490) (lf 12013756563) (lf 12013756563)) (node (lf 12886417590) (lf 9150539933640156676168) (lf 12886417590) (lf 12886417590)) (node (lf 16644776136) (lf 675621317093015572) (lf 16644776136) (lf 16644776136)) (node (lf 3522845) (lf 720660608143589402) (lf 3522845) (lf 3522845))) (node (node (lf 4228112411) (lf 100067101294636) (lf 4228112411) (lf 4228112411)) (node (lf 175926223028272) (lf 14630568026) (lf 175926223028272) (lf 175926223028272)) (node (lf 1099005867797004484) (lf 909818393321357350) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3178833) (lf 1071957877524906022) (lf 3178833) (lf 3178833))) (node (node (lf 100066766635142) (lf 837769593363054646) (lf 100066766635142) (lf 100066766635142)) (node (lf 927851487757353094) (lf 1130500272888872972) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 974931) (lf 7453151215494289850380) (lf 974931) (lf 974931)) (node (lf 3539325) (lf 1044953867785797712) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 77978150488493595035746308) (lf 196619) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102815948431523) (lf 8043735279319965663286) (lf 102815948431523) (lf 102815948431523)) (node (lf 128106595147913) (lf 1130525562193559572) (lf 128106595147913) (lf 128106595147913)) (node (lf 2056371) (lf 7305631306099873546252) (lf 2056371) (lf 2056371))) (node (node (lf 139271) (lf 14228217940) (lf 139271) (lf 139271)) (node (lf 864788446912544912) (lf 125356808634426) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12544200349672429731860) (lf 1130514568553513002) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 140203773386943) (lf 7231871355800711905300) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 84023517438318590189256710) (lf 1144014369366392856) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015911211163) (lf 1144024264971436104) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956933029675162) (lf 792716006916489238) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3309873) (lf 891800692518862880) (lf 3309873) (lf 3309873))) (node (node (lf 10805821584) (lf 109962706092076) (lf 10805821584) (lf 10805821584)) (node (lf 5033730115) (lf 17046683754) (lf 5033730115) (lf 5033730115)) (node (lf 8121032807) (lf 111063023550538) (lf 8121032807) (lf 8121032807)) (node (lf 3277151) (lf 1071961177267748926) (lf 3277151) (lf 3277151)))) (node (node (node (lf 7158066364012550996100) (lf 94567328956460) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532859376786243596) (lf 9371927874227233570870) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14698537163) (lf 1130493676758532122) (lf 14698537163) (lf 14698537163)) (node (lf 7986798679) (lf 7969759128750899150860) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695919) (lf 136348502523990) (lf 1695919) (lf 1695919)) (node (lf 20669825044) (lf 9371846814931498893376) (lf 20669825044) (lf 20669825044)) (node (lf 52232775721031) (lf 1130514569895690302) (lf 52232775721031) (lf 52232775721031)) (node (lf 3383707) (lf 7969876226739257507860) (lf 3383707) (lf 3383707))) (node (node (lf 1269787) (lf 109958008471576) (lf 1269787) (lf 1269787)) (node (lf 69823216705583) (lf 136353669906516) (lf 69823216705583) (lf 69823216705583)) (node (lf 105785658223678075989245982) (lf 1044919785072951322) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3506491) (lf 8560081973902582349860) (lf 3506491) (lf 3506491))) (node (node (lf 11476983971) (lf 94564845797420) (lf 11476983971) (lf 11476983971)) (node (lf 55531042054213) (lf 134700912934944) (lf 55531042054213) (lf 55531042054213)) (node (lf 61030076604459) (lf 999906878543347780) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359083) (lf 1044957171689521246) (lf 3359083) (lf 3359083)))) (node (node (node (lf 13221666949) (lf 100064887128118) (lf 13221666949) (lf 13221666949)) (node (lf 1433647) (lf 864793388808405050) (lf 1433647) (lf 1433647)) (node (lf 7449747535) (lf 1130500274231050272) (lf 7449747535) (lf 7449747535)) (node (lf 1121531563521933496) (lf 6125012668180596998164) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1204243) (lf 1138794) (lf 1204243) (lf 1204243)) (node (lf 135802102669463) (lf 12885770304) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426882073) (lf 1130525566756962392) (lf 66526426882073) (lf 66526426882073)) (node (lf 3408153) (lf 972878684648833046) (lf 3408153) (lf 3408153))) (node (node (lf 6241394709) (lf 14630469656) (lf 6241394709) (lf 6241394709)) (node (lf 140200551866543) (lf 835670) (lf 140200551866543) (lf 140200551866543)) (node (lf 59930430971973) (lf 882795696045457444) (lf 59930430971973) (lf 59930430971973)) (node (lf 3260741) (lf 8191327236412815376420) (lf 3260741) (lf 3260741))) (node (node (lf 125905692565637) (lf 94565114363948) (lf 125905692565637) (lf 125905692565637)) (node (lf 15369543813) (lf 138003608567902) (lf 15369543813) (lf 15369543813)) (node (lf 110621361574202983892762670) (lf 1044957168468295774) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3449251) (lf 1044942872669454404) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1138699) (lf 12886007872) (lf 1138699) (lf 1138699)) (node (lf 12819226795) (lf 116560715481146) (lf 12819226795) (lf 12819226795)) (node (lf 184723389874192) (lf 1130534359360454692) (lf 184723389874192) (lf 184723389874192)) (node (lf 2056381) (lf 7305631310497920057364) (lf 2056381) (lf 2056381))) (node (node (lf 172051) (lf 954857684640038936) (lf 172051) (lf 172051)) (node (lf 16644571321) (lf 109958008586312) (lf 16644571321) (lf 16644571321)) (node (lf 51133398212635) (lf 747678911131074580) (lf 51133398212635) (lf 51133398212635)) (node (lf 3260711) (lf 972878684917268506) (lf 3260711) (lf 3260711))) (node (node (lf 6375858207) (lf 9150404810258172526636) (lf 6375858207) (lf 6375858207)) (node (lf 106115691421873) (lf 1026940568653824090) (lf 106115691421873) (lf 106115691421873)) (node (lf 1099005867796758692) (lf 1044926382142717990) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3375445) (lf 8560181054193896308774) (lf 3375445) (lf 3375445))) (node (node (lf 7046750245) (lf 7822284278442500816950) (lf 7046750245) (lf 7046750245)) (node (lf 1646665) (lf 1103464382010146836) (lf 1646665) (lf 1646665)) (node (lf 1007667) (lf 8559955859918876213260) (lf 1007667) (lf 1007667)) (lf 3441023)))) (node (node (node (node (lf 1335429) (lf 9328967704) (lf 1335429) (lf 1335429)) (node (lf 837765199679471754) (lf 954863183674900534) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 128107668906121) (lf 1130488178931875862) (lf 128107668906121) (lf 128107668906121)) (node (lf 9224480056518695862450) (lf 6125057699778824273932) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1187975) (lf 116557293076564) (lf 1187975) (lf 1187975)) (node (lf 417827) (lf 139650460008506) (lf 417827) (lf 417827)) (node (lf 119311307530437) (lf 1130534359763107882) (lf 119311307530437) (lf 119311307530437)) (node (lf 1148555359906676926) (lf 828759098391920660) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 100615985488019) (lf 12482723864) (lf 100615985488019) (lf 100615985488019)) (node (lf 9224227824150619963546) (lf 1026937269984608340) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1810525) (lf 909809597228335126) (lf 1810525) (lf 1810525)) (node (lf 3424565) (lf 999887084515360800) (lf 3424565) (lf 3424565))) (node (node (lf 12886220944) (lf 9371846803936382615596) (lf 12886220944) (lf 12886220944)) (node (lf 13624713411) (lf 1144039658134257764) (lf 13624713411) (lf 13624713411)) (node (lf 7047258185) (lf 127555697967208) (lf 7047258185) (lf 7047258185)) (node (lf 3375461) (lf 999906881764573252) (lf 3375461) (lf 3375461)))) (node (node (node (lf 4630618117) (lf 900819990092513334) (lf 4630618117) (lf 4630618117)) (node (lf 103915460059301) (lf 136351656640566) (lf 103915460059301) (lf 103915460059301)) (node (lf 13624713357) (lf 138001058578458) (lf 13624713357) (lf 13624713357)) (node (lf 16712130743) (lf 1071957875780075532) (lf 16712130743) (lf 16712130743))) (node (node (lf 3288473613) (lf 1026940568519524363) (lf 3288473613) (lf 3288473613)) (node (lf 34638307581975) (lf 954868681233039424) (lf 34638307581975) (lf 34638307581975)) (node (lf 47834326425623) (lf 1130531062570352702) (lf 47834326425623) (lf 47834326425623)) (node (lf 3162383) (lf 999880487445594132) (lf 3162383) (lf 3162383))) (node (node (lf 120409073901723) (lf 116554004594712) (lf 120409073901723) (lf 120409073901723)) (node (lf 96114251522628260181950494) (lf 9150611997831264501844) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 122610177917086) (lf 101165808287776) (lf 122610177917086) (lf 122610177917086)) (node (lf 3277119) (lf 972878685588357156) (lf 3277119) (lf 3277119))) (node (node (lf 15235113123) (lf 119858310889516) (lf 15235113123) (lf 15235113123)) (node (lf 117111478853827) (lf 137999850471462) (lf 117111478853827) (lf 117111478853827)) (node (lf 109412288176133265261412394) (lf 972886380290703430) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3285391) (lf 7969876249829001691198) (lf 3285391) (lf 3285391)))) (node (node (node (lf 319495) (lf 12482723847) (lf 319495) (lf 319495)) (node (lf 7449485359) (lf 864793390150582330) (lf 7449485359) (lf 7449485359)) (node (lf 6375989319) (lf 1130514567882424352) (lf 6375989319) (lf 6375989319)) (node (lf 1040507) (lf 7231817312605183361044) (lf 1040507) (lf 1040507))) (node (node (lf 1812127763) (lf 17046757502) (lf 1812127763) (lf 1812127763)) (node (lf 135802505322647) (lf 1026926275271098432) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426767385) (lf 1130534363252768862) (lf 66526426767385) (lf 66526426767385)) (node (lf 3244315) (lf 8560181045397803286550) (lf 3244315) (lf 3244315))) (node (node (lf 1279072873453092876) (lf 16643981336) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 7084410014100092207262) (lf 125351171489878) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 13134568226422340206628) (lf 972867688593031204) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3260743) (lf 855785095410728998) (lf 3260743) (lf 3260743))) (node (node (lf 1026915284114751620) (lf 1144008871808679980) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 47833655337027) (lf 1103463281961631756) (lf 47833655337027) (lf 47833655337027)) (node (lf 16040927409) (lf 6051198665889813790732) (lf 16040927409) (lf 16040927409)) (node (lf 3187075) (lf 972886377069412422) (lf 3187075) (lf 3187075)))) (node (node (node (lf 614411) (lf 1116998270033264704) (lf 614411) (lf 614411)) (node (lf 16040583343) (lf 12482953274) (lf 16040583343) (lf 16040583343)) (node (lf 5704933395) (lf 138001058676774) (lf 5704933395) (lf 5704933395)) (node (lf 137455329837244) (lf 8560009907512451268628) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 172037) (lf 1026915279751708696) (lf 172037) (lf 172037)) (node (lf 34638576050203) (lf 9150566955237920948296) (lf 34638576050203) (lf 34638576050203)) (node (lf 104576584825608357357961290) (lf 882786899952435220) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3457321) (lf 828753601639006240) (lf 3457321) (lf 3457321))) (node (node (lf 14966595743) (lf 8043618180232095678508) (lf 14966595743) (lf 14966595743)) (node (lf 106115691323553) (lf 119853881802842) (lf 106115691323553) (lf 106115691323553)) (node (lf 57731273252903) (lf 891806193835098154) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490133) (lf 7969786166841337839658) (lf 3490133) (lf 3490133))) (node (node (lf 162734700544036) (lf 864791190858891318) (lf 162734700544036) (lf 162734700544036)) (node (lf 48933703852103) (lf 720657312494387220) (lf 48933703852103) (lf 48933703852103)) (node (lf 13651140118577370775602) (lf 6272586616372495335436) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 100059182202891)))) (node (node (node (node (lf 1335431) (lf 819749699509993516) (lf 1335431) (lf 1335431)) (node (lf 24741897609229) (lf 100062403936310) (lf 24741897609229) (lf 24741897609229)) (node (lf 1044953874296258696) (lf 1130496975025029142) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 2023543) (lf 7453223273088327909388) (lf 2023543) (lf 2023543))) (node (node (lf 1302667) (lf 116557561544788) (lf 1302667) (lf 1302667)) (node (lf 12282388643) (lf 1144016568390041658) (lf 12282388643) (lf 12282388643)) (node (lf 121510599237781) (lf 1130534360165761072) (lf 121510599237781) (lf 121510599237781)) (node (lf 3227907) (lf 891813891221798932) (lf 3227907) (lf 3227907))) (node (node (lf 100066162565254) (lf 981890277923356696) (lf 100066162565254) (lf 100066162565254)) (node (lf 12685107373) (lf 8412697198885266473044) (lf 12685107373) (lf 12685107373)) (node (lf 14832853205) (lf 1071939183813967894) (lf 14832853205) (lf 14832853205)) (node (lf 3359031) (lf 7453232293481722200100) (lf 3359031) (lf 3359031))) (node (node (lf 3422855203) (lf 8412670155297269645356) (lf 3422855203) (lf 3422855203)) (node (lf 14161600707) (lf 1144050653250650214) (lf 14161600707) (lf 14161600707)) (node (lf 15638241481) (lf 104462732099646) (lf 15638241481) (lf 15638241481)) (node (lf 3506533) (lf 999907981276201030) (lf 3506533) (lf 3506533)))) (node (node (node (lf 9463472261) (lf 100064618528822) (lf 9463472261) (lf 9463472261)) (node (lf 97318390243469) (lf 9371972910223507357750) (lf 97318390243469) (lf 97318390243469)) (node (lf 13557596300) (lf 137999044706330) (lf 13557596300) (lf 13557596300)) (node (lf 206716307161192) (lf 5682272796012252938260) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 5436219409) (lf 119853881704459) (lf 5436219409) (lf 5436219409)) (node (lf 11437512780695877238806) (lf 1116998268757917760) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 103367511432038939215151126) (lf 1130525565549002822) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293455) (lf 828747003898052630) (lf 3293455) (lf 3293455))) (node (node (lf 981886983952621706) (lf 116555346771992) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 106115691372719) (lf 1144030862041202772) (lf 106115691372719) (lf 106115691372719)) (node (lf 1859683) (lf 972865489569775648) (lf 1859683) (lf 1859683)) (node (lf 3408193) (lf 882795692287361060) (lf 3408193) (lf 3408193))) (node (node (lf 6778298403) (lf 11543560236) (lf 6778298403) (lf 6778298403)) (node (lf 125908377182403) (lf 16845832328) (lf 125908377182403) (lf 125908377182403)) (node (lf 7315742765) (lf 111059801866314) (lf 7315742765) (lf 7315742765)) (node (lf 3359091) (lf 972881979022901310) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1368199) (lf 1026922978950807610) (lf 1368199) (lf 1368199)) (node (lf 4228243495) (lf 8043681238323460374586) (lf 4228243495) (lf 4228243495)) (node (lf 16040714443) (lf 1130496975964553252) (lf 16040714443) (lf 16040714443)) (node (lf 2089211) (lf 7969687075554907602964) (lf 2089211) (lf 2089211))) (node (node (lf 14161191059) (lf 1144039659006836836) (lf 14161191059) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 9372062987713613070400) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136354006204616) (lf 693631317556019212) (lf 136354006204616) (lf 136354006204616)) (node (lf 3375389) (lf 6272613645666841002010) (lf 3375389) (lf 3375389))) (node (node (lf 2214846487) (lf 1144039658134208536) (lf 2214846487) (lf 2214846487)) (node (lf 9371810785588483047582) (lf 136347495776342) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 128108474425541) (lf 101166210940966) (lf 128108474425541) (lf 128108474425541)) (node (lf 3195211) (lf 101166210482214) (lf 3195211) (lf 3195211))) (node (node (lf 6912663591) (lf 8043618185729653817398) (lf 6912663591) (lf 6912663591)) (node (lf 98531217785703672605851654) (lf 1130488178260787212) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15973810352) (lf 828743704692031500) (lf 15973810352) (lf 15973810352)) (node (lf 3416479) (lf 8560289158177139441734) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1663115) (lf 13422878792) (lf 1663115) (lf 1663115)) (node (lf 11215908654132681342992) (lf 1116994970223034426) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698586323) (lf 137999850012710) (lf 14698586323) (lf 14698586323)) (node (lf 69826438225983) (lf 7010501419716539875348) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 116558232961156) (lf 837769590141796376) (lf 116558232961156) (lf 116558232961156)) (node (lf 11585104749883086422042) (lf 13422641224) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122610379350227) (lf 972858892500008980) (lf 122610379350227) (lf 122610379350227)) (node (lf 3309867) (lf 101165807829024) (lf 3309867) (lf 3309867))) (node (node (lf 12819095703) (lf 7822284272944942678060) (lf 12819095703) (lf 12819095703)) (node (lf 106115288670369) (lf 15301656676) (lf 106115288670369) (lf 106115288670369)) (node (lf 108203214782563847118798886) (lf 891809492369981488) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178841) (lf 972878686393663536) (lf 3178841) (lf 3178841))) (node (node (lf 58827831877675) (lf 8043681236124437119030) (lf 58827831877675) (lf 58827831877675)) (node (lf 57729796874309) (lf 1130493676355878932) (lf 57729796874309) (lf 57729796874309)) (node (lf 2007251) (lf 693631313797922828) (lf 2007251) (lf 2007251)) (lf 109955994812427))))))
set_option maxRecDepth 524288 in
private def p35156 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x115422c8cbaa23b1aec049511b8f8e1d5263dc05700b231ea88cc39109720f8a88bc6610cbe14f286dc07b21b544568278cbea227035c8835111888e1c3a887d0df186d4436020806297cf051c5f3510b828e3132883d10701251b1e3e386c6a2131b1c3e386baa20f1af481c810c8e1f024c35f827f0d471a8c3875105a20a31040b68c16a20b05940b48c28a20701cc03a8c32a20302fc5e450ff80f24352361c7d70d8543f602f8062a1db09cc02f82c503c51b663db86d8a1b3198c0d7821697db071c5a6401b803643645ea803f2039006e5f6801b21f642ec62e90ed02f643f2876c01b21f609a4331865f21da0d7287ec147188d43ee33786630492093403e826f21e1436600d866f0cc6197c04a809901360d7414390d9049243e612690f18352085a86cc08700351d463eb8750a1af112c02c81690d37024c34d86b6a1a31f6435c50bb82ea198c32f826906ee0d7200dc01b1955327e33786630cbe42ea374d0d90dd1305660a814700f22fb22b3c60f0c06017402f82df21a1006e2b3801b003a025c05280a713a631bc86b45678cc6197c8788567193e0dcc1ae90f781320a3a637c6630cbe05d41ba835c8acf43ac64b8567043631bc10e8bed17aa012487ac0c100c543ce0bd89d2a1e3159c8758c97013602841348c9f043608746378bed21cf012404546ef8d921edc3774567a1e632ac1b98c9f21ce159c331865f03a631bc0f68c8321e20b141b050f3a1ce198c32f835d21e3159c13982691906327c0f681d318dd43be3f587bea1db0dcc65550eb8cc6076603e81d8a05f01fc81750e98d461bc2873c099013e05ec0ba90d6a1cb00fc03150e38fda1ec63ef87b0a1c30b1c08c50db8cc6198486d41d984de084a0e9c1d3002e076286fc6630cc2437603d813ea19b104c35445678ace434486650db81c2050a86cc7d70d6d435e6238c5d182b05140a38c1517da4356023808aa1a733048278cc8a1a3198c32f80a5014e0d82867c5850bb543362b390cb17aa334c03150cb8cc6197c864c09901360d82863c1a703c51aa602d80688acf182c2fd86a917aa016c6698069082e104c2b350c5894203fa85dc09b01920e241ae4cd38c1617ec02180450ad91e8e7fe863c8d53180c2fd8cd30f4642ec354864d19b226542018ccc8d531e8c2ce86a913a9430e030839507d1274600c802d03a11aa62c287a32176334c32f899513b22744314854521861fbc35487a70afa0fdc66650c38cbe276432a83250d0542ee2cf90baa18318a434186af8fd21abc85fc7db0cd542ee30585fb0786159a3d1d0bb0f4542f6063806293a7198c33089af80f6050a3d1ccd3064a30ac3d18cd90cc2197c4d784b10966335c6608183136b118429e49af8b1e26ba3d1cc2b19a6197c32a85851ffe275c4e985450c4618fc3e486af0f4615f425989b49fff18847ff50bb858e32aa85cc6210c7e0d6e2c285d886b30d6c0558358a16f02b41ae47258c3a0f0429184a48d5b1ab439246a785fa1c9c39486af0d4e1c4c3e48721055218fc0f782baa11f423c39350b5836206cc30b50b3891e1ddc32086ab8d561f4a858c13102a542be3109092a0f341e439350ad855642ae3e587158fbe1c52854c7cd0d521d041b350a784f20d9a34dc69b214b1d9c23450a38c5e0f6c25e50a183060d7484fc0af0a75427631b861905ca194284dc1ad005d4266357873ca12f18b4342471f8fd61c7a84ac5a30bb1424e32b86848e2f1c5c1b486a90e8142463f4908f8fd61c4a846c2ab206b19ac81a8716a117148433b508982160af2843c29303be0aea3e1c7c30bed1dce3e787728f071e0c3f586dea10b197c31a86928da31aac3685083899a346a840c3730bbd41fe3c487950e5d41f63f58782a0f71e0c83cc7eb0f9141de30c85a30c9941d63b7877b8fd61dea839c663062a0c5c1518210a0e341a430b506f8dc641b63e78716a0d70a3414280b0a0d300a4015854aa0cf06dc1388210a0cb042c25f506384da084234cc523079610f223ec47508fa0ecc00787490fae1a62830c61b0acd417e316832b05754176262905b88e6123282cc1ab0352411a82bc33d0629415602d90538192018a828c05b082e01a2827c07f08b60e74219504d81b203ea825d04b1b860fe46db504ba076371c1fd8db4a09303ec01481d48633198c18f8318a08f198c18c50458132027429b5043830214da820c65f207f0c8433b503d813a02b40c7503b88060fdc6dd43e580c20f92032c05b018e019281cc7b70d9140de335879b206b1f3c3f041ad835606b430b503380c2116c1f2503180fe2f3c817c45d086540b631a8534a057192c27450298bb21784135902788ca02c2812c1770a6d408e063902182e6063a80fc0c7203b016c0314197818e016c20980648323065c04c81908ca71864329501b8c3218d432850198156064a80bc65f0cc62a8a80ac05b0192019a809c05b20231054033500f88ce1d443eb8766a01b2f1c2798bce8a7305dc0c745358a7202b429a500b8cd60d9c3ee87df0e7d402627b866b0f06401e3f587daa00b09c410950038c7e155c800c7cb0f331f7c3cc4fff8c7e1a0c7fec7c91ff71fac3f44ff981d204f27fbc6270c813f062408483005d3ef632085e905513da67e08fbd0af63da27fac1af04da07aa7f9cabd09962aa27f8ca1d099628027f7c1df03e9) (ReplayFast.packedGroup 6 0x1f7c3ee4c01a1b60adc32f832d18923004091896098930cb43378add22e60c940c38385109a197c6048c4922e207048ad896098932b74144917298331c6437bc7bd0ded2ffe3538727109a2b748b983250cde197c5ff832d218e0e1461690db18320adc6258c091892275e0e0828913ad431e32f87270d4e0cb447486610cc645e439386a717ba3264863810b02e6305a863c6a70e4e2f74426811f1932042c60b4bffa18e2ffc42786610cc645e45d64bff97e21c9c35380c7109a19b42fd860d17ba018c021804519a612ac51e8a17038e03d45ff50c7909e1a9c393884d15ba45cc192866f0cc2198c1c28c2d1762032482fc063202f00540a04bf18cc2198c5f8807b22c1326632f8a21065a2d82473cba9024e2ec2426c65f11ce0cb44264bf18d4e2b748b983250cde2eb402d804100c60324063838497bb197c486832d12c123b604c80a52219219602e80d902391c9e4768bdd182e1c9c62081810cc6219408f47278cc2198c5448727202d2f76476866310d21a9c56e9173064a19bc33090db027e050404c8171002a036c1c28c1917e205345ee828901151aae35587769813099c86348ed8cc6279c48c810b14f91a9e33186a711da45dc61c8ca120be302448c82e7024632641bf8c52a0bf19843318a89202e036c4e9817d0e4e32d264cc66f22ce0e12476c6630d4e21a443288ed1932198c5f980f1123123b633790e1186e32cc61a905f185e07040f688ed1862091413990d8a0bf4384865804d00c62eb2659c65f0cc60dcc1ac47278a4e29f2353c6550d4e06ec8aa46a78e4e197c331905f0d4e32cc887817b06c209bc4fc83730cde1954122896d052a070489c510f93f20dcc5ad86611456197c524866306c2060c8bd8c4099671c9c61b817b221d1c9e65091770d4e197c52485fb0c16195414a82fd0e4e1fac38987c905520aac0dd81c7147a15a42c28b97148e192c486812519652e5e310863e96b709dc2ee47858fda1c8e3ef87848d4f1a9c316829b0caa0bf439587310f9e1d1c39187f30576077c32a90970cc22ddc2938b5a8d4f0a6c32a865f172e2e8431386a699331984331817b027d2e5e14d865f0caa198c17e87270fd61c4c5cb8ca1186e05ec1b0827304d231dc8c28c98972f19b42fd860b0cbe18344b082a9055606ec0e380ed01ea2e5c5a185690c96129a82fc5fb0c16195432f917d05360bf4393872b0e621fac3e787470e261cf43e487230fe645fc8c1905f055206ec0e38b970b3a15a282fc65505360bf439587cf0e461c9c3f5871322be417c8c2c1ed0551460e32a865f1742425c32f8ba10cc246065bd852716bd45fe313863f057607c41b3517d8cc6197c1b18359187201ec8bb8661121a45f465a817d0286005406d8c090246314c80f8bc0a2fb1984515865f149245ee2938a20a2f305c409f47cd8f9e1f3235fc6bf012545de61c90db18451dc63ef8770a2eb0a54155516f842e322256ec3630cc62b748b79016a2e7198c56e8a56a2e3197c331897b13ae0cb44b64add8cbe45c4193832d15b945c632f8a49065227e28afd15f06ce426684c8726a2df0cac4f3516d852a0aa28b4c07b0cc645a28b5c17b06c145a610a8213005202ac4e9516782e2437a8b2c5872005436e0bc90daa2c701ec330866322c3036c0a0515f85360cb417e51598fd61fa48575157852a0bf439387eb0f9218fa879cc330b5e30f2631cc6322a5327e04c80c7193d318e476827721e631dc0f68c63177e45160219158a01b40345d650f38cc609dc32f914506c223b42b390eb05a617540f2844708ca00a48799103220a197c331836105a60d741b18c2100aa321c6518251017e1c3a8a2c2770cbe44f2637c4b901ae44ea476c27911da177413b914518de455c1628bb722bb01048ac515784f2177413b865f0cc60d8489ec0ad0ba931be13b8c6f0cbe198c89e805f058a432c1b081e3013e005c0458bf8a27b312c89e8c30a28b09e42ee82770cbe198c0bd90f306c200541629159176d44860609120a1c3036c87950d58132027c86a4bf997f243845ed814517bd43860a6814717e523b68ab915304ee31bc8ac80150082010c8a290f321c223b40f6915b97fe048c60d48ed83da23b28acc05b0cbe018c479c09d0ba923b633188ed0cc223cc0218131185d455e8a9827718de455c8a38bb1009201345d1814d174d455e8ac915721c301740bf90e0a2af43ac8ac90f32206454c13b8c6f2266455c129805703e22ec45d48bad17a6456c0938bcd0c960bbc1b191118cbe44442ea515b8cc2198c479813111d9456601481d1228d455e8a9827718de198432f866302b60d8416390dd2259455614a9138a25b44b460b815d1831454e13c85dca2a3043406b80d117e5453e102914d8126434437c5051808641428a5c661191e413c64651498f8e1bb28a3c1ed1769451600a803f008243cc5fccbe117f2052c616514382fe0b1c8a0c05d023d44fe3308bc7209e2f1289ec145180144ee02a80932212045289cc2a9211e0bf289bc7eb0e4d44d60568360a26702ec5d85131855244be855863ea25b057c0b28c2ca2570104032500798fa15ec65d46b38fb21aca357c5f70cd6401c3df46858d5e1a12894c6af215d449e65e9123199543be2ab85f721de1e5a892c7d90df1448e23091168d631adc3eb86b0a24301e401f808aa23f)) (q (ReplayFast.packedGroup 6 0xd8c2318c7b088e027402e923f233230c461f923d187548fe2318c7b088e027402e8c79196232b491ec1a103c215dc2eb846d17a648ee1f7806aa4731ae43ec86d51912323c6198c9323ff13cc8ff518b88ca47b264ccc9923160dcc16f523788ca47aa919c44723d546ce22f91eaa32b14f466244f1a46630aa276c4f109da1aba642d1952366321291ac075227548ce2d78c1ea463325c2bd8c70a45f19b4910522d84be31c28dcc079088130a615b91b882df05ac0b78c2921b63102633cc8f042a319a915cc7919721984656857b16ed2b261b28a5093e72b244f951158cc24452914c2f7056e277a913c7c10f492de633f857b16f148960498391240d2a36330865f0cc60bdc33f8a8ca44711946655207a40e1ae28d2c6610cc632fc6498cd7209e0bdc8d28cc4a44301e403f8440a43f0e44215521d8cc2198c541521b8cc2307c25c8b46a433324c2308c8ca42f0e44213521582ce05a465a42018cc2197c3318a8316da2da4100832f1911321e2d78c869177198432f8b6d16d217145b348b9997231e433086630af622e445d8b77150e02c41328c89050607fc4dc52138512084a212c425084d48463ec875ea41f01f413280b0a41b0a2c058520b8dfa1102904c37f03192f8e638917317c5481e3ec875f084d48165f491731911480e2258466a40345cc22051ff8152046c601c167015e028c03986630052033c06c8217026a0bdc60151098126442408751fd84ee17528fdc2d306c147e6330843380fe10ca8fbc2b723eb16bc4f351f380be099c05851f1998633342d791f0a37b1b5437c875f237947c633191e118fd47be1b28a56a3db197c8c151e9a3d214f28f5c65f04ea17528f4c46108ca3302804c6f900e600341c982090a3616a480451bd82ce01cc8de510ba2162f9265ec4491979479e13885d4a3cb119429e51e39902335c3318cbf23c315ec54d517384ca45ca8efc2690bb947468e884329973006c65c51db9992197c33191daa3bb099c2ee51dba00e2a7a8ecc2650bb9475e66482f7238d25ce10e8972a3ab117c2ea51d38cda11028e8c0210161473e10d8c62a39b198c03e8271042e00b4330845f0865472e6128c8d195a035c17b81348a5b32246498c970cfe14b2360c6c10125472661484f3184d434e66b84f321a547068c691c0a37b10948de51c78cfe471632f8663152d434e33090d2a38719846568cb5209e13cc657514ba29613cc64951c19912097465c51bf89421382601cc4d028a300a8c9c1e9051e0ac41b18330a1e743cc623442b8b5e10aa8c6c25b2325313e8c68cb502ea31625f3cbe7189d46f62d78428884b096c17b800b001a04d42128208a377003421451b9897244ea88fd11f1982114466451b7996a060461151b58d6e024a4b9c36505ee25ca8d9d19504aa32228d8c2f714a546be61a85d7188946b605585d4a3570bdc54151a9a35209841318c78a353320c12f8cb8982b080c10c8c14a22b445466251a78cc2197c6448c8f0cfe13cc5bc51a58b5e2a228d1c6631535468614490eaa31b05dc0c18c528f831f7c3e085f69593198432f8663231a0c9c1958a8c93e7198432f866313e62b241968a50a33f149c527519d8baa17728cdc2890709466617b8330a32f198432f8534a2df02ac04f8663033206848b7519584b6094464d519384c6325a8c8c0ad0156463e32f85d4a31b198432f8663145e0ca44ef46e98f6e1cda0c5c0930dd2062a8c5c65f0cc609a48b550d1801e024c868869ca3131e4437f50f180fa43c28c3c2c71965461606c917ea30709ac2ea517da2fa311a10ac1a90429047602e811ca2ff01740c0811aa2fb0bdc64b474d8f8e1d328bdc1d303aa45e60d48248a2ef01740b9811a8eb71cec3ad517380f2198c11a82128d631ac40495171835207428b0c7d922bf1ae4049515d86fe0bba8adc26b0bb1275e03e89d6a2a3031414742158cc601f41188214a27309d42ed510f85120922876c1a721d9239e4738bcca1cf18ec17550e1834e4366133901780be0792669c2f70405326632f866302f609a41ae4c1b80ea080a607cb9703ea1bdc3e8413f80f619843318267051e026409f4c0984fa0daa600c07b0cc2198c80b4bff86520d9a5f9c265042d275e33189d6973b1f7c3944069975a2e740348bf300b60104031809b22ba17725f8cb9717bb0a548564b9d80d22fcc5d6805b0082414a4b0c28903a121363b6873b0d69206e02680fa9033031411f828e8dfb01e4062823f21cd1b263e6874080d31b2461b82ef175a03b433685fb0c1a016c39384a70956137402280688d9303c45d686550cc624643648c310dfa30bc8aa832510991bf602d81c703da257461a8cd320a51b2640d86631232207440c865f12c22eb461b86a701da0ac416582c5182e30e40b59151065e1b243db86fd109a30bc0de81c1040a30cc4ebc1af04da085a426c66f109a407c82a8384909b03b433685fb0c1a0144255872781e203e449f46a78d4e1c9c5f8884d17e603c45ee484d8cc2198c03d884d02fa04fa426c6a70e4e2fc45ff89d7109a2e74607812312192e763308a2b0cbe29242938c9893af197c4268a490cc228ac86d90df02fa45ec614484da1b619bc56e9173064a061c1c2884d0cbe0cb46008b9d183a30244eb8c1a973b0cb432f81df1739078e13381e2a18f18fc624c66b0f96) (q (ReplayFast.packedGroup 6 0x47c05691ed0156027c33181810a5a43cc33d89df97ca324a4dac5d90d63032400f80170cfb103c033467b8cf6085a179cbd508aa2edc02b82f28cf70324212452d8cc2197c5db8bd5178a40345bc8bce823f047c278d17323a5109600f801700c50bce5db8bc9176a2e8c12f8035017204ce3588082823f198c08f82f32012059c90a8caf18f2322465c91230b5e32b4915857b02662a6a179c2f31872462c0b742f3a316485208fd1030cc2197c08f82f32012109429684f1178232bc65c85af194219ec33e853d11730f548e190d28cfb1184601467b81924822278c60f0c060b8c330865f0cc60bdc2788c7d184e332415b89eb0cfe26d466244f185ee0f54307860305c61984331867b117219f454484f10b5e0adc641467d87aa19ec330865f0a7a19f245cc60f0c060b8c1ea8461180619f48d289f3151a0dfc655467d89e6472415b8c808cf70bdc330865f0cc6277c4f384f30b5e47a466b452d884a0bcc80486630a5a475c657452d8c060bcc21290090c1e047c171866305ee14b463e8c271992401c15b89e48a5b109417990090c1e180c08f82e3196e440c879911705ee13b433d852d0cc616b464185af15ba31dc1bf8a568cf70bdc276911f18f614b42d68c830b6331fc8b08c4a8b5b0adc6128c2b09e215ec8d1452d813a02a4336866313ce27942d78c83198215dc220843d19b200fc80844ed8cc62edc5d491f717a9109617990090c1e180c08f82e30cc2197c6448c8f18e2307c64b82b705ea0f544da86610cbe324c8a5867f145d0bd664b86610caa197c3318c8d246227945148a4514820bd427a84ef0cf616b42d386ae85e7183c301811f05c609ac2128c39187a2eb4619805b01920bcc231920685e730c460b82b700d216c42d586610caa197c331918b1876310425c8a2513ba286c33e82f309d9109608f842514ea0184231912304d619b445c80c90a5929d6307860305c632dc8818661231622e453a8caf18f232b465a8c23097213cc50d81df169129d68c591ed0cc60bdc60a8a75239230a463e8cbb198a0adc25c89dc94eb198433189f313be29d41bf891502163082614c66d0cc647242798c81197e0adc4ee84b3199e110421e803f032d3056223921d2392305406b8c7d197633146618c28982b198c27991c919020adc4f048b98c1e180c17186610cc62edc5d48bc1201a48a2212c26b0c1e180c171866d177232246478c71183e016c06482b7084a118c296d1b90161109660f86612316323464984b909e6286a08fc52d023e402421291ff0a5a047c8048c151172448c1ea8cb718aa32bc8e18cb90b5e434e3308b6898ab448c1ea900922060bdc62a90d3238e4452869c2f722460f54330866308aa16bc4318a8909e646f462c87d90d72024c05e912698ab448c1ea90d30dd522e621280c90cc646546578c79195a32e445c857b0b5e31528cac6610cbe0bdc8f08cc923b619fc8ca51e18cc2197c29e90f385ee197c33190f30b5e2a8c33f91e2a1e7469c66b5009a1e601a260ac11f0a5a10948ff852d023e1094223809d00ba32dc88186610caa198c6018525224631ec60a8caf18fa32ec6618cc905ee15ec0498a870d721aec3ec87c720121d5491d83de982b047c881852d1806448c2928cb70cc630548ebcc79195a32e42bd85af235748ac62ac1311535305617b8c1523e2449a60ac2f718f6111c3318c150b5e46f454d87d90d72024c05e8c4b0af6315260ac447013a320c62e81a1017a024c35c87d90df23052601cc03195e475c6624c03888e32dc6018cb51902335c62c8ccb00ae458605e91612379300e33084f30dd632e42d78b688dd7198433191aa884b19843318bb717822f1c5ea82f70b5e2a24806912323c22f1208fd1ed1806047c8ff8bac823f11946018425023e47fc5e74425a3fe2f1a08fcc030a5a32dc88184250fb21bac08f91ff80ba046c00a90bc823f118c63d805d176e2f140d0811f056207842bb85d717a510962798463088e1d7c212921719591096223875f0df21b542798424980709ac02e8cb723fe2eb461f8c2d019202f46019207a45e02c28ffd1ed0a5a32dc2328c031962330c8d38c59017a488a661ccc3017a315a8d3c2f709e64872658ccb1017a314a645cbb1017a2f22296c52d20462ee25f2cc97191a48c48d3452d991e2f9464b845518e2015c6198cb72206313464591ff0cc2197c29e86bd0f6e1e3c64b8455192613cc2964c8b989a323c64b845518e2015c65b8c8b23ff024c05e8c909917325c22a8c7100ae2ee406486bb0f8e1d548ff9219072248c464883df07de0fc4645806d808a01b28ffc6b90fb21b548ff8c8897cb2ee4064805d04d62f94058802302352f966478c91089231c402b8bb9196e440c2328463240e024c05c8be5245b00fc87a5207991e32341c88c33192613cc2249103240d32de65b825b04b231e265bd22d1911300e2318c7b08ca111c88180930d6e1ae435d86bd0fae1f643e387b70ece1b5437687372472300c65b846b187d46662798ca6996f111c2318c7b01261ae43ec86f90daa1adc3eb876708ca0274135828f0bae08648cc82f7196232b465b923d87f211b28ccc2030012068409a8c7d09e63202601c465013a01748cc82b1180648f45d64c03813a01746018bc1247b018c00a81189807027402e8119002a300c031900ca333) (ReplayFast.packedGroup 6 0x81c133805f0b62005c0f2420785ee275c8818bc717aa26d40bb9123178a0e445ea85af08aa032c13386b1051e086410386ff0f221d8c21442038402032c08f805f04061bc45e34203823e0804065805f0b92080c378d0e523a517ee0b980b0840716b41018bc523a60e442d68bc51792175c5e983f900b20bdc12d80cb04ce275c88185fb0cc2182c32f86630d620a3c40c8219176a15a40ce8cd30df61f1c3aa83df0baa1194806858b15091ac61bf8bbe8b93047c10089d70cda2ee42e489d7177216c606590fc840316c4657811f13ae440c10085dd2466314c0ae8c9b0176275c64285ad195a016404986b90fb21d7c1c891eb08ca32d427984268b6319bc1008385023e275c32f86630b62327462b8c8f06ca0bdc52d8a570d6248dc66485c514a91b560d381d48d6f112422a8ccc8b6308042d885dc8a7b026404e853c8b9300fc02284428b63047c100866f070a16c44eb805f0cda47ac04e84650b9200fc35b85e08b63275c5dd85b1246e1bc235bc9df00cd08068cb82008a5b1f6435c8c8b01250bce06490e48407114465e4201823e275c881805f0cc248541018bc1195e32246298cb50192114c2798201197247042d788bd117232b490f875f0fb21ae404980b521ca2fa2100ccb508a6275c2d68cb1195a080402c92248407047c4eb8203191e0bdc66286610cc64714541852714ed080e08f8203145e48544eb910309da1fa42968c59017a11248c6866305e614b466b8c9305ee16bc0ce886304134534104452d8cc2197c27991a71452325a101d215023e099c4eb91030a5a03242d6872910ae279c101828f0432175c3ed8ca30d6e02f462846b781261ae43ec86f90daa1adc3eb8767194e13cc4f98c8d247a32523edc26701920a3c10c89d713ce1ca490a87db01261adc35c87d70fb21d9c36a86f913d6332c64884f313e70bdc6698009026927ae4f58cd5247a32fa4f5d21513ae13cc4f982cb2396487417b921a8407275c4f388570b5a1ca43ed820293cf096c64984f30401215e1338447231d1f6e4eb87db0fd3332c8d38c908fb7275c05e8c4d234e3162394c66300b2323417b88568b5b118c8f5420389da032490a89d7220617ec330860b0cc6024c35c87d90df2175c14485690b5a332c6488c6909e6080a2d6c60b0bf615a404986bd0f6e1cdc35c87d90df21adc3eb876713ae0bcc2d6826713ae017c64982f7232516b6330866309e616b4101c2f7033a080c0e18a848b5b198464a846d0b2e2d92179c6610cc6317c63582f709e62a0a0a4c07d2009047e08f85ad1759047e08f82f3029231e464d8bc105ea07b4632414985e6047c65785dd18f21ca40a4478f80b6010c033472988ca197c8d691168293314c0ae8073193602ec02b8253196a114c04986bd0f6e1e3c27985c30cc2195432f866321a62a0c5b6852b0c561a0c3f487ed0fd61f7c3ed872902920a5417d41498b56052433544ef89ea13bc35749b5977240345468bce92ef44345fc497380fa19bc33190f904250bce08f82f30bb91bc63318bd517722ec42d782f723dd0bce337811f05e601f413886630426085c0d4824d003e005c4b990f50cc609c403e821703521bc24b9d0f517751bc68a38bb685e7197c17986eb815644f2358c6610cc6294432f8a5b233e331233dc6bd0125172633786630492442c17b8be70b9213cc62c897317d51726330866314a225dc1b2821d17c116c6330866317722eec5d8900d05ee2b22179c2f30b5b474c1f3c03f00b643d217ac043203d0bce5dc82f70cc2197c8f285b0823f198c08f809f0156056c1798c39187a30c403b805704be0bd48048c47042a45cc1098455185e2f7c10c8035026602e461f42f584f246bc6188bad03de13b461742f3823e0bcc17a8bc1015a0294336843d072a10241f344ed80864152179c2f5023e02ac04f860f0c06198c37591a905e62f1c63e85ad05c6309c15b84ed191e085c358867b198d13b663e8057199201cc0ad865f0cc60bdc0d089eb13ce19fc2e485c5198a07840bb86f10f22330c35f42f38cc6047c055809f09da085c109821922e6085437582f500e6056c17944ed823e183c30185ad05c61bac17a84ed013202948e9803f0cfa1762179c9b505e528be5ea900d179e2ec45468bb922e6051c5d14a298cfe2db2375d191023d19ee0f78c668b5b047c0558099014a027c33181730b5a45cc10b801700c62e8c0a38bb08b631984331900d150516b608f81810cda0264052852d21ca1102296d00d0dd62ee217ac073023e056c0568c7b23da447c8d482f5195e31e465c8cad22de0e442bd852d1846035c2d685af1912481410a8c65006a003c34e87d90d721d4c0499119016a313a2d6cc79015a47b465c8cad0af6198c8d5452d815a47b465c810502e646dc62984f3245616bc0a3920485eb180c08f80ad23da02ac04f860f0cbe198c17a8c7d1992401c29682e3184e0adc4f28a4505ee0ca4647921313ed14b632f8181198a19fc5c542f5823e02b48f691a90c06447c63d807302b6183c29682e30cf605dc8e9808122e628a417a85ad0b622f8a2d6c2b70b5a0bdc60f42f58cc60bd417b91f489db2ee417b84ec9453447c039866d0cc62f546418c2b199a330462e917d056e035c05e89e5227615dc1ed8cd913b6277e20a843c8cf7047c05691ed0cda43cc90089de8a5b)))) (q (q (ReplayFast.packedGroup 6 0x1c4a3f5c04320391fa613b86908fcf15dc3f2c38d07bd1f8e3a2866a8fc31a3c13b835e8fbf40dc2ad47dd82fe45021cdc39b0732185a3edc1690eb91f660ba818c8faf0aec3e7c71f0e251f1e020901c8f8b0364476811a8e67036408d42e1a24a1cca16cc2d90c120b823e1c07321ad04ce03881328d0b195c342447d8c4e455a23dc47b08f91efe03a8cd288db1134236442b80ee10aa3dec077243d1eee32b91288f73195c7ff47b78b0a412a3dac04d20911ebe7f98ad08cfb018433e47ad8cba45523d4c657212d1e9e33190568f3b198481845bb8cb216ea2dbc6590b6d16e632c85b88b6b19642da45b38cb216ca27ec65b09f913de32d84f6810701c4041420580ea081209ac07302690f7e02c83de885301dc21443dd80b20f721f1c05907c50f8602c83e083c3015c0f0411580aa0452087c055021d044602a811082270154089410d80aa0432213c077084d1a0632b868085f7197417d44fb8cb613ea27cc65b09f10bfe32e82fe85fb197417e46838cae1a0a343c6570d0d1e6e02e910c8f2b1f3c3e147938f9e1e9a3c8c7cf0f351bfe3ef86fe8e0b1f7c38246e18fbe1b8234fc7c70d3d1d763eb91b48e8f1f5c3ae47458e8e1d12398c7470e611c763a3871c8e1b1d1c38646e78e8e1b9a369c7470da51e263ca87888eef1e543bb46e58f2a1b923c0c7bd0f691db63de87a88ecb1ef43ce46a58fd61a923afc7eb0f5d1cee39d87ba8eab1cec3c9474b8e761db239cc7910f711cde3c887ac8e6b1edc3c0469d8fb21a72394c7d90e9519ae3f3866a8e131f9433546ff8fba19aa37cc7e30cd51bc63f0866a8bef1f142fb46a58f7e17da007c6a5001d1a86350800e8d3f1a7c007469d8d3a003a376c2f702ce096c19846bd84de0cf410b41e380be078a35dc07d20cd1ae603e90628ad3186c2b441eb80be07aa0f3c05f03cd07a602f81e8842f01f410b421180fa0842109c07d04251a5e32f86968d27197c34943158cc60c52348c65f0d211a5632f86948c9b186432644a78c3a129a287c6610a1d144633085108a271984289450d8cc21432090c05d024101ae02d806a811701e4045411b80ba046a2b7c61b0add15ae30d856a8adb186c2b644ad8c3a12b2254c61d0951129630e84a489571874255406780b6019a327c6190c9d194630c86508637198c18d43178cc60c5a189c66306251ac603d8ff8827b01ec09e413b80f604ea0a0c07b02811456330851487d301841f443eb80c20faa00dc4230035085603e821482df059c0b745c9873a40ca2d8c0432029065e02281968acf017c7fa420180ba0802296c71909e31ef438443ed8642091219ac1732281080e1018147028a379a101ce11029639c2100c03f217907961b2827e83171d9c2354143808e03ea09fc06107d9047e3638734812740f429d40698f221ce2031c6750701006e018860f0c06006c86d8c98803700c432f866300c60d648d0806300d200c409f88bb003501a608f8069006209a432f866300c6024a08fc03100c632cc08f813f806209a432f866306c202b48f6411f990e006a049c361030632cc8cc4063812600c4031811f217603242b38976823f00c42b3922c82331cec3b24093977e018e2788663006209a432f837306ba026405286f10562018c018866304d2197c1b9835d0306026485d9187225a080403b8bb7179e2ee4229825903420a3c10c82050a5a1be2031c4f10cc600c4134865f06e60d7404c90bb230e44b404f8063051e0294872866f09da092a031cbb7177209642d7811917a900c60498bbf00c600c2049c03122ce00c40a18031027e024c08f89d7190a00c4031807721b62eec8998ba9176201540b5836522c62e9c09190df02fa2f3c229818a8287018c5e0413f80c62f1a08fc03121b6183c30182e30cde024c1c282e680c7300402d80630132437a049c03122ce047c01880931782300402f9052812700c408f805f0126078c01489d3025e1a9c09f80170132018a09fc11f13ae00c45e38bb9028616bc5ea4093823e017c01880930192080a049c11f00622f1c0a18bd513ae2ee42d7845504b6436c5d480551762058403b8c8b01261ae43ec86f90ebe079409f8219237608120f2c6bd0f6e1cdc12d8bb102c20ac41b183350cfe2f3c0be90de8287099c02f807b0cc2197c33185d503ca02b40148142842b198c5f9411f8062459c018811f042a2f0208fc03121b6183c30182e3042a047a2d6c1c720050856064805b040701ec330866320bd080602a80571839047e09786a721b601ec5db8bc717622ea402b825f00ee058415b811917aa11542d78bb922d208548b98219176a2e8c05a80350265046603b80570cc609ac5e48c8b0892024c35d87c70dda04640f081990342085c5dc411984d6197c2ea85d708c62f4c2bb8bc48063047c4eb8201187a40242d68c3b00b2114410185b1186a30e461b8bad018e275c619825b2206017c17a8063185e0054018803f043604645ef8c17016e05ac09945b193ae30e461681611866096c61a80bb06ca09d45d69145186a16b461d805904ea275c6199103185e086c88842038402047c5d6805f01921bc2100c203023e08045e080c700be1bc208cc05f02e60b2c08c4203840608042ee811f040e005c4eb91d3018601e43378207034e0914045420784ea405a101c201023e275c10191c10b92) (ReplayFast.packedGroup 6 0xba887c5c1038609f4117508986560da283acf531eba16bc7b34ed183be3d9242dcdf7057b0af442d4ebf8aca10fa079c0f320e938ae1118e2a9d7b070c2ae4e5387224342423c10b1da120962d1864e9017168c27042bd908e488415e85170a4222d409888cf053616fc40548238a6e1a5a40fc3c320c10dd62e183250d250af676e881f06ea0af2410ce690feb394c0a38dde86eb207c1ba8edd1082209403d87f502623afc0858822857b1fd414d8023002601f403d882101fe03d415587130e3e0af44114e6785561c743ea86409c8b170c3494e4380f2004c03e80251c8307541254e3f8aae381e3b287189bef0c848874d29852603c41554cbd85260aaa4efd06d22d922a673181471bad228e0e4900290ab32f433548358c3619da408c7cb0e2a45b2405c1ff13bd1fee2a185568ff301f46fb87f9028e052c73347f99bee01e403e8ddb028a381a25fc475091d0dd6050802503d63b7425f881106ea03c43fc43759082004c04a901d01e21fec405813106ea01ec75e81df102d0dd603c807b1a4a337c15b814d1a520dd469042bd85360af2408c4bf1082008c00980fb014200940f58edd108e20d440887fa908301fc03d851f224520d64238023002603ec04a901d1dba20d442a810b19cd20d64238023002603ec76e807900fa01ec451810b115112fe44584bf106a1fe441e829505561c6c3bb851d20ea2102451ce431c7e0dd4722488b81e203e440244bf897e008c00980fb1dba01f403d880510a60a6c15587130e3e222c15ec6330216390c15e44bf90b6008c00980fb014200940f58edd097e228a71fce3f1ba2051c72048a390220a6c03e807b05561c4c8448e4302160adc45181311c9d390e72182f71c7d422614d871f226e0bf409888a30c664222408c29b00f6202c15581310e2638fc7279137056e0bf225fc07f00f6148428885130a4a11c440884bf115141d623984c9091d12fe28e86330216132407984bf20ea123a894c48f224f0aac892c71d0ef1448e23f8512a23f004c01281d09dbf01e403e824a9dbb027c01181209beb01e403d8edd1c9e05346fa49df8cba277c17f4e518f021cb26fbc07900fa01ec6fb8edf029a394288ad1190c7d443e03c807d221d39ae32e86fe9c174454735814b1c15446635687d48d571aac2474dff829a05146ff4caf995e1bc288bc675071144560a281471bc138560a58e14a22309b4886c1af202d089e38a86ff044e0aba860c6570b7e1714860510ba26e0bea884c1b5036e185a881c07504a21afa87ec1a7202d43e603b84530eb943d60bd830f027543ce3148682a1df032c872c1750161437e06581770161435e23183eaa1a71cfc3a087150f9a3ef285ed1590f9142ce800863ea12f150c2ad5067a09602c403d90468f0b1e1427c400f8232003a831c2e70ca1417e02680fea0af16bc214505384d20a3a825c07d04de02c2824c27303d540ce06880d71ba540c602a9108850f0a1c1909027810e0922809c4590ae60f7a808c17901c20482806d06d0e81402619c829d0625401e2a08556a00b12bc2474fff8a8243ba081c0db027503f6081801501f91e2e3c586e719353fe61e084ac9feb18448304ff388fe1c92738c47f094938463c887b299b31934302856899af147c23f84a699ab16f464444fd8a4e13f2669c47f0955333e2cf9060999b11fc665c3cb095516de2df90bf0ebe16da664c6f90f0216e2381c75f0e05331e1e5856c998b1cac661d06d22e933062fa82aa997f131c8594cbd8dce055a65dc6e50e1132de1e39060996b15240174cb18b861762657c773091d32b63108640995715242a3802e994f11fc2864ca385064832650c31f0ced31f628c8c7c993b174c05846c98d920da264dc0f902ad32661818676992f1e0437c4c95989218f2649c2890bb9324614a82fe991f137483b4c8d83520842644c07700ea31fa643c1c30459320e3e687b29903312432047878f0e1f343204c7f8a8616e263ec47509f531e6137830f22d531c603c80c3016131ae00a81d098d319d421e4c678a42144a632c395080a0f9262fd2270afd0cde17b833698bb01340ea4c598d661d4a62bc25506ca0cc262ac61b03a9314e12a83650d7e01a41984c5182f2038409d4c4f8a121ac2626c0c9189701148094c418c2e06b4017854703ad04360b582b7021930fe0b8813a987302e401b8082986f04ec86e80e90a1930d60bf811a985f13ac29b4c2d805604fa615c54b0c2d30a6065818c984f18e43484c2587420e7c30b420980ea096c17b8208984723b417d4c2186fa19da60fc5d10d21307613480cb06ee0a3a60bc0cb0fb1305606583770325300e226875c9803031487f4bf980ba05fc0584bf3805203ea5f5c3790ced2fa6158914097cf05fc1348373058e0d5a2fdc05d0bf52f962a0855a97c3032c5f04be383060d5a5f0c3770fb12f7e120867696f30d7c14e90469507060c5414add871a0f72179c05b05e52b261cd83d285a30b5c1688616951b118409f4a8384ee409a53ac46107d5296e1ca8a5188c20f92520c29505f511be3a5846e945f148c2534a29805a07524f9c2a90e2a27ae39f83668d4340e435049e7848619da4efd137217d26d630c867692ef12e408a48ed8e6217da3f4c7e906ad22f61ca813e9177148c33b48b9835a075a431c46310af0e541f248198d4a)) (q (ReplayFast.packedGroup 6 0xdcc2f04ffd8d023ff4320521da152190a8fdc50b027947c60af80bb206147b60e8856ca207306c8c49102907f17341b9883ea3d3122430b4e01829a051470051e58c0e185417151e182da43e625c810ea18b1484220483f8cf20d7a029c83f00a535ce8308cdf8c2212aa41fc05b00c2017468a883f23ca34ea41fc1231019014e0298cdf107d33ee1298cfa9a0b0fe48f0483f80b620fc67e4cfb84b235ca457c2230105201e3e886428a5714ac3aa86cc834b33bc2bd8d0480a747a400e8011218a014c02d8cfc80a747b490e83f900b647a48f8805d19ce12e422b805b1a060694325805d19ce05b4029880719d602f4235876721f21d7467d8071086e336a403c4c3030e201c457812d0da61f5432151eda3f647b48f4521f8e3a0aba90ec05b23d247b4679521ba15a18fa8f4ccdf00c2016c8f48cf88abb17040e482af1c0e157285ed0bd172d486631a864ca42b44bc65e418b8eba062a8e7d1cf1771484e00d8bc6a37718e48dd44bf8a3212fa8f8ccdf23e147b625091eca40b1f2c38a8cbca3f7018402d8cf89cb3396473781471bc947c602d83ef0ffa48142738cfe834b016c02f8cef04c2094c68285d719e1068e0d281a30d4947a667f83f719f9478e3ab911b20724474001810ea3c30fd46d551c18a8616f42ab4d879b0e35ba8dbc67706f20bba772c56518b9383e38a82ae9bfb37f4772814b1c1d37f60a681451bf946be2fa85e9097946ae21d8bde9997148c6654ebd8c421a02690c241051d33a634785d899c30e442134cdf803a004407d4bdd8f96220e38a82a89093071c8b6483797ba190a40ac80b19d6336c0a38ce89017202c670814b1a41202e0a6814519bd1ff6052809700b62054909880b1106192c75e83ef109206548d583f11b16128441b87fca357192c8d7484980c2016c6c683ef00b6008400883f110913ebe38b91749d7b486c441cebd101a484c02e805b003a0044441887f09ba03fc8db48839d7a02944058097101a06549098faf00b6350c0308d3b00be34cc2bb801d0022220c26e889701fe03d48e04faf9d7a2034909806100be016c00e801110fe048c26e80ff1a0633bc67c8577118d3af645288c700c2016c6d1c59107b636ea67bc6350c9d202e405880c9157170475e487b86420a241c44849a42a362a41fc06100b633e41f88cf6906f016c8f8480ba42620fc325880b235602a4052853b23d1202e909883f0c96017c02d8d5f2426202c26e883f109220dc6d1887a9093484c41f864b00c2016c4558da310920f6c6c64da38216484c325805d00b63442405c83f1016484a41fd21312c220fc26e8da300be016c00e801101fe03c46774da392c2484c41f84dd1b463ebc0f8801d002203fc030805b239203c46788cf906e615dc67a82b71091472600e801101fe017402d91b781e2339a7d7c05d00b634747d7805f00b635ba7d7c01d002203fc02d88ab021620e407a8d029b47193c8fd91e123c6231c2bb8fae92c318dc172864e907f20548db91c900b625841fc805f1ade368c0ef83db107d368e02e805b1a3a017c6b78849056e17841b98da292c3018402f805b1aca36ec0f781f11aa225846bf51c9902a016c32791fb23c20fe46e751b7906e017402d91c900be46dc6855213a432484c02d8dc923f6193490dc5a310fd4866909805b00c236dc90bc8a507b6231a4f9c29313e548562ce83d2a427018402d92050b46107a906c8190551481e0f68d849db3381c15448159db2205402d92071b854826687812519e1481e8fd9077240b203445284cd10fd47ee05480a523f547fe07d8cd69db320547f2805d23fe3b62900c84303be231a8ffc061114a12cc7ec48ab9156077c41f51fb8c6a14ea8fbcd93024e34428f8d1f119e6017402d91f5824634428f8c05b1a6d04560f086ef022947be68c812319f947b600e801101fd47ae330908aa3d3016c6ca51e5814a025c0c751e380be016c6b651e180c23e7a8edc6370c9d475e331831f0a2e19da8e9c36723971d143f94d8783da361a8dcc715055546d62bb8cee902b46d4325881523714726085887a9b07063c1c2481580be016c008801f102a07446e38d6903e20a246c151b9a37221bc0c4880ca38f07c46a451b9814a025c0ca91b8a38b0cf48e1c31d0709470602d8ceaa37b44948ba51bb80be01741a6829d05c546e602d8d3c92c3004400f896105cd205602d88151aaa017c02d81ef1ad1205602d8dc68ffb20543fe83db100d46de0ef8882a36b016c6c851af80c2016c6c651ad8b3a07528d5c05f00ba0d0c16c51a7882e01aa8d2d01d002e07aa62bc16118ad06e630886150371468e10b821123430a748cfc31f062946660bc811aa32b0e341f983dca2cf00fc8b350cd808a43328c9c0190042009c0168fc10951463e23183e4a31b02b404e8194a31709cc8fd5187813a026c34785d48ec718e434945098a1226ba2e5c4290b961ce43b1517d89e604d28b9c0c3011545be1d28616a2d7005c07d516984b207828b3c0c100cd458e1e8804d0ad9458637c87810b6545663af8712a0130c74804515781e203e449d47838f961e642aa41558f0605528aac663063a19da8a6c6230c79452e02086a8a28f13743925145875e44a62a185548bcf179c2f49128a27b18e41a18694a25b05d482551238c4218f21e4c7970ebe16ca1dcc3b90792) (q (ReplayFast.packedGroup 6 0x4984565508f846e10cc015813d02e205e404c831100320e5c1d283a30d7a083c18f8663211e0934920861b20c216742cf861700ce48e431c82e909be16e45708b2f1272135c6c9529b88e6308a628cc510b7a2b2a921c4e70f5e364a920c433221700640ea508f861e0c7c3318439248541ee64d86df20fa31f45b248478a4e211a728cc7d20f618fa5abc695162f17e433b46bd841e0c7c14488ed086600ac58b85dd16ae1af48f34b578512467c3049240962f0c3c09e8171070923b622f85dc88fb3244847916c846f148423e850f0bfe181c94d8237084623b48854a7ba4c22c5a53cc5dd046619da476c1fd0d2a1a4419285c3165a29bc520872d0f0216ec2a28b2a8eeb0f6c2be472b8b3a15a211bc47d0a42143c2ff872b046e442a3b7c5450b8a16ea246c1a90ad908de94d85210a1e184430385ff08e2198421181fd0cee1a543488237064a170c476856d0ad20ea41e185850b3a29e424684c7098a2c02246c48d0eea1dbc3bb8781226e1f4c2dd8a410bca151431e8a9c94f329e407c849094f31dd43b78781226e16ec520854514f523b69308a790cb22a3c4768b7e94f329e45ab8a410a8a3942476c2951482151431788eca53f0ebc82e52998b461782395c47d25361484395850ea51303e494c472b8e5617fc885c5210cc24a22053c0a7005d1cae30886070bfe11c43954c2381f232fa395c5210cc207f433b8695046e0c94395856d0ad216741d48b5101f232fc2488aa10ede0a54885472b8e562a4c5c38c2317011cae5ac8a7d01f2197414a82fb0e561cc483687730cd60ab494ec5530921308e32e82950c5e1504611529b8a42143c2ff866119414a665b08ba1197f189465f5297878a1112902d2051fed42b614980f9215a3fda94ac3cf2527073c2b6528d8b3e0f0c20e4ea99d363aa433f8ea4a5171f345cb5277a0da0aaa935c097010e49aa937c7950f6549a60b880b0a4cb06ec15750f58dfe1f2c5cb4c518cb249843788cc9165241b42f9928c88fb49940978521085e198403f926918a249d493b90f508fa186c33b8321046608dc937928b24714a3607c82aaa51707f421186970d2a18d42e186050c7215b42b483a90786161426f928d00ce0ba49458c910e561cb43b987810b7615145958b4f20ba2bf2945ca6f0b7348f46c9447d885e1484330842308fa11141d4927724e249d40fe9239046619dc80e8ba50e4e455c2de85430b721ecc3c8926d838e30ea23ed277084607f4097807f085e49d487a928b0a42198434a85f90c7249b433b823308f94a4657d928f8b1a2dfa23ec5e10b0a4a349308a8f170628c423e8acaa51b2a4c5c68acf08fa28d2945c07f085e49d487a92730cc2148430c92898cee08cc944523da47a24ac26289429d5f2e0457f8b5101f20ebc2628eaea51310bc91c52698a4219840fe8423063e19dc30d9269250f2ca49308b2ca4d3083c09c831f24ca1484217843100fe1114943926724d200ba943c01100b649c407c8ba499931964664528586521eb2891c6570dfe1f2c891528381f20aba940c0f924ff124c93ed125055d21e60298878a4f709c42ed526d851249b293cc1af04da085a607c1df181d49b6190926ca4ef005c00a8217015604ea93ac09b0132085c014813aa4e718d434a527181b6040223ec32708f949be0b88192a4db09340d481d4a4d700bc222926980a20a2c12652658a4210bc04392649ca339442dd5267841a04dc05848559182232c44685bd0cb22152932c23b046a198403f90f52487490c33b50f584de43d40bd801d0161498632c85bd24c1498e660848ea4c3150c664485581f2215292ec6570c423202624cc490c85490e2fc92418d2a48e68f385dca39b09c42ee45cb88aa172a104c167041111f632e847c8f07161c3c151a5818e01aa768c58f1da10cde12d8336a333184c92148af806a22ba8c5c267234945f60b4917ca28b16f48a250ef84d243ba27ec47909f91efe12d87be88db02f4236442b88aa10aa3dec4510f79425e0d89240988f112491c4c3d82fa47ea61dc5bd212d30ce0bf918a986303848cc47a986561ea23f0c1830fc119f6064867c8f4f0c743d349d780e6198403b8c3d209e30ec03a8c3313ae30c48e69257188d05063308663028200ac86e80ad086605ec018450982fa1422644c17d189d230e92e807100ea20ac4618c891199497e1cb84aaa4bb20ac0e488c2a4b7143c30a9046a4b301cc03a8c909b03119413880b09aa7354c0f68d80a4af15ec464506fa0de0aaa92ac6090625494e3e6863e991308b43818c88a4a30a7416d524f86861d8a926c3250ec5492e2c581c30b82401a924c26703d1491e0fb90070f321bd2922c029002a0752921c31506360c7c35d4d21818a34828eec1e904ea4772920c2c303cd45a60d381e69dd3185416f4e15834245a2700ce011c2a3ba291fc62f0c4a18ac5cf523d9a22049c69b503b9b8e40ec6e5450981d2142291dc47f0a1d040e0be8102826702e42278132a163146c85847a38c421e8c3405239871e109a1b0c36106be0c7482346b9835e1ae291bc0c7234d48ce01e83ff0aa20ed2613c35d184e0d5a918c04b011548be26484cf165d40fe81f818ca45b03248d3522b80d61aa404e922980320f923c1c6230a821e0c31f5217911a131c45246af85261aba029d21700a5489e29184aaa447) (ReplayFast.packedGroup 6 0x19c4043844498ff19643788cc920da1dcc29f905c984f05ec1ae4bf181da0aaa054c2930559008601080a896fb131c5a64b718b7a31fa5b7c12f18f92a6e316832b0d0516e6015801901fd02a60548432846f0e94219416f846e16e40b74a678cb2151431187c11d5d05be0fe842302de299c9308b2902de309c533842303fa498454d842303fa49845b88a8e953707f42118b1f150a2dd407c8b6f0ede2a2666187b294cf309c0b781fd08462a245338a71168604c4648872f0f124a2a533c16f184e2a240fe8a6715352b1e1948b9720f2290254dc42301f22dc423a865b15462a8454c8ac70f962e5c2c38a9a958f1c543b886ff253a4a0a533c1fd08462b1c23a80f914ce2dc60988c7d20fe3242533ca6715312b1e53c85d894cf16142d18a9b14ce071c2a083af0ab212443bb879e951307f45448b2316e22df407c8ac716f62fc42c38b76958f0a541558713226e29041928329065a2b1c515832105120b941c04c2794f21a5c1378217005a10cc0568c93184d29e622f8271253505be53c816f015e099491c416fa546167c53c861b24f2413c10c8217002e00a401681b703520404219856d013a02b422f8435086e019c2ee8233051219dc1ae8ba717922f5463d91a917822e8c0b7803302654a8e9518217015e4a9621983a5072e418253cca79042e09bc138869694f3197c30d802d036e06a4219856d08be10d453c527b84ca49ea951c1b7035215a2950c26523994a6e10b802d08654a2e27e8b188fdf4a2c3f7528989a22bfa943c4c716a1494e1498819197949061958cbd2123424434151ad82f2038409e51818c8242f63e587150ee2498a847c5f5091d420e892848ea0bb17cc156849103760ea42b64fe597ba190a38bc71719793f8632b90f49d5f1f2c31f4ea9a4a61eca728c64b1a6d382e29383db1fc131463d98c23a0da0aba3fac5c51b311ebe38982a88f47042c84145b9846e07f421186bd0b7202b4216845f1ca219c421a85dd0bb209e411885851c163abc628856d0b3e14fc30984df0fea1ebc53d8c23165e2c745708b2b162a171429384cb0f45308e72a8621172e1f2c3e487d50ee21ec43bd87450ede16ec1b38b4f15fa19fc23984c5097a41741f88fe494f7308c59847af8f5e2b445698ac3157a29ec56647f5908e0c948cf813d01b60bbc3938b2d1d521fd2628d08f18a24984594926116ca2e145c1847501f22e5c3e587d50e2a1c8c3d88745055613dc1b385f30cfe16ea847cb2d171a2e045c78b9701f240ee0e38ed19c1e1f2a53dc52714f53abe13c81fd183e1a5c302861f064a15b4757926116522e0c94d8b4c9d5f2b3c1b387410f9a18fc5c64e0b815a117c107820d209e07f421185a30b3a152c8888fed1d5e49049308b2903fa498470586450c9640ec9288b4d16ca2dfc5c28a310a4e3b42705cafb169a2d945bf8e0b17093abe59684e11d5d40ee331830b06be185c16f80e509113abe7578b8115fe2d4407681c7075e131493f4fed8c6a307a728c45f0bba198c18f89b503fa108c7f688351ca11ede3db903a9ca349847288b289fdb08d42228663063e20d41d48b2d17022da407c8475038e49f42484f69962e307a73fc527169d39565808b6b16a62e24705c4c50a4e17147f64c2396da2e446118b5494f717143d14847965a1fd45b48b8d16a2149c85e47f596fa11d494445b9846e1af433181fd00fe108c2198021005600641d183a5072e04044238a7b04f208d41188ca30ada46b433885b91c160c9418583510696185c174861f1cfe31449308b29146203e43fa8e549cff2b3c5c783670e821cf43e68ffb0d06424c2e185d90b0a18fc8c04e0b886600ac00c8101041e08340fe8423233e468c30486951c160ba46289261211e2ca2705c20f041a468c73f45b988660e5c1d282310ada008403f828b046a00ac00c81010746083433181fd08463da4705830b225a2fe430b91e70bb2168c323864500ce4a1c2dc92a0a50f3abc5964e0b886600ac00c8101041e08340fe8423234639fc95081fd084606447054e55997a40341b54e0ba48249845c28a3101f20cac7058e549cff2b3c5968b81171e28d407c81c7065639fa7b4c6351ed146b62198397046a111253dc847046e10cc1d283a314f6186c2ee92391ed21824345919e9ed3198c7b44a7b841e08dc219801903aa29ea7b4c61706161a52768c32b1ed13a5e331835116ad29ee21182370d7a10cc010802b003204044238663063e083c53d824d087201fc106808701620c7c1268087010207f474b8187225a467c1488ed1250d308e23a8c229da303e483781589d2f083c10681fd1da206141a581eb05d24a1c07c8e971d1a07b473e4ed1841e0c7c106866303fa05fc8d18b5705d24a1c7688c5124c2423e5c28a3101f20cac74d4ed1970203e40e38e7c94f726d421c824d235a1782423c237086600ac1cb83a507461af43318423025e0c44187813d013205e40b8908f046a08c42b688470ada07f422286710c2e29ec76892a1a4c22ca2768ca7b03fa4984728cb65170611d407c8cbf169916b62ca85ac94f72cb430f8a7b1ca2479c2ec4e518b0a2da47288b8c94f71a5c31c92490bae0ba45c38a351da22e32423c43300320e941d181fd0846186493986170c6e479c2ec85a30c8a191c03385b9165a498453d8b1f1672284c423893aa483))))) (q (q (q (ReplayFast.packedGroup 6 0x1c7465e8a39053a4b62975c59d0c6e4ba6270864ca0f7195c335870922461c743bb8585091e124c2fa83a920f60ab2973c0f900fe198c216852116f2496c620851d23024b9626384d115d531061e1859f088a41848908613251a018462052e3888a44842104c418c360f0c2cf844520c215bc308860500923102970c7970ebe433a962d2c51fed1c0e2a185bd1876155c1d48585088a17642f080810b8609e42d98703045d496e216925b01f214745c089c1039217040e982af0e3a19ac07e8bfca5bf1ae492852dda0da1dcc847d08f05594b4689380f2a4b7196421680f90a3a108c968925b25ba16f437886f920da1e048f6897181f232f42de8971219e25aa96ed25b0cb203e428e8423137a16fc37886f920da1e0496dccbd147e433c51d525ba4b6196428e85bd0de241b407c81c7055d496e32c80f90a3a148496d925b0b7e1bc483681c1055d4b6e14e8423137a4b6632c851d0b7e19ac37386f120da03e415782ab0be633240fe821f0436326c805812f064a0c6a968c65901f2147496892d78b7a1bc483687cd0ee64b5615782ab0bea17a424885510c7d4b4e32c80f90a3a28c44de8cbd0b7e40d2968c0f90a3a2df48c052cb8c324552961c4d11fed4abe31a8690a2cb07243189164a55718c42c390c68793170c1e4523d81f2147491e4505863a141253dc62314f54a262e185dca50f0a4c1545271a51246028b7c3a322dd487e90f866aa4d71be43c090cea4cf16742ec525b8cc6260c4e5831d136947b60e482ae912300b400c8890912f02bc04e8896a19f15142e285b29d5317fc33b4bdd84f21782450c31d053a0ce418a4897851e23b2448c3a5072e47b241cc0f9230110b63318423063e007c3348517136a10b43fa8b571d2e32842ff85f90c36143c348830f0b862f7428e88911136228441c88970a86189c2c38ea90b6510b62178431003e145c5bc8663063e26d4334842d24b604dc28e831f00fe2cc44468b2d165e1884961885519460a8c59482450626150c0dd8bdd219e400a216d243003e145c2168663063e26d4597442da48601fc00f8517063e2de4218820f24d6199c107820d03fa10bc2188b7900fe108c598888d165a1884058802f24ce10b4287834b08e21844508929505262ca42a1926f16e1490e28e801e9cab0a4c72a523da50e460290ec587229946062f39180a0f706ec2b7471786561c5a7f8c1bb048939e61d2854a9cc30c941b34e5583760aa2705ce611cf2051c6f84c7f81f233242f88c7e96f3121c09c850e96b7071c80345058cc60cf45ab86950a0a1e9e30487a694f7161c31f48478e361c743bb866b0bda12423fac34d0f7718e434a478788e632ba216c50f0c2a467a0b7c419008a107a00fc31f02de007c9678787255610e421a8249049609e40dd87f5064a10b405687bb20f60d440bd817f0866411c1d2829120c216142ce859f0bae0ba42d8924316f227cc72a8a18885b05bc18f801f259e1e1c95584350872092412581cf0fea0c940e681bb05060a2c13c861b0042413c331807f16b62f740c9842d0bb200bc2c2859d0b3e158415285b106321ac493880e10c2e3fc41af82c9108e487453d8b2b163a2b847058b14a43b137c07c923d1d453fc6192834d05d2490c4f98a371cab3fc490e47f583760c4c18b92550522184c14e82a5255e418409e85850b3a167c2eb817905d216c45bc8b2d0fea29ea5bcc4df16f229ec91e8fe51ca94aae965878697bb01fc22f8277204d2de65c68b8f17ba2e5a3fac7f516551e1e0b7801f259e008418f807f0f0e10e4124824b0506491496892ab16f202b40bd843320b2442a5bcc13d16f14aae189831705464aac0ea52d1863e49541a88b5b027a307c3049046a4ab495434a507b82e205d418b47bb853a0d2c18947878f0e0c7c0b787bb02f641ea3ddc31f0f760c4a3c3c31f02de1e1c83dd0470f77180465047878cc60c7c4da816f003e4b3c09792ab027a00ac152843306263da41928787165a2c745948b2f16622c542de85270f751e1e014816f08461e1c32c92d325a209e40ea824b0102402c2de907aa5a72b0c55e8acb15a6149c31592d28f0f1e1c9438b8ca5a716f434252d1a48a0912967c31f0cc60a24122824911da10e44f384330c0200ac18c831302f604f200fc521003e4b2e30d8ca09c83014c43f485599464b0c0e68244803f05bc290831f24b604bc965801f0102215200fc011003e3902966c1c725914b2e03f816f085e148418f925b026e04e42188ca3258609140d58b5b06254b2632c85430b7a4b1e81b8556a58b0a4c5ee4b5b99462d6c81352c3994600bc0448248a2c319642a185bd22c1409e651902701611e2e0398071117e22743c58c7ca55b026495652c1a2ea0aac14989e2a57f06244a852bd9da2190295dc5230c3a32863318ca09c17171470552b9a156190a92fc07f005e03ec92f52b795f64ad626b8950a56702b41af52b184721112957c17103264ab609e809d005610ca3c3cb8d16a22da45c786250f0e13f2955c01500324aa609e92a7815a10ca951c32113694a76255929b81b603ea945c523078241e406d84aaa353198483fc5230c3a3282443c053110d22160298884a0f3148c1e080fb0955417609c820f0a46499c0178087079a1112661c31f041a198c0108c1f0d2a10cc185835107460e941cb861720ce) (ReplayFast.packedGroup 6 0x1a5c348834f06a2182410880b1255a177482380c516fb19d42224b5787920084331807f063e2df46508f6916ae3a5c2fc834f1986409a4ecc31d067a1a5c92a845f0ba627642195145a06e44a2891c7390eb141ee07a848e891b15242464e818786106265fc51916d131fe30c8ca116fb145c00f47038b8a1c0a3a0c7910e812dd62a192d896df01441e94ab78b8a18a434049718a4e2d32282c3c90a0a490c4b888910866117c93385d90b3e147407c9271171925c6921850512e12766016821092e303e428e8b8f12e22e0214bc5c103921bc47428e831d023a248368773089a01641d882ad0bea0a6414b848f0d3a12bc3a9919492e3195c4e081c912d7170490f45b78b46194a282c6590a3a0f24211801f13b216dc28288910866117c9338b9125de270a282c51d084625ac28291610392170c1ad92c88a0b108c4b585bf0a3a196485f875f0de241b407c8b830a0a4b6a4b5c9bd0846147493081fd201219642de90bf0ebe1bc483689708b6f03e432c851d084616dc448843308be17642c2859f12d62adc2df90bf20f61d7c26890cf15f92ade978898e92d703e432c851d138a16fc3788c7f20da1f340fe8cbd2012291455b8a0a8b6f03e432c851d08462dbc4b585bf0de241b465e91ed16ea170c2db81fd201228c25bac35b16f925ae07c86590a3a26f42de926122c21bc40fe85c520da402465e896a96df03e432c851d138a16fc37890bf20da41f465e91ed147e2dd45b788a093b3147400f83c913fa147400f89d901f2196428e8423197e16f48b086f10b8a41b48f689be997f1964211912293b332fc28e801f170a147421191610b860d6c32c85bd0de21e4496491450392265c84a89d89fcb07249644cbf8a3a007c07c83c908463f9465f845f086622445c286590a3a448e4de85bf217e1d7c8678b7e997f0f2428e80f9003e3f944fe8cbe9fcb196496b4cbf8a3a17642c28b7d1709260e2df898296fb26f42df8b7d22453106448859d167710cc572c45f0bb12ade268914c93fb224444b8432913703248c54847a24e124a282c29d20120ce431b82e50d720b6a216c63705ca0b6a1e4c07f085a10c42908b7907921fd428287750b86211c65f8c4113fa268c44d8ab71676285c5728b1905263f949618b409fcb163426581c11fc927f63fa89fd133a496c59552c38b3a49cc65a85e1064a06ec13c89f2a4b716fc21185450b661ecc8368a1f83824a1a506c3db0b1a132c50f49fd8846259450a8a0d13fa16fc2a2862f07b616cc3d987930b2215f265fc3c9108e1fd42168cbf13462cd459d8a17247b07249439083a4b61c6265fc5210eea170c3fa86630846196465f9273136a0c0c287847121060a4c96185bf0e062ccc2a2923ca58719644cf89a10b7a150c91ec63125a5420e21189650e06284a65fc423166e2d7a641c13706a2143c3038694966f16fc3818b3319062cda381c5bf0a8607242d98e110e05320e2a285b30f661f3453d8b2896bf267c4d289a10b7a150c53d8c830b65262e50c8965142628542c385bf0a8607243119002908f0f242908b79085a01fc4238c4113161fd465f80f90a3a48f45238b1116be13148414a1fa5c619024c5c5210eea170c3fa8423197e262c2df80f90a3a196433586f10df21c743b98781197a16cc2f88545091e287c2638a42997f03e428e86630c3619dc2ce927324320c0c261850f0c2215a483081bb075249fa4c5c0f90a3a4bd465e871b0e3a1ddc3ea898b08e632fc24784c51329262e4d992c313154bd607c851d12de258c978c4d123014b8e3e8876d0af9211e1e4842d0846141497887f51702211c5679273064a27040e48a3524a709f44f949cf939e25b42a0863124a5211e07c851d0a4227042e081c9247a2e6c5238cbd0e321c6c38e88470eca1ddc33583a9075e401c2f68b110b0a123c26192e2a5e314843ba85c30fea21e2969d26f0b652a6e14986310d4921e628e916125a51dd633186970d22181c2fc8c990a1d18b62a285c50ee90f2631685210792186c8aa807f085a2de462092f115622cb44ce8b3100fe10c42df859d10f232d40dd92670bc2170c13c92410fe62a6c9758a10a5e314841e4861b22aa18b455883c90c5a2cc4597842d133a2cb403f842d0a422de46208431084616fc9788879196a06ec2f0827924821f545cb92f38b322b82920c7450e1a1c741b59241045d32d62b78569079e32d2978c6210b0a18fc3e587b125cf433c595496792ce1e82970c5850bc14b660e38556879318b4290842d08460f245985241829a0aba1e4c3c92481496e3b2924a879319a45968b29133a072492d85430e060f242ec525b8a8616142ab92e1165549065968657230616fc37c87650f02433c59981c90e05460e4cf91610b8a26828adce07055d429e8ad85e0995f460c2f04c418a42198c62049678e8a3022316c42d0a42496c28e861b22aa108c3168ad30cae260456785bf0df21e048678acc8c5b03e4331842d0a424b9c03f8b7924b6310428e842325b2195c4b392f10b3a18b49758caf1402131450e4cafa5d632ba316c62d065632f492087150b861cfc85385da995f287451a84730b7e32ba978c65708462e34977c5bf0df21e04976d0cf1711259e4e1898f12ce13144d5496781f2147497589ab12ce420e239908319794b6607c851d171e271432c85bf0cd6)) (q (ReplayFast.packedGroup 6 0x1e4e35c83128df7411c18a826f04210f2600f83c90d7b187429191548b5b18840e492bc8793007c29183c90a8616f40df861d0b5a1fd465086bd084645842e1889719851af628d89b7144e45945b345ad8a46187465085ad0d7a108c8b085c30cb216f437887cd21711af621191610b8627141ad8fe48b5b150c2de851b16da18842d643c9837e007c30e852319420f22320c40308020fec7e143c9803e413c1e489fd1566148c32c86f10f9a19041e084452242107420d85850986190a320c6590de21f345bf8afb0c46163431f43c98a3627f45b241bf803e187428f9155037d055e14980f120de055a0e5c62b0a86171486783db0b121ecc3c9857c837f007c23f851f0a1e27642178431039606fc5bc807f0792221c42a43c98c82147c2118659138616fc64b83c88c8311fc28f850f13b210bc2188b7900fe265c28f83cb08fe12ac33480ed0846270c0e08c5107932e242a285b30df60f220e5c1bf003e11fc28f850f16f201fc21186bd086210bc506851f079611fc25580ed094a130c334850f0c3a209c4618ab90f96190431081ca95731c543d882af1572433c0e089be957307044e24a0d88fe147c4ec89979c82215237dc5c30ee91af60df801f0d7a196438486e5079611fc28f84ab01da143c09786fa90ab04dc18f905d10a925fe64086f10bd249da37dc1570102111235ec01f08fe147c28789d9037e0f2c25580ed094a130c30e86bd104e1bec461c66319321a52413c6050c3e331c32081bb1da11bee2df89c50c4219043e58715055626fc4c785f30b8a28344d541cb8c462e2a0dfc01f0d7a06fc37d8b8313862b440e481cb0e7e30240e4814f02a20abc38c84f1221d1bee00f86bd037e1bec4e181c90b7a147c23f86590de241b43c8897e8df706fc5c143ab8a8a28320dfc3ab037e2b2a1d5cb27037f1af44cb801f08fe147c21182f10a1e19a44ec83ab094a0ea466b80ed15c607240df8555931e132c4d543ab898606fe46181bf0392072c3e58643243a164c57e41cb8a3e11fc55c41bf8a86147c23f8827131e164c32187cb0f321c543d885570aaa2dc42d981bf03960ea41d5825d0956306c07686fb05560a6434f4b27803e147c35e899708fe143c4ec89bd15f64ad40e0928f0cd2190c3ea827d24812b8e8ad8c3a95731e6438a897f987625fc15749978d7a007c23f851f0a1e27644cb49838b7a260a4cbc47f0a3e19642118ab50de241b43e68791157245842e18775132e130c25283a9225230ec2c981c9131d265e92e8fbd0c8607242c989969573196437887cd08fe147c287812f15c603b425384c319023fdc55c86230fea28ea571c6590e121b94378906d02ae0abc15589bd0be6087c6644ab9a4ba2e1255ac5bd156716fc4de4a138f9603c4370815293b30f04945898b8956011c222497f875203b425546bda352007a1e4d2ed17210e9628f847f052f014402684aa803f0a5c59683c9003e2ae46208ab9003e0a5c1e483a513b20c7433189b50a2e108c4c585d90b0a1af44bf85bf23050e9655c801f052e0f24740889708660e8c1d2843508462ad42e18a1324e60c9432c91611566267c2df827d2015284e8b08b3915662ccc509899f0656430255ac8971986425457184231d02460c2df8ab495c72c9c59c89a7167e2ba40e4851b0b124b2255ccc7f003d2ad64bf8ab51666165c5714ab58cb249aa4bfc6590d7a49ac4bf4a2b9652492c4ce497f96663f944d049658b8a433c87190f28d7b2ce47f289a6886b1864331829d0c6e185a00fc2970792007c4ec897f0c36455428b86bd086a224421980af08be23b42ec82790b0a12348048a2b12ca2cba515c1c11339259632c89650b7e1bc4508906d250d25964d38965181e2682246c48d042125fe00f8297165e0f244ec897f1317117c219802b0baa0c74055833b04e204f418b497f87921af414b85dd0bb20a142c28e810cb2262c4bf86270c7e1f2c3cc8a2b0b7e1bfa515c99f13df16f45ba498ba01222841088029005a4aa235ec6bd259d25fe5098fe512c9007e14b83c9003e262c55c8f69052e1fd44f78ab50a8a189c55985bd0b0e2d5c451897e9317007c1e48f69003e0a5c1e48b57165e1fd44c584230c4e28ac2e18b5f197e2cda740c51b163932fe28b9161165128ae34b8cc3064a117c47685d904f21614357d0a90c7d007e14b86af165e28ac31082970792413c211801f0cd22cac86787b30f9a2e5c32085850b1a130c7408ae0803f196414b8423003e26742df90bf0ebe4b9a515c297166121e62e191528d5f0a5c1e486af10f22cba4f9c29d063521e658e851b10f1273e19589f290f316f432c86f10f9a2cc42ca8b968f1716f485991288d5f0a5c594450588f22c6a14bc3c90a0a27647b488790a0a27643fa83c9209e108c35792731fda0c942198cbf005a00ac00c838b072e2d5c3c581d702022e045678cbf1456196c23a80f9052e273a515c9bb1456072492946af879214143fa887916ae32fc5c08e971736291c5bd89d50a8218c432d84750b821aba74bc3c90a0a21e45ab8e971701409e2e086fe9d2f1fd465f8b69170e270451a865b0b824aaa4ecc3c916ae27625a5c473169521e628283c910f23a5c7b4cb5713f93a5e30d91550a2e0f2400f89d890f30f242828b5713b2225c3fa84231986170c43c4cc388660e5c016802100fe) (q (ReplayFast.packedGroup 6 0x4c061528120a5ff09bc10b51cf83b2473a102c5af040947e68fc8030986b0b7c61a82daa517221c5b543a78c2a184c1d3523fa47e4a2a97ec273202d292e552832714954b6606292ec96970ca41b44b25886210f2282c50516962c924fdd2d913f54bee19489da961f163c58752f98382352a6becd7d1a9507d60e081f4a5ef07048b652f585be4bc60728616a5df026c04c835ca5db23cc2ee4ffd853e3ff2479c09b11e535f69768d7c9ffb0a840174a598c423ff24fdca59065a27ea54ecaa10b8a2a72976c1ed1abd2776194832b13b9246e193891aa5cf2c542938b1ca5cb253c971c52712854b7e153839aa5b7013c07f52d986560ca44f452d781ba037c30b52d381ca0b8a968c2a105b54b3e0ba835ca5574aac6be52c3852a0a4c4f052bd8b1e231a95ac811172d4ab61ed8f9e971f0bbc5c752ab83e2357a75ecc1905511fbe3f78ebca553118420f529d933a131c26a88f0a24f0ebc893416f883e05bc80e45ad839216b2945c62916b949de04d809906bd0e9e1d38b38a4e3150c2d9516588be4592832c52720c949b6134835ea0cb11e4832526b85ce193a930c84d08d513e627c90bea227444c117525f869e174c349450588ea141292ecb4d099e254292dd06b0711050e0a18556a4a70f0421e5243899e2562920c3bb095545162e09144a43b02f434d4807900e155a8a2c1c90de21e4483682af055203b42f9914509551e4e1a686390f2548360858ec08ff716f43fd51ff8b8216f44ea51ed817e11a2403c765100d474e0d0910384a2440a800c5c10b7a268a3fdc63d20021fea8e8c4d5098e250a3c9c29d0f2649428d4c29324191e1631584790a4e1e14849518ba4e641bc29b518389c248628b2c07f23a145861738cf68f2b0a4c3198794a29b137432651458752156a442c5430b6908b60e488850459443e0e3910ea24f19648a251138e1a1e82887d2871c0e1fea871c1c921833b643fd50b98a8a271a859d00d055542a60ef857ea0df42142329272a0bb117429b500b8bc213b420e4ff181ea449a7f2c04701fd3f0e830805103a12ad63318ab49cdf39bc57584c912553ef62d092189ed302bc13888229d2f119429b4e7981ca047227cd07d09f139be26284d3128539061dc906099930b141894cc396ea144a660c029005a122265fc0f525a132be04e853a99331bfc3f68680964f0cf45934c978ba21762640c1a9166531fe32d865916d131462e8853698830a4c31382ba984709f41b34c1b96720c4a607cc1b25ca303a60dcb15165e132c5704c0f960213145a94bf181ea3a8a5c7c11b05b12de622e845f255d2dd622e853a96e30c5418b807d16712d7e03d807d062d2d5e2329024967f2cfc26784d715d52cfe49584cb12852ce615182a5005d2c9e18b831500fa182459347a78f4e283259bc65b0cb22dea599c26504212c9e19e9073062e09c43494ae38c4a189c50e4ab9815e14da55ac31315671aec30b4a0d867a1a524fec0552225276666084f8918711c42fa88c2938b181c24b864c932f474c341498b83820aa24bfc5271d79230e5f884aa912f06b40e8488598461c1a441c29d069a0c523bac29d069a0c4a27bc73f06d5056627b81588dcf402419c92de8bdf088c15745e992fe178c2f78e668b5b2e5c1e4d0030f9617cc44141438bd23b62010ced10c85007e00f8143004106ce5a884cf12a9050e0a1801f0a3e11fc28781b307921af428f847f0a1e198c4da830324e618746509147159e2e3c5c089c115fe07242d68a350656494a2d6c1c90b8210d429f827d0b2e49043d0855689ef1b8c373906d0cd617bc1554143803e147c23f850f026e06cc30e807f085e276444281430eea230c65085d3016213dc23f851f0a1e276444b83a90b59259670390068b5b2e345c08b870b5a270244bc445018a1c0e2d285e089ef187c30283cb0ada12ac25281bb01da130c38141438366007c23f851f0a1e2de40a184f68b5b17043c144f788fe147c4ec8885085e10c403f8b8f171a2e0457f86210b2618fc3e5871509ee12ac25280ed098616b227bc6210c7e1f2c3cc842f086201fc1d4843709ee2e1a413c1c7250d13de2a087830ab217040dd84f7138116b609b85ad055e0c7c651905d1fe1050e23f851f079612ac0a184448e074af45c645ad971a2e042d689c089ef0c7c82e824a8367007c0d98020837f11e427b4021804218742918703086600b401580190746497a0d9c1bf003e187423f851f0a1e06cc31a88c28e07455465088968367007c28f81bf08fe143c30e8ca107922ad400f81bf08fe147c2878827079a10bc5bc81b3039619148ff41cb995e17620d9c01f037e11fc8a386630a3e2de435e850f0c3a19dc18383c9104e0f344c583a90606328409b84230c2e39e40d9847f228e147c08d82e3132e072c4b289810e062b324b2c32b12ca254c38bc0f103121c5a4cbc959138a03c40e48ae29317172457d8b4d16fe0f6c8ff8acb094206444a880f1031239ba413c51f08fe262c94e41cb946628740e58a008793147c23f859d079615bc1d2929c837f007c1e481bf104e4aec42a86bd084645842e18997090210cc057809d051e17724cbc42310aa45842e185bd0cb21bc43c88997075249b24cbc5230956111460085dc904f007c95d8826910f149c5a948558a362daa413c01f0d7a0f240df89fd1705) (ReplayFast.packedGroup 6 0x50e0e38142a6ff0bac43d537d818e063a99bc5230796129288cc465266d203619686270b1e203488c8b969c5f05f4717480d83be20326c3cd871ab1473e3378245239d4dee05d80bf1a7931760d38c5c8b5b18842e085aca6f31874330851f0ced4dde1e1928d09da15ba844c67504913b868fc8397006137e602784a495b72b6c7708df8a0b7036c06f850e95b705346fc4a559f0e15dc7ab49f795b6295419689f69fab058405e86c09ee309c410b4f6d8c62077c82d4ee3a66a1a52736c523095939968e590889c1b38347b685731ee138362bb85751fa937ee6fd814b028a38326fdcdfb029a3b8a727ce4f1bb1397e6f58e5f028e39d272bce57028e39b2727ce4f028e39926fcce09028a37e2770c14b1dc14dd60e381c112d14dce0218896a6e3355c0938d08a6df07a480b82cd2169043e06b810ea6db4b5c07d536b835a31729b4c4eb02794d9e1b78676a6cb05045d642fd85360bf29b1c17d02754d860c09140a5bf00b401592dea6bf048c6ef535d9fde07a407280ab02414d6e0f480ab22814d6602080fea6af450408e809926ab0054033535388b60e7409f535195a606244ac534987ee119a350c2bf2692015435051b984ea07a21e4c0f52371050e1e485e502850f261e4863ea69f03e428e9180a69b1124234534b8f9e4a1a9a4c2bb057e05ac08753478a46111295ec5c3192548ee38e916ca403146c37f48a38a861d943c088a30aad466e190919aa3930144719405d80ba2dc4070802ea37715ec2ba8fa09fdf42d40f34ec982da12c49844ec788ae4652757c44b09664652730c45107220f7261ec0e11879360e1b8867692ef05b44bb48d7871a0fcc452c48b0765160e2c188a5057d234628f923a91973d8415b8f8a918f1c84460c7151a51229625b86a4911b3eac7ce85771ec121fe290850e90871e9c421813c90df175c20e48438a42210a42cc0f91979210e2fc915490530a5417e480d85360aea3fec3c7199d1aae28e84928823048c6a140978cba0a5435240618e2a197414a86a50dfe145c461405f9abe15ec6c64053882212aa008c01d0022025c46887fd00a621fc452805f0c6e323c406888d01fe03d4355806100b612e467c46ab80ba016c673405f9086025c468805310fe22943fe806100be0174406810b1052323c90086ab095e3b1a414c8a51086203408591c88d57025c468805f00ba480476286491d910296355863c812f231c31192bd00a621fc757859f118220a404b886f0c7e1f2c3e887150dee360c05282790bae216442181c71fdd2166311863f0faa1d143e587b100a621fc2cf88c11cc2235c42c91bb0d5d21663dc83250652216414e831303fa221446540a5814a17728ddc32523762164194876311ad46ee8dd88d70b8a232a82dc29b064e0aea052c05310fe3abc2cf88c110524af446386230c7e1f2c38a80a51b070c7c4248858814b170c9a388ca812f20a495e80a5012e0a24190905b0b864d2446b87b9064a360a9a4ceaf20b6170c41483210512231c029887f0b3e23042a08623257a029404b88cb268e1e942bf92010686360a9a3c5bd0f321ec480388a39146221282dcc931051228e0dd81fd048920a6463805310fe3abc2cf88c10a82188c95e88290b82228a757c8c70c464af482d8eaea6870a242f04e619cc21d8a90bc2890bb5416e029887f20b64d0c460505b914a014c43f88c70c764d1c82d83c1242d4d1e029887f00c2016c20e534582163b2a82dc77100a621fc1d487830cd2416c1e0888ca687018402d928c99bf337c2b65217a42e23429a0c68923cd0cde0b38336a4e316f493848858b7a2212929c52324a5478e32f88349d03147474051298b7a44a2457c0b7115d2a8e32b8aa29ce3147c73851078cb613ba629c055220d17be0b08c5289ef01548f142278086426a112c5ef0cca089411384f68bdf1bfc378873f20da17bc1b54ff181e60a547f8533f81f245d2364c6c90c7d4cf632f86769ccf03c47334c9d8ba2327299dc5d101614ce6217850ca66f09ac86f5335868e0d1405850b3a1662d2a140c24d04960a0410b533380f201fc2214fad8b8a3eb2998c07b00fe144a997c4f319c14cb61648616a657181c30480ea877f151c1df9060814f028405350bba17600c2994c6130c0a0b7243ec4cf09ae21f291fc621247d4c9e19488fea64b405c16c53238a9207342b4501981364062990c171135d292e5258adea63f092c126856d0506152410b5311849609341418216a1230ca4848916ca3eb0b3c30b422b83fe08aa555c58f15552bbe2c78aeea2b334dc8fa8cf28b6b07fc97b91590b69318e5dd8c6317453e6614a931e9f2f0f6c5b14f8587961112551c65d0cb22a8a7bac3bf090212aa791c07b00fa411a715cf751c563c8a7bbcf851f2e19fc7cc4f2791e6177a719c07f262138be0c183149c4338847bb8e33043e3cb2710ce210436088c7174e219c420874793531f86520bf28e7cbbb0062473c5da531d812a02841475315815e4c525c7c029171d0bee0ff82faa6370114354531980a2418298bc58f15f943de05590f6a62b027414750eb912210ca631d0eb18c608745dc4fc38c2606ac7e1531382f626ba635c02918d54c461cb802ea61f29842688a6ea60b4c1467f530d83be2caa985c10f00061d72984c0d1021d4c1e144824ca60b346c981c1231a7d)))) (q (q (ReplayFast.packedGroup 6 0x1b2402c3ff1fad2006064806a8ff3005c01683d28bd3189c8d445ab81f24b52272c07f00fa01ec18b831b0cea185428940d79c02397a050c0a101ae01fc92982038a3a223a06bc8810142222406b80230026164c10180ff11522312101c07900f618ec28e82031082222c402887d09ca397a101c51b1169028606b807f0142080c45492531026164c40042038142004c01180fb1112080c46780f10bd2035a101d3b501ad028605080d7040622542c3881709aa2262101c07b111201e4009802301fe222c72f80d70c76138a050c8db01ae2224009802301fe222c2c280a1113e135440e40a184061fe405180a100f201ec32c85af0b561c24705908d0de21ddc2fa8295052641b415781bb0ade17541d4849110a6075c41e48db81ae222444588db2302227a46dc013004603fc44585e984061fe42d585e8840701fc03c807b0406396a456c0f10bd1225640984d5112922a629183cb2665222604f8095031d1ea673287a881af035c0518027027d21d603f8079078610fa439c67508810af6190831d057921a614a90b290c322a4726485f9c063b6c0a58e62909706240788e629017028c04f88410a6d0aee2288e52845716fc11589df0e0d035e97082bb013e008c009858501ae25841708c2901f6202c43a881701e2212a405c013004603ec01280a1202e202a427c07d00f60a7418c40d781ae028447185911112009480b884f2519202e03c807b101646d4417484f812a01e4009807b203e1f1c41785771bea393c0a2814b1c09173e60c916c85774b8406b85850576173a425c18919d5173e0508095002601f4012807b051e4f3c42d836f208e0744309856885774b84170807d00f6161415d885b27960cf418c83730b9e182432788e285770b8405180a10576212c31a884f0baa173c6bb484b8b0a49aa15dc07900fa214447182e90c62077c425829327960c7c192824b057606ec9a5484b8142027c1ab802503d6214443b886b11c60c9c52a482f9bfa39622e7c0a10146175401281eb278a15dc2e7482d8142027c15e83568aa3375c2a88de281af035c170c095002640720ebc07d00f61e3206bc07d00f6035c0eb82e10f1b0d344f942e183ae035c6d9882d278e15cc2bb86790562028403c801300fa009403d858519ee405c0ea8d451ab634946718d71033a087c3c68d61066e0b843df478d8cf20b1c3478d0b0f1a35b2416c0a1002601f4012807b0b0a236c471886112c221d480b81d5038e45b46918d471a8a1c5417b81f113d5075e06b80a1013e16140eb882d11c62394430896106ba21d419480a10026009480b81d51ac207bc6a6482d83ae035c6d985850aee162c050809f004a237446f885f12c20d744398329202e35820ebc0d71b660284009807d004a01ec14e831903ae20bc2bb858b105a070480b8d44905f004c012807d00f60a7418c81d72012028404a88db105e072480b828f238e351206bcdb3013e008c009802501ae173c2bb884b102e04840ea8869021607bc68445cf8142028c2ea80a1004a07ac03f8d6700fa22b206bc0a1004a07ac03f807d01ae173c6b388ad9b4a35c42b988e08b9f19e404f807f004601f42bb88db109621a40908597102e042c6868d171a3e096422883910b5e173c891901290d315dc45640d781ae15dc46d88ad0aee212c04f807f00f2008c0908597102e042c66e8d1708a20e441ef911b0ed6346405c846881af008c04f80a1004a07ac06b81211a15035e050802503d601fc6b3845100f2338c03d8d2500fa356c33c80590146027c03780d702ca1e346b6868f1ac2096c17b853709d604d436c867b017235a23c6c07b1a4a059403f8d670722114425c84f30a5e4e3c3c6484f814200940f5809f0046213c31a88e3024222c42bb85731a1635c425c86891ad9213e30480a1004a07ac04f807d00f60d8418d8d75109e238447488690aee0cb46b04d759dba028401281eb014601f42ea8d9d1aea36942bb884b11ca0cb44304da59ab616bc6b84d759aea16bc6d24d9d814200940f5807f1b3a345c6b38e0d056e212a9e9c4a107a54f4688d83dea79f4f2442d53cd838e35329e4c07d00f64f229e5c07d00f60c7c18b53c9863a0c5a9e3c58b11b94f166de85751ac936ce0508013004a405c6b281ef03aa35426bbc07d1aee01fc6d98dbd0b5e23827fcc4dd1ff14f0e33a83c30b3e11142b793c18dfa1782768c595038e3b445cb53778b3a151c2f0813f26ed4efe2e48440a77b00b401582a6a777139c7384cdf8a460f2c66f510f8b7a443a9dcc51d14dd4d8e015848518ce4d8c28653b78cd2050e2ca8142a76b130c73683c1167d4ece18f93b1041e306a9d8c02f02722dc2949c3d125254ebe2a481cd198d4eb607c8902a757142c812411181a204429d4c627225e4a1a514c05114520f4a9d3c1c7038226f22f9c5f305514e9630d861d038e2ca29c9c0f127254e8e07c8ae0a743021c126539f82d64c22364c6270d914e7607c8b2ea73713445945399815a40a29cbc4d512a54e5688c85d8a72718749c8c0f9126d4e3e908842691af00ec46b538da66214da9c5d2e512b14e2614a938783fe0bfa95ac1c7256942a631890a8a70b46e49c1d2490bb507d660c81f48f4f05dc0b887a686230c446448ab4a703070c8e043a38746141c21952f585b60b7c0bf92f50235040e63381030a19) (ReplayFast.packedGroup 6 0x5dc6ea817d20661f9c093810d08de1b321eacde907aa1f9e05e8d6c87ab044c6f28cdb0fce103c2048def1bc60f540898de526a637a42128dd900ae056c0558de7071e119c3b587670e9a1d74919825904a6375c6ed8ddd035208c410847e78226379405683ea87ab01dc6fe411399b6044c70641ef87e22b72089cde9022637440bc8dd300e6056c2128dd900ae05cc6ea80bd02fe378412f81811bda0fbc6ce41139bd2112c2128dd900ae056c0898deb03de375405e83d5097237b40c1817d1bc2374c12f8073223a446c66d8e0d07c30fbc20b84131bde1f9c6f143d59bd207bc6ea80bd089610946ec805702b6026466d8adb1bc205ec6e9807307aa381488e911b07c20fbc0354e0587aa37a40f78dd5089602f42128dd904a6377470283ef201e0f82702c80119b50f5666d81131bd610946ec809907a92b6e6f481ef1baa112c05e8cdb022637ac2128dd90132097c00283d58aee469c6f741ef884a07ba089c425022637540f7c1ef19b5044e6f480bd07aa049c2128dd902262b6c7024e0d813201aa705d109042d381615b8de09bfb4d4c6f340bb817635b66ea811519b52b6e0ad817f02f6060c6e8903321f237b2394d22900cd109666d80990156109480b45fb856207aa2a8d01d19b50f56671874b0d990b3606585fa807b00f41c680bd089601643b5874b22363abc8ca8dd1095e37b488881811bb601d40ce825d0d3e1b040678dfd024109fe00b9016822b0b346f281151bde0bd46eb827f1bd10b360f781151bde031c6ef82f500d6375c20681f31bba226c1bf82cd20ee0bba0f7cdd9022a37bc3948adb1bb904560f78de50aa237641ea81151be107be20791a4822b04540f681ef1ada377208ac2f51bad002617b8134800b05ac02a82b70006447489d914900120782001c003000a0452701c2731c0330f46ec4dfd82be05846e882d31bc137d607192f09b6711242258de726a637926d2c3730fc13676226869a9b0f060c347853a9aef032420785e09aeb1dac3b386c7261535c6009807f012a02846f38def00ce37a42078c2f1bc935b62eb8dee9acf016c06480b09abb01d412d911c985f305c6ae8c2f1bb935766ae8ded189a378c06480bd089248b480e8deb002a4d243b5911b1d5e45fc6e84d5d817a1124233876b22363984257922d1bd530be22480bd00b201dc68b8c2f1bda058c34d4c2f985e057c0ae8dd11862374a617cd1700b201dc22480bd22be48443ae8767185e02f46718dea985f105c866806b1bc6026404e8c2f188d345e127825104a6376c8868dd8982f0fc46f1804507de1aa23acc3df0aee37ba39bc1f31bb91ca617a81ed1bad15461ea8df104ea405c00b901e87ab170c2a88dd107aa1ca46ee43d5989a378c22c83d5246e37ac8ca875921d2031c276901d1bae005c86c8dd904c215ec0cd81e11bbe0adc1bf8c171bc11ca60638c4b1bc60f5422c923700d637ac1f791951a2e37a22a8cde902e615446ee859b98520dfc6ef45519be211641ea80c71896378c1c68d5d1a2e0f721eac3d5204637421eac0c7097214e46f64065802a019213fc1f319b637746ef83d51bd6065c6f184ed1bae09fc02d80a1223237b41c68d5d08960dfc61481731ba212e41ee87530e5248ca13fc3d51bd6065c6f1838d1aba37c413f8573202637743ac84ed0e6e15442cd863b22ba377a1eac585018e0f542618d67083201aa6b3c045203d35761fb83f119b637ac0cb8de29ab70b2c6ef43a388ba0e8a6a4c391071e37946f18d19881201b261ec1ed1bae37a42bd8459017e09fc6f78cdb20a20bd46f58dd519c60fdc3b5911b07be0f841c88d19095e379c61e8dec9a8f113c6f44d2583e237ba68fc5c91bcd30f60af815d1ba630f46e84d19800e095c05f844b00b21a6a388d1111bb509fe12b80bf089601641fc81f103e6336c6ef8dd91bae0bd48768dd51bc2058413f9013000e1a6a13fc7111a3207cc6eb8cdb1bbe0bd46ea81f11bb243b46f08161017e095c13f82190896016488d911d00ea1ae46ed4d1983e207cc66d8ddf1bb2375c17a90ed1baa0d946f04d17a2361dac8f6471187f2112c388874b23d934362258de8994b056c8a04adb83de13b46eb4a9f998a20a2525c407231d2916611900d131527de64e85dc93cb36b41f88dc290432b6c410492793ee2a7c1938a44923727dc195832913c9243e46f891b124d237e46f890e93f727ec5254a3f9fee28fa560c9f5065a294a471c31f11c523be07880f911dd2a062d285d893d70f9c22249df93d60a2468b89de93d727ac1448d0d0c3a4d6430c82ef09da2b046528a8118c1345e33883e7219a1112089c15f0966044a686c28913bd338e2259348826709840994c5381a2314a66ed34d0b5e1da49088428958318641778c0495032a049c949eb802a0a2c14489ea9503186c30c93a5098e071c5c14a2588c604fa4f5d01d13bd11a6426846893bf18641778bbc91d340c427b800b80160f72472cd971abe07bc6a548e3863205ec18948e1a556365a46fd327120123767e181d291b734c40f78d32919f0ca419589e0911333c44448d02918b039c09d488983e233ba43ecd87111221f44448d48913f405c171489986564bea44aca81144a0c9c56048899b0e07cc0f78d5c90fb07c46a2485383120daa41ec1830a7520761f88db0902f20042f048138192)) (q (ReplayFast.packedGroup 6 0x9ac7028209001a37c40048dd102ca01cc36d8de500aa0244223845f08ca1b046f38ded1bd21d6c071401d801a37c40048dd102ca01cc36d8de500aa02446ee80bb05721b043ad801d08be11946f38ded1bd2038e1c884b90eb20f7200ec6db1bca00246e8810d001a37c46ee80eb026a15446ec82b71bc2361c6f684b90046007405880bb02ca0244039805505721b043aa802b11e619e429784eb09e6038a15cc0091ba215446ec8135056e37846ee80eb001a37c436d8de5003a008c086844708ae02c48c38dec826b1b6c6f28d0d1bba04d46f080bb001a37c40048dd102ca01cc36d8de50122033c89d84b91bda068e2328d86826b03ac05d80290bde2f5c1988dfd1bb503ae05d800d1be215446ec80091ba2059436d8de5019e00ac057827704e237846ed82b705ee10ac5eb813508a20ae2006c5511bb21b6c6f281a301d615446ec80091ba209a46f082b71c0a0032075ce050db637942a88dd901d6068e61e8ddc81d700246e885511bb200346ef82b71bc21b6c6f2845902ca024403980550d7e1ce4075857b021a20fa006c6db1bca11640048dd102ca024403980550d821d6c35f90e90aa237642bd81e1187a00340cd8ddd07be375c1f785b119b503ae36d8de508b215446ec857b001204bc6e8816500e6015404880cf17b20ac415080eb08e2381435f86c1227643a43ad84bb187a0784006819b03460f7c3798de907f207ea2a8c0290aa202ec86c8ddc8aa317bc01486dd04da09cc1338ddb1bc237742a88bd68bdf1b6c706453d8d1e14f2198c0091ba201cc0b2809100aa1afc03485ef0f7e0cc25ebc0091ba201cc0b2809100aa1afc03482f70dda17bc3dfc36303223752377c1f11bb11ba604e83e48db700246e88055012200ac616844708c2116c6f68de71bd205b403b87e70d821d2c1f483ef269919ee3778e148aa30ac40f3442b8db601a48c481a1056e1efc13e86ec801300241b0c0150136154215cc4eb01c710cc6f34009804610ac60b8dd900560cdc6f780091bca35741f24009804604342158c171bb200246f88c3d057100260118c171bb210ac19b8def003a043405880091bc22f6c5eb83611bb6175407180e5005600a43458617042e08442a583010516158412643618056038407180e50856008c00e810d0162305c6ec8e4d016600246f080571ba601cc04881fd06c21a3c6f681690d820464997887f1bcd0d860868361058e377a215c0091bc2305c6ec805701c2374c03980e3012202742238e050cf610ac6f286e9187a37746ef8be706e60c64147442b982e3764702867b1bb6111c04e805701c2374c039809108c2116c2318ded1bce37c40b484f30d8204642158d4919b51ba66f8846508be37b46f386d982d213cc912467b8012378433d8ddf058e329233dc67b08ba00a400f82168cf703846e980730122111c60b8dd900ae19ec36c86e91be2447488d809d019e00540148de7042e0bc48be8ded08c237942bd839107be336c1f780668dd3033c014846508be37b46f38dfd22f900260708dd301c6033c014832517d236cc36c800908ca117c6a38dec866f04340f882b99bba08266b38cda801336cc36c80e11ba6059c19280e3019e00ac0148e4f0412379c6ad902f1bb613ac004420980562fa47278e0501c2374c039809102ce305c6ec805701c6039472686bf231236cc37486d9064a033c0148bdb17ae356c2ea8ddb0cf21a240d082f7066e1efc30b8209026a0ae4159853f0b7e441a727c0e11ba600ac07180e51b661b6419280cf005237b443f8d479bce45f417b8d4690ff21fc2194e4d944a38366868de49b6738140708dd302ce305c6ec805700e6024433d8db31bd12fa65f48e058fce37a26a3cd5b1bb52fa66f880e11ba601cc0488167182e376402b8d470d82046435f90e9005638146f68be90af615d46f28def26a60fa46f384071bd213cc6238de297d30c9460b8dd901c60384014810d1ab6376c5f48e149c0b351c0158a8d1bca4d8460b8dd90af6015c0708dd300e602440b386bf21d20c9401482b11c2a468c6ed4d5b842e467c1084c179ab6305a6fec2f1042d305e01481ea8eb3305c66d4091849e024436ec029202d1b5e8cf86b906350246127801d004600a40868dd904a609646ee8ddb0122328c10840919bb209646ed824f0052085c1308df108be379c2318de5072211946f68de904b2376c1298ddd04be378404880cf05e20c3c6e984f322fa1b5c36e911b0232311c6f18cdb189a305c3ac4d9d82c636726aec40f19b517361af86790b991c466ae871088db043408d403d9bca0fbc6fe85730af637bc6ec841721c237ac6eb803d08d937f66f2838d08960fbc437c3df22361dac236459b9bc637941c6844b00b201fc1f787e7021a11744378df10b36375466d805b0192359c8f9920f04d237646ed8de10af605849e88d5c8b3704342cd486f88ba04341358d6710dd347e15080e523e919f6231810d04d6359c00980a10cfa37ba56dc0771a3d1ca613b81151baa016c08680c906e635c499d835e840b097410244f7a0a2375c0f68dd904ff01ac354809b04fd11be10b8425863e09321eac4f707b9044e1ce8395087d043666d810d07de044c6f280ad01321ca2086ccdb1bd20f542248de7022637940868deb081a1722086c4251bb237a41ea844d1bda060c6f081811ba2) (q (ReplayFast.packedGroup 6 0x315e2de85c1130930f62a285c50afd30be1268247063e3dc2616c3c3199d305e9ca85e0982b39bc5708939099a2c52601c52309492fa61bd819097cf12843f44bdb80ea453a5ecc04f27a52f5e8ad900695b7081c2ee4aaf85ba0b7c139800688ab115434a4a4b8c4e431a4f8c33d08aa28324bbc1c712211f0632e829b0f81244637c866b0eca1c74488493d8b8207243cc8715122317cc2ab490f9d163bd40a68e22856f3c7479882b71d8523a630982a1053e390246fc4d50a9641a48b545f78a8218bc2fb486f8b7a449a41fc3c30add161e2c38623226111561c1838122321a4a1cbc45d072d024622a80908fd3013c2dc83d28103020410e8e2a8fcf30941f247e5805200b465a83d28f7f03e4078893c8f7b14749404759888a1484219843e8eab1fa434a473b864e0cb455742bb80ee0aea39cc095013e064a39bd1e723fa0c4a394c32126f11c4665d90b08de730941f446efa6a2064478046db93ba27c2363d28b172115460e38551055d1b0631a85a48cfb34c469a81ed1a65142618785088cf7010c35445fba226155a2f7c523136917ae19e906e8b9b17ac801459b8c4a188c5a445519c0e1562297c247049a19d418f8a79088114b62228441072f0e5c21944d58056006407d4493a45e124c26a8b1489ef4e5c59544bb80aa01647234493a45e2d4a236c17126f910ae215895688b305f482e44479b2634440928cf28857474449c43e18c0e185416e43df85120e021eacdc91b9a19fc6d0436193ca36da19bc31d02750cc631b82b998620b7213fd1f71a6d09b614a85bd03924e240ff8c8702960ab2132c2931ccd08268de849283c308a429682a883370f047364135a06a287a08fc51d165d0456309860505b5044e13b90e4821b03f48ac40eb81b604f2067c8df121e0cac1968910817702f46014091871e415a00ec43f209e1484222400989723ada003d0b5202d000e66d80031bde028400e8dd9000e026c04e8336800f00246f280031bde00746ec8577000e37c405081151baa016c08680bb1bba09ac0488de90162379c22583f908ca0e444378dec817737640018d24807b011480e401d800e37c413a820721fa005c6eb901d000637bc06487368013001c6f8800908c635dc1f54009800e37c433e8ddd08c6000c6f780a100b6043405882750ddd001e2e185d9000700246f880031bca103c089918e800700f46ee8d171bd21f9c08a8dd5000637440038deb082e13da003c44b02be049c1fb84b3003a001c4744009807a377468b8de90fce04546ea80031ba2057c02a844f017637940048deb024e338c2598d74801337940048e00803b049c1fb801c8177103c56d8de90fce113c0018dd100aa00f46ee8d17022a37540af818a807b04546ea8d71017600f46f840bb9bd204546ea810d0cfa02446f28c2f1bcd00f64008c4d1bc637a408a8dd5081e379401e8c2f1bda166c6f3409188be09ac6b3401d82be12cc1ea400d88960fc43f24009882e09fa002c3951495000e23686db1bca34346b68005017637c400e8e05000600346ec86db1bca00246e880550122033c00a815f2062447466d8127223604d205dc0150176377482a8cda81771b6c6f2800d1c010016001800d1bb21b6c6f280091ba2024470280bb1be215ec0028de104d2380c6ee40bb800600346ec80091ba20244067827704e237846ed816b056e48d2001ce0500123744001815f1ad9000e0068dd90db6379408f8de1000609a413b8ddd187a37c2001c003003a02ec6f84003801237440068dd901d6377c158811f1bc21b6c6f284b31bd6000c6f6805501220434360873b03be066c6ee8da506e617346f8419b83da07c40cd40eb8db637940048dd1096637ac02a809101d5047e36d8de5001237442598deb001a376402a8091056e03ae1b080eb1be2007488e911b001a376436d8de5002a047c66d419b9bde375c8288cda81d700346ec86db1bca00246e88055012215ec05d911d229230f40f08ddd0336375c2768cda81771b6c6f2800d24ae3762006c0031bda1b741368ddb04ea37c403a809104ce377405d80091ba201541398de102d61b0408c800d015e043429b400d801a374c36d8de509d6142c3de8de681c711749d540038052000c6ec80e304e617ec0018dd901c600246e8816d0db6379425c800d1ba602440678e05227601d46ed830f24f1038e6f086db1bca033c0048dd101c625dc36380031bb205b402a8e050e21038e0018dd9056200a40f340038012374400182b701c63782001c6db1bca03ac6f8857b001237440b684b90122033c70280032275038e0718ddd0db637940758df10af60824292810d0562377c1b9835f255e0bb2104c6db1bca00246e880cf04ca09a46ed8de1056e19ec4bb40eb81c637740048dd102da1b6c6f284b90122033c086826b1c0a007489d80eb056e375460a8de0803b00346e9802b005201d403b8ddb003a379a075c0e31bba38140048dd102da1b6c6f284b90122033c818913b26be0ac415b8cdb0e523782071c0091ba205b436d8de50972015404880cf002a02ec66d81151baa03ac6f880e320621b04093875b026b37ac08fc3e10d51038e01480751bb6038c7b840eb8db630f46f240e3801a374c36d8de50012374406782f1061e378415b8977023e315a00ec45f042e04e4219400d803a00346f88023021a) (ReplayFast.packedGroup 6 0x1f9a2fbc33d18a22832249c49315c116ae7038558892730542d586190bee2bec24985211942264c8414493892646062de8afe8927147488986f10ee62bcc9d184be802300442494d81802236027bec0111ef941f6008907ca0e7004483949f1802227c26b6c0111ad93dbe0088f6e877300441dc4f7f80223dfa4f2c01113c911560088454982f004460b48e9802223a23f2c0110fc945f600891c88227004408949f7802227da8b5c0112765457e00893b099570044655515d80224e62771c0111dc5306e0088c1aa29f004499a4c9d802232721d3c011074d38ce0088e329ffb00447fe514d8022496a59cc01116712dc60088b70996b004465a512d802244b28a4c011241d437e00890dea097004482550678022419a877c01121dd328e0088ca298e300446384a8380222a0a835c01120d540a6008902881630044058402f802200ba7e0c0111f8116ae57d85ab224b4edc58045ab981e2c042d585bd2249314662886928b57444c37f86f10f9641b43b985aaa27749f407945578a82071c2ab923b0f4144c657f8afd131e09b492545f795c22bec5308aeb08e617da7d7c18901e23eba841c51d22262bac07c8786a0f730dc28847af838e15041498a9b0f5d17de14a911315fa2bac424871d0bed1466841884888eb146423a80f5055a41ea893c5c1028509be10b8f7104de1a4a4c9c5c10b7a264a892c8391621448e2908ca0a233157c30b4ccd8a3e3332889c65915fd443614685dca20f004403c8fe5005e3f041ddc3bb180537d618790dc987312e461c45ed9bea046a052c5e30bda0292132c62704c943ee1758386a1f303c490d50e98b4633da872c34305c5334e28f8cd2a1c7342c0f68d0891b7236c6a150d988960f72868c293197d43060dd883e9ccb0a4c7324ecf8a821542465c8cb1d9d42ce25092daa1633ccc78e857b1e7509b63cb87a1226e1c3438e826c972711fc35849f1863a0cf45af89f0961b42c45c98597161942c62c8858b160d207640e8dc69bcf09bc6f3481d903a36ea796cf290c963cb284dd3610fba49ca6b9c3cb0a4635ca846c5a1229915ae302856a996f181465b47cf8f9e0afa0d3c549034e15a2739d1291c2338449384861a2ce10fa42fc85f10c1384e709814b028e39ca709c003028a384a7bec07b24d1217e42f814d028a37ca05bc0b71c6a02fc71840b7816e02e47be5089812a019a7f3c4092185386e10d8e1a8dd30e5420486e8900b0fd44024fd19fa23f741f88fe68dab1b5433d46ab8d5603e415649fd80e627f23c2c1310f09213618f831281071124233884d0105124e7e084aa8857124c21546d58daa069c83246d58b3e1b5283ec6610c2e41ce2438485005d419686c82070bbd1b5602186d4a0bf417c96d856ca0bb195c32e8aa498b3147407c921e987307bc62c8c389b0301f46c047db80e61f6a82bc17b061a23122acc541038e15624b8c97117092046408863ca06b187445d5033867a400e18e83129ff345fc1714ff7803e089a7ebcfb123763d927c4c4650bb93dfe7fe932c9edf1a4c88c86949ed30d647c44c19967e2c02539cc1903f50ee62cf8a7326460ee279bc5c104fa070c2fd4f31888248c421e4ef5a3fe272c2df8b949dd3071c4b2c8490b16259276ec5650bc13b6e11e85e09d93120c07d45598b161562763d3370c22331a75bc58b1ba5391e32684c31c8d3abe89284be8a5b19d42964e6f82fa4372732c6272435397e28d8af29cb714bc2ee4a6b913229aa72cc6230b1e18fa729cf371efe07b47b04397888a0e5c2204e4f85de3c02726c0f1122d244e078891299cf049c6734a7394e64182720c59b243529ce65581cf0add27969918e4084e70f8413989e493b303e453946df8a36054c37186df20da41f44ec4e47a37a12fa700c0f11c010bf619382fc9c2b2314838813a9c1b0a54702c1c71ba5380e28e8ab09c0306244344931925a16f44984dfd965216f45964df18cea37be8b3931b088937b62a980209bd7097c12d8f529bd30bbc5574acf959e06244aa4b4b828a2d2a156d1250559379e30486010c1e185470544bd88f2149c25e4de596be41ca61ec6291879338e05e8ce2903b0fe440e4de388624d8a6f0c63726b5377e2ca92b49bbb198c8e74db3889e47b2670c0ab1b65326e28e8c9a8de7114467045fd8bfa1bca0f7c44b03dd376e291924098c743ec6314dd98a463fe26ebc28907d937560928ec8895f12bc7634ca78cf248fa113c51f194d016e02d822685030c841404dd38b7a43026e8c62b20c937362df90e2990f1704643422d8b8208b26d9c3451ed136960929302964b14845924d8786424c1a593c31d164d320e2998c829aef021494b4d75872a0e7c255452b8a564c226b8c1d303aa06a484444598a1611626b6c04d2135043e0b2810e9abb142c8174d4984e232324f2c6071dd10d861b089e507ee0fcc6d5436186c2369c1fe8db48de71814309860b0de5351e13981e89a6b45ec1264d33a28e181c6474d258b3a258268bc531183d107e21088bd083d024e0bb809292cf259c92544f98c560ca45ff91cb2125042628d813109f1041e084810721a134369a1864b10f5336e0259172997716440ef8f6e9173176423281ca874b0e9445c43df86420f7a355c0f90d551e0e3c183a914f61f2c03087c8994b148421883bd088530fe14e80e7187d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bbe28f90d30ac62bba7d4c2d3239e0f2c7d44aab944a2a343484935877a4182263c6391ff244f2169d1cf126a0f0c16991cf03a243942634935a39e074487082d2898f02840e891cf098e06ec31c865f0c3618ec2c290e10ac6014486183bd1ffa185c8b883250bc209e42d884df0f6e24d455551718c7216143b18695074645c4244802920ca4b4a8b8c0a10b0a14cc64e85e1018a4312870c58520c2151c64b90e0a1cb18e45268343227a02842c290e500a20ef49a18ffd245e31ac7fc50e58b0a41842a390e085a7473c2c2883f05a52fc60c082e285a718ec26f91cf03a243942c284c725e615a4906917101b20b4c1778bf0a2e318ec0e891cf0b0a152483286130c22186c6f450e58b0a02842b4854920ca184c31c8a4d068644f41718ff9022e47226f4c6390cbe43946f450e18b0a178437e875886a70d4c2e98762a0430f2c8304fa98b0a15ba793d04f08312f8606f92da961f02bc09f4af1815632321b6c36d0ced2bbe2c283bf0c36028483086110c16181457844c7a5e616642638aee91d349ec10843d195d205ba0e8c1d1239e18ec1e8442181161bf479343d1985a181430586110b0a0f0c05088e90c362c3c6f483d109c6108420c83e700390f462c283d11ae52c3e61686050c16184441f861b268617640e5937308c64a32574ca250bb129669468049003924be0c4895287a3036407d804d07a11f9605085850fca41840288ffd245e0b8a3f2c61322e10f4605085850ade15a41e88caa8b1b184c8ff41d1967e44c431d81d105de16148e78ff524490e0e33d931b0add0b4e2c78599125d07465878585239e44c47fa8b3f17c20b4c90f81d121864c6c5e68ff50c3617842ec87b717d6170c2908ae914b107467fa8b3f0ade41842a4838303a2485c8cd88f320410e0e07e8c31002a012408d817301ad0b4e2c291cf22623fd45f091f721c20b4c2b18b3f26362f3405083bd079e3ff4618861b01fa48bc63592f50236181c16b80ad03020e0c7d486750a1e3a8c574858d0f7d0b4e05091cf0b0a47dc87083bd079e3ff498d8ff50ad21f9430291f505a623928fac2db2452405a870c56f20c215248708115068231ac08d4ff587963fd499b4be1961e2cfc89891cf0c3616145f0921f01fa47d498d8bcd0bc217641bf8beb0b864c14290938b14b148be0d38207242e0742914c207050a176a8fac56f20c2184c30291718a9243841714be1a3ee02842c280fd24520ef41e78ffd23ea18142b48c6b03a245c40d3900905b20d0409d85e10dfa2f8406b52298ade41847e1860523e9489607e8ea30b1e1efa90fc5852445483e3ac8ae5087d48360508585196b15bc1de8cb4a3ff3f0c2b451f78b0a4d0a8fac2df23ea0b72870c20721c2176a587c599161d47d60d392fc95d33a0431d8c0f092620e4574493b92762d328f9c593251d47b688890fd04890e0e1c0838305b20a14166492d8cba24b28e7c595239d47461f0800692e325c45b248df91be4db28e7c58f16fd472e2ca9290a39341ac2f0410388fe147c0814caf813232ba898c63b09cd434e30e866108fe185a631d21318c5403606485e09ccf328c2f04df9808212aa6f8c3530161377e1a4834b016135b629d817d0a251b5e29090c50a1a021483942b9853a494415c86d69613277c87b4b079bf2129a578cd6d095529ae9218b5494bf108c92943a588fe0e92526d13d08ca493a3c2c51b0f0924ee26784c7127527b68b6900d17fd263661882e2874b187433083a4926b434c1b3492d8cb22a62451c34101610ab623980f9055a123a44cc51b131913ee27d8a611bbe2bea2aec51d15c113ee2ae84fb00c62bc403184cf126913ee0318b090c4e24d446087cb09f5202e30690348e7716f445145eb83fa375a2aec0631416280c6ef89da89272bcc2938aea885b10b44f6842d0e762932216ca6b064e226450540638cbe124c30e892d0c6a297c2ae82e5068644f4927896113e241bc40585d30bae0e1c0318177204a31c423f8de30eb20f347fe800708591576249892d14be157418e93790c6a17ac498c33d141a17dc812817d23362c9a2aec493125a297c31a861d0cbe216c58381d3126211fc68b8a5d20d617bc7f7855d1be235f22aec493125a297c4988afb160e18d442d8d1714ba41ac23f851f0bc21614325855c92632c1c57d91311261297e49686350926297c92f8e67069a1fd48de829d069a18d430e865f231611fc21a906902360b8c9b782dca37b0a740c0817d0dae0b8a8d1c29d063e21348cf93792222461e8d682e29ccf24b484d8aa903220b9c8d14b0794be4aec2494a5f95f6298414a8afd0b16461a52ec53324e605ec46849319262276a4c9c5370ea924c68898a5d14be299423c87ae925b2c04498892d063a46f2496c92d1cce2c1c4c94e67828624b2583c65f0926298c4984aed8cbe298e1909034925b298c5768625052a24b45838e669c9f197c83f49319262393c49951bda37a124a8e3c3230ced1e0e2a086230f0524c6727892d1262050a8dec65f2069393e5548189032230642738e4e89f7165431e415582aa13ea8dac1ff110946a63cb875f1109468e4958aeb14020624906519595720d5a698d3711a6146261bb8f6e905b0d0c416914e96af1a545ab8692960f2c1c49684cf15d9461e7028afe8abb129c25280ed131e0ea42ae5083a77a) (ReplayFast.packedGroup 6 0x43ce8a18fdba6c21a527e8d0dd02f605f434a4237888a011c045843d013a08da7e7c39b23d13f2e03f80951e613f2620a84a48bcb17949634ac18a3a2cc247fc8ff0879233e0c48152864f0c9c4678ac09f8b1bec56980ea99330f049a34ad3815608445694ae58fe643ca1afc31306be2b4e189817b208d293e05781ea882310446814a4ba1ae1762113c227271528e62668f9c93bb02bc9594895949628c2193ca9715a60c9c51c46db912a1b6c19689dd149d201632b8c988c8320143208ae51f9e0fdc7e448059fa220147e583f91f892b961fe83f31fb521fe28a8ae510fd436e0c48ad09517196c32e8a8a9987330c2874b6796ce2e2a6e0cdc10805218e43187b69dc319b477084449c23481c6b5415f82ba057c5d690db1751370670883d29b5b13cc6e04403a45236b420084031b5548ce22b844d1b6948be67681ed19dd48a66d68db107fa371a6e1c02b07a536b66d68dc307fe372a912c4630d2110462088d1ca1f315242b64fb19f62364a60cd0f91831487e60188a91f8148366a78386a1f32cfc87c44438a46110a6b1cd6507e6358a7d1d20d0aea15dc7d1520d9eb615cc7b352079ad20ff46b151ff83c641241c24d7b9ad6481c6ab426184b209846bd51cf9ad20fdc6b24e11872a1eda6a7c09b0156063a640c23119012c0e6a88d5507e2353a249c4931605207670891c085a70b4c40e51cb97922f0c1f88bc4a26b36446cb83ff1b153b066c68ec11b2143e64ab84cd16a53ec66c883f71b193dd653a90d7255d3b061f88d8a9ca302bc89a4de79f463d9c2bb8fb08deb4bf416f41fb8dea07ea624cd431ca234fa5a5ccdf11520f2c2918f75088a012400893af011602742198698918719a4604827d11850eae31283aa964b3e645a5917484eb09d43494a9b81f2268a2f8c51d165912462f88490944316fc62449f98a8a171485449f58c123dc46f3869293df146c5b24919a2ce313412646c98c4e18fc3e58715197a03b48ff93a885fb0c9c17e81450d91242e3b6858091ff4d4c20d42a3863e0a8c107904711c603aa350c0150241035606a86a111fe24342678a2091ff1a8447f89548d431a8448380d50d42133c50e49038c4e3c9c31f49018a362d1a350c8ff0c4e035451e863f0f961c54350885912711a8629186a091ff189c51e829321f11a86313863f0f961c543cc8659098632f407684ad167e3b041e3925c85db07342b640d5947a0354176890d0fa627e2176c0d5147a189c31e87cb0e2a09941768a1f11f50bb606a8265124a28f4313863d0f921c7c3e5871505da246419386a085db0c7c51e86270c7a1f2c38a863b05da03541328925250e06ec3ea8745159e06448e548c18c7a23043e54807877a2c9206aca3d0cb203544f789010c861f2c3ea87050e8a201c47585bf04fa302462488c382a207041174807947a03544f786430f961c5440389090c364d3c48185230796230c4858a67052a328447f49ef947a27bc3e9c6430fa61b440c480f1025927be06a89f4900f150c2de81c7100d1a8631392870d5e07b462040d593de28f406a4393a05e007a06ac6270c7a1f2438f87d10eda1f2c38a865905264a1c65e8039037a473c3df854503be2a6c15f858101aa0e4c25b8d290d4147fe0dd8cde923b03e4078891ca3eb079c00b86a8a39f1c54404d287237a32f2350c8090d41472e1b5827903da09142b38ef6a393139c7634f058b3e20fa4f7c63b05da28f44f7863b032245ac7828f0109ce105c69b49ef947a189c31e87cb0f3227ba8dec1bb01da337a8b5d2bf1595457e1f4839f09492c361a591bc905b0cf441645e3a3962c3225ec62b097917362f185cc9c13167c7044be189362f826fac17b1be932de2d08cb69bc714846f14f03813a3c0a49ac5471269379e1858de69bb712046ed410780aa041a188c30f0621042632e810886630b9419847118cba1c4266ec44919b90aee02c82ba8bf717042fd515da6ee30b22e6c6650b99020613c80808177058c05d44e589ca457a02ecb5f00b9419e9e5916a9e07028c8ae4c1b96be306a760c5bd22523b041d4851709593bee0788908869f0d441a790669d832b8c863495f8a3a2caa423c293108d0cae4af89090656248a704c3c70add30e67818eff1c123bec77e8c391d810ede07d802f076e00420bfc18102fe1a528b8c6270c4628ea872c13721ca144430a8e2ea1cb04dc2894aef994608c44714927803e144248dc91b124d28f651e858515de473c870cc97107e0f0c61685e10dfa39fe2a38758990714846414b679cfe2d9a51ecaef0b0a17840e585d908be28f48e744218092108251ec83f07861bf421f496d8a3a28424b4ca3d12d216f44b64a3d8b7e170451e498398ae260c56b5001809a00ba7e1ca77099e245a7d4d001133e16fc59a4f278f961c5450f4de98a3a2ca2682c3c124a63fcc7934aef8b324c5a423c51d01f2211a55cd14f23f90d6e11f85de85a734146d383ff1b69074616991cf06b607423f2c0ab15710d6e1e3858506b615bc1df8a252015074616981d10c72197c8e7861b0c7602842c28fa915de4c8c0e783bf1ffa00bc7e0861720ca158c6f480d919a61f92577cfa903a2473c16986390b0a31ac7e18aef0fcb07448e782d30b0a0efc33d863b09ce2cfc3f2904385de364a3f2c35b0ba218e41a1913d20861f92869c3cb0add)) (q (ReplayFast.packedGroup 6 0x2edc4ed801915ea00b417c858503c62edc32f866309f632cc10a801b17822ee489f842d05ee15dc14486a703fe264227dd2e105f1078e0f1913903d50be627d801915ea198432a865f0cc600ac016880d17a6079c5db89db14ca280c5038a0b140a16f42e2862917aa175c8c88f711776274c5dc81ed175a0be47ff881d09ea27fa532c01915ea00b40f38bb703be2c148878b0a93b7276c0ef8a6495eb197c331916700ce02748648ee0901b1984331880d15ee4bec622480d8b3a0e0c5e944fb8cc6006427d8a3d188a198c51e880d13b6244c732480d8262198432f89ff15f2203457a4c458282182c32f9365188a16c44798066a733064473447cf8526077c3e78a1e83eb287c13e81f48b6b16fc2da539785124e4a9cac27d270d33260a68c08931b0a74664898ca71f167418f9323271d4e4e2ce85e0a71f167431b906513191fce59287f28b5b07442d653898a4226d29c3c1c104554e061a686929aab355c6aa83f71aa142260099088a6ef031c6254b258e8a1c743988b24a6e3073c0e6802ea6bf0b9c31b82ee9aff2ce418d48dd8646237418d4d659afe36ec0f88d648b63167c2d8856d189a17722d8c5b10bb94c162ce81caa453192c2f05203882a4c6a497c92f1599267e0e0899ea1eb014402593109b1f363c6ca84f31a4d17360e885cc95d32ba420e5083947a43d2424d18f0bb116ae2d58848a01f1724861843c97cb07245f24da5a1060f92687c1810bd9342e807800c8ea30fc4901400b8d861d4425c845700164782684ccc10359341e08e9141002a026480e44b39a1e341c0f692290966342a683cd5109663422675c17502ee49ca673d30519ce36940948d0699cf339c6754aab984a2aaa687d35f0966343a689cd9b07ee367a36dc6630cbe0d64018842317821b6c89f4cf599ea04946894d8591124dc46c281251a1e07c46854d859ad607c46c253719b96049468e4dc3802a370a9b7c09b01320d5c8c5526987ce49a403546fb95a604f437d536384d242129afd2291e554d6e6a391b921092aa60c48aa89aeb35d41f4535994ea435c348507187d23e72150c2a120e14d3e89782ae9f93105c7e452f58c0e4bd2029c053094d4d2e0e887b89dcf3a8474e83f11d3d37e60338c4b1bf11aae355888e9cbb137484e4e13987620bc1f88dff9c263b9c7098dff1cb94bf697e820721094a4e991802f039e32d2140c017039e022414042ed8a920bb2668c61125263f021f0c6610a424a8a139c27307c132ae6688c9494b329d49a983e9073e143202dc59f0c360f0c7828c2d126a31ac308860b0c0a32ac02d8a58a693070415653478b8a16fc402533d8c4a188c5a7533b8bfa430c830524da02e33040034a41877a0f3c7fe4797a70207fc3cb91a9226e170c9268a40a67319cc64490b4a66b148483d40cd810e0332997c32108a94cb628e899ca3a318dc30c91d105b135d626a8d74a64f00a414f8dfaa62f17b4834811a86630a7419c833111414c2e26a8ddaa60f293429b913ca5eb184430a92f4a4fb30c493e92f284db0724136530398e20922928c63924a14bce28f92f2a5f704c45344b9f8a4610f2589cb13173d4bce23f8cc2857318e41a682b8a5e3459c2224e7388460ea473943e186ba0f82928c34d24a13b263928ec9033537062989338962f13a46e046038c062c5a885c02d22154b560e4921ea5a718ec2d245958b2a4b4a95acdd7256a361a969d2d3028716f40a152d3a5aa4b4c3e552d595c618fa969c715104e28d239dc32105121cea968c325258f0bac1ef52bf8e8e429290fc51b136d44ee015813c84db09b48e051078f961f5438a8b9d0e8a2c92846c9511a5228c24fac0f52275199e1e5921e890306d44fa40a58cce029208bc2a1022d0eee24083ba996f32dc8464e1582823852188c30906211b5e04a86d682ab146c0aa4d9d808e441a66ec0bd1b3927f61c78cdc898f0d0c26342ad8a3a0ab20b2c16513f94ae626890bca56b0cf4106919b0f4e31c42e88c928e77324c2e1873a8bcb38bc29d45cd8b9a1794863516fa77a45ba959c07b00fe1442954d0451b01263614e898d0629020e05c8082a52f411464e465d8cba1964538529188e6025a947c0fd0cb21c9c60650b7815e42da946d2291aa14a2e96b905e9f133e2429d5281a5a245fc16c527d8302234293dc59f181d11561a1863908a942f607c85e7217a18f2934c0c9049942ae50f90ab1cb120662a28818a4b74ae442c46db8db610b41ed891a92c721644b15187a30e467a664d1111991495e62692ed00d914ae0b6852aa487167c2b741178c72045a920c2d3083a018a91fccc1216927ae86689eaa477148499e44cf899e270a6f8c3551be127ae33a89ea822f0d5408b82e2a46b0f9c2768248a45335940f68d7ea35346a48e048e391c604f2903c1df120d30ae0d68c2a801f0e4400786f285370a6c9c34b9b97362e52666c65f221209ba5aec0ed13552d2e3ee914102e6466a521cb4b144618bc5214b4b8c6218cc5ae49ab999a2d2a267c8f5099e26aa870c59f21c13e5e6a783849737162c5cd49158cb6197448a4b139f2e2c4a72bcfcf0ad91c4628d8710967b005c0454b1ba552107a573cb1b167a0f6c5734dfb8c720b748bf8694987737ec72b80028ab7156c61d8541173509d60f5904904e947a632e8659154107660a481d90d25) (q (ReplayFast.packedGroup 6 0x3040628f5504ae09447b38f53010e35246be43419ec63d7c22683410d6a1d2c10e43419ec600041a08f5d073a02546af80c9018e3d5477b82511ea6413c457814d0a423c74746905b035240021a0cf5f089a08743b4921106820dae7aa80c91abd0d067af825504a23d5c7a983411eb21ba46af4341988e13ac2798df51dd5087613b8f5f0166119a000c0011c4e02ee0608d5e80030004041cef7018e357a000c0711ebe3d8c226827701360d0405d80011abe03247aa93531eba020c10c8223043a3c746468f52868309dc7af80b3214909de7af809d07de09dc7b083fd07ee3d6442b8f5a85ef3a341298f5c84ef3d7c04e827705ee3d941ff834085ef09dc1f790d705ee3d9a1a0cc651eb10bde7af844f0166357c06480c11eaa389c930825c84ef3d7c6af8f5b07f23d940648f550182389c7af825d0d6a1d2c22580b308d5097645790511e39094e0a38eeb01b647ea117c54d00c508960a38eea84073bac0facc311d89059e0a68e8c82bf18d49578be30d25053e6098c110ced04ce3a0924a823f18e47fc9272822733ac0ca40578a2e3a0433081131bd220d44af93c30aba015c4b681df0b22047c18f831d265a07d4701411f822637a44af85171d02198441a93c30aba164402b896d03be17c42a286312772053c1ed85810f4a1eac38a86ad143e3db499683211c05044e02b8595023e257c74086610a2e26d43348113265a0c7c77493b88227015c4b6829312be17c42c58dcc80af3a040898de90cc2145c02b89b5276e047a089ce810cc2145c41a805792be015c2c281d1023e18dc32684e10b164f0c6f4405792be04cc996814f0c5e0c7c9dc815f1bd24f0c2ae85f107b6151402b916d0e321c743b687d50afa39642e19267023d015e4af815f1bd217c42a28133265a053c9e1855d07b6044c31781bb03da015c2c0811f0eda1f4472c415f92be04cc996831f277219a42ab414f8a3a2c52089c133265a0c7c9dc811302ce45d40af8745029e0daa0afc15f038e37a40dd8133265a257c3ea8e59023e015e9e1805682cf057c0e38de9037604cc996831f2772044c4af871d0e2a1f5439f8e5917fe047c56090e100af167402b415f82664cb418f93b90226257c740866922da27b438c871d0e2a2b043b287d50e7e18e48038e5906ce37a408f832520de1a5429982030b3a399a099c11312be09f40e0815f1bd215042c5924b0bf61e8438e8133055d057e4af8113038209f49e1855d0b2207ec4af81132786070413e86690e0a1c5411782af02661f5472c92eb023d04ce3a28cc88227380c190831d27720a54996895f13161c6438e87650faa492c72c8de91a4a047a02bd32320ca4d0c86985690c0a0e0c47292e905dd003e03b800e806b319c018c1b920e5006e3059295003624d42b4906107864f04337803100ce204c04d8973049100c63308b3b0062318c8768bbe803719b400d80350aca4ac201ac663003649e40a089d70cde198430582190ada0f0c1de891926ca2ed45db8057022609345d19213006a29e43ce8bc917aa05a409941138cc649e45db805700fa10dc043823500622f1c5e48bbb089202fc129928917aa463c5418bc50db22f3a00dc60b0cde197c33182190036092c2b68245086e313485d803124262ee45e38bb51916057c1928c330bae067435b8cb9175216bc12e805517b5006e3368565088a006c04386fd0cda1594999860b043210f4112834113fe19848278c7b08464d945dc8bbb179244fc8808bb717aa112c0d0845f02262f0417b81672205006e305801b13fe057a00dc6fd0036021c10c82770cc219b42b2843d209e108c112834118f61f0c36a8bba8f87182c4ff46d5a6ca2ee45e08bc9191644fc5db82f70896474a1a0d1b30daa2f5213bc66d0aca10f413b86fd0bb9057e0af8bb084ef198413b9164844b1bf4944401b8cda159433080ad003600ac0c2c4330879006e33685652666182c94a866f26e2089437e87c3030a0e141a0801a830b159437e87c3015a0264055866d2666182c331843d08460e740c28bf913fe4d945dc8bbb17822ec41b291b0830b050437e91970cc6056c305865f030a0d6415889db13ff30b48b349db8282275c89f936517722eec5e78ba92466322c1288c6e8f8705d4018839d0f85006e616801a8f8705dc0ba80310846321480f913f26ca2eec5e791cb179244043e142258aca19b42224159844a05624e9c6611397148441a44918eee1242142c2852399264693c83530902293489e826f03b20b8c0c081a9233631c46c34863a2ae16549ce481d90c6100a406cd131b411c0686b8360896712cc6bd46fb87de48ac1f4802b023a346a353c3ef0d4e48ac1f4802b023a3472353c6a726ae36ea353ced70c963b5232ac01717e510b62168d4289f734ec69e83f71a7d10b669d83f91a790be68e78d6a842b13ac29a42059e763e041118e3680a3014421f4119838e04620f1c4e70ffa138a08cc1c113950246015802d0df5006e00c802b004e00b4331865f0cc22bd400d81e7176e015c0f18031178e484c1ac90cb1ca24bfc989807717760d8c5dc8cfb1bba068488589d10432024413b8a8302262fe45e791052266114c387409184322ee45ea85db040a15943808bc3023202420f1c661003200ac016904f1c66472a00dc01915ea2efc17c858500322bd4331802d03c6) (ReplayFast.packedGroup 6 0x3d4c8968c79061e14c486e4037800201ec541800b18e600da02ac2771d1a03440058f5d07221144020800118e61d4c3ab9211207210a408891e1021e4e7c1588f631dd63d5c03d8a83006f41d42848c79061e1a34666400d82ba00347af80bd00163d7422982771d1a0fbc01b8f5b00aa3d6401d838f08ce357c3b5840d0e9a22947b04055806e3d6c0b3825d1c4d00de1f7800b1eba0e440068f5f017a114c233876b006e446c86c4037801a09dc05d400d80163d7400684491ebd00360068f6302da357c0418f67011e3d5c7b182771d1a00040718055017e00dc6f54055801a3d847b182771d1a015402c8ec51eb60e347ac848b032d02fe7b180831ece11940478f5702c2002c7ae807704ee3a3400086bf0d46059c7138079007e05140458eeb043205f4058826b03ca3d52041c083001a3d8c05f816d82da3d7a05fcd5f017e3d640478f5704c63d8c1c68f5b00b23d7c0058f5d00ee02f47ea874b040502fe0068f6104ee3a342458d5f017e0154762814d1c4e060c0cbc00b1eba0e3c13b8e8d00760ecc3a48747084e13ac0a291ad1dd502fe6af82771d1a02fc1da818387de459a05fc00d1ec2023c7ab80bf01c702f47af40bf80163d7403b816104c60e3c13b8e8d091600ec88e874d0765023e6af81671c4e00347b08f5f017a3d8c13b8e8d02da060c7ad808f1eb202fc46b408f801a3d847af80011ec6059c713807915063d9c0b680bd03063d6c0058f5d0722023c7b2841501c5023e047901281c7059c071408fa236023a0c1c00100f22a0c7b3818300163d74230904b1ea627f47ac839508120f920b6cf6107de0ff41fb8f5914b63d6a006cf63001a05760b38d5f01c7459c713408384ee0ed4746400d801a104c6af40379b0205f401b400d8106003420b8d5e801b3d640058f5d1ebe02f47ad8f6501c63bac0be87510ed61da488d9211001a311c7d184eb1d2d038e13b825281070804041408d9ada14d2041c46107ca09dc6ed84e0801709dc74680831dee0ed404680831dee3d7c0b68f59032e3bac039815d03de038c005807f0002093c05881831eae37ac12a8f55046a2cf410841ef87e2112c02c921c832f1164071cf5f02da3d641f8844b01063bdc05e82771d1a3d8c23381450ed63bac88d81f503dd002e7af816d1eb20fc422580831dee02f413b8e8d008211742178f6308ce05143b38eeb001646b476240bb83ea095a046d3531eb5020e6af825104ee3a34041808d01763b140718f6304ee3a34068816d1eb201047af81971eb61724100c40d1abd065e1f8844b23c212e4366875b15b905b604682771d1a10dc713814d1dee065c6af40bb81c245da046c0bb1c4e357c0b68f63011a3bac7b082771d1a010421b8f5f1eb20ff4245820109b212c476290230779080613b8e8d0efe1b0c6ea81451d8a080477b416d8176389c0b68439011a3bac13b8e8d000231cc63b81451dee05dc81f416d8176389c000808b007e357a046c08d08b23d8a05fc74d011f1dac671408d8176389c7af8f61089a09dc74684371eb200ec24583fd011a119c3b5911b0e9a12bc1d98f5b0716116c09f408d9ebe3d8405d8e270846357c21b8f5907fa09dc746803b224211340978041011e023405e80bf1dee3d5481182350dfa3b147a98f1d09620674295847b02a902ee13b8e8d0176357c117845b1ec209dc7468f5f02963bac8118ec502da4eac7b1416d81721134258816c8817000468c422f845e0fbc7ad82771d1a01047af80b902963bac8118ec501c63d8c225800b21490ef60a28ef682db01c413b8e8d00820004068816d2062093c7be80ba82cf09dc0b343b5829a389a0fac4b903e90e76206806a84bb10242038f6504ba4aaa101c43704050e362048a5a86d71194058434182ee4df217bd35324a509de00087c71abd03ee07e80fb01be1292020c04107ce357a12ec6fd11c9089606c90b28083357c713825d00823a341128ef7029611b477542258002357c1128ec502461f1c746425d80024072112cc31044a095e7758253828a3a32128c3e71c4d08be000806a844b357c000879a843b44246ad40bb829a3bda041c14b1dd500de0a28eea8003357c00082771ebe02cc04c80c1018e389c77b80371eb205340a38e8d1dd6094c0758f5d09d6112495f8c46806f00dc3748f5a806f3d7c0638ef7006e3d840008ce30ed248440608e27018e089477b403780023d7c05980831eb6016422580bb1c4e357c0638ef704a23d641178f57006e105c7b287510ed61da488d9211001a08747d184eb0a7900de7af80c91eaa09dc01b8f671b661da42ef86b304b900de02c8f5f089608bc7ab80370a7908be0638ef701923d5403882771ebe02cc12a81610d3500de01b8f5f071a09dc27582571dd6142c7ae8c470ec21d34657822f0769095e06381471ded09466af80c91eaa02ec7138f5f01063d6c22582770166094478e8469115d09466af84130192000413b8caf1dba018a112d04509d6087604c814d0de60bda041c08306d5080e9a68f5c81070004041827914ea10344704083881629d2000cf6300023d6c05d8e27010601c402c8f5f04ee33741018f5f089a357c0648f5504aa09447ab8f53043a1da435988af1e3a06a47b8830f0449080e7b3836b00e201647af844d04ee02cc12b8db30ece1d743ed816d0405000600083411c4e)))) (q (q (ReplayFast.packedGroup 6 0x17920dbc50b003d06d60fa81af11d206dc0da801f0746080c33085d90d1e1a2418a86730c2d080e0d7842f039506be862852103ea3cc410185210cc219dc1848c6708fe121c7f281f52242121403e80c50186021401781af274e348c33e814519d9080e86281f522424e9c5d941f58a42198418f820303ea439433b89df045e093412280871b021772117c1f50a420c7c3308677106a080c1178239218908be4ef8601063e390c124884d010e2a0c2ee420f85aa001a0fac203063e1484330850b085e083c33b831f0c02277c717919f208e412c04381f4841f080c218842f0a1601fc18f8029002a0a942728e2f208e412c6518087049a148433088352489080e00f85210cc20c7c754850c840310ac75141f5863e09241268445041e45f20f7c1bb235107963ee8fda833f219473c9226833b0c748644197947a1e2a0c1c047253505b60ef800082cf17842768ccf20160e84574411182220f6c4998189155904464a58189157d023e98a90f72291017e02f8d9880d301a40478a6f127202fc7d78ab080d3044407180690b3a2ca2088c08f14de02fc558832916620444071408f811e26740348b2901c6056c0b38325271d059e0348b2901c6056c047899d271e056c1a68b2d16562cc431480bf01c601a4594859d156217145ee8996817f01a4594815b1a4a038a034c16701c602fc59880690b162caa0b3cae10b2e071c02b92c91659056e49c815b1629058633d926882bb159c924824482b72cac50882930c624c3408588c7057d04d62cb910e82630b9431b882481c7038c5978a3d01762844313863f0fa21db45988b2d13f22caa071cb2f01762844313808f133a04d4594861b01c629bc51e93a9242a18fc0dd87cb173a0bf455890410a422c7409885eb192104d659780bb0b29038e05d8a11165e038c0dd93a90b1e2caa071c0bb165e023c4ce92b501a902ee597805703a22cb432c80e314de04d459880bb011e267418f8775041e0d3431c829d1bfa186c65087630a42081c8c3413581c629bc047899d165a2cbc0e880570c422e5c7f087d10f9237f43b68ffb1656171455b934b064a4684047899d111e2c54973862d02720ee457040e381c62ac45968b2f03a2015c0ad8b311fc22b1c2d4813482b7056c0718ab1165e07443b18b2b064a188c8a986ae82b7038c5588b2d0cb22cbc0e880570b8602ec09a8b31165a37f459590e115c20eac58a413586524d2a071cb2f01c629bc450812f0672023c4ce832107be466c49c8187026a0584598413583a2015c5098b9681c72cbc0e8808f133a0bc40878b3101c62e5a087c28906420d0c526913d0c720d4c8cd817713224c0a071c7cb0e2a45d407889388177431c3128b14811f015c0478b290b82070c05d8b2f0b9a165205dc08f01c62ac410c80bb14220cc45378b2b25ee381c51540bb811e2ca405d8ae10b2e070c2e08a1f0e321d948038b2a8177023c59485c102b62cc432b80e31562015c2d18961026a2842047c0e3156202ec6928a11011e2caa05dc15b1662015c597810f03a202ec7f0410f821e2cba0adcb2d02b62cbc51e81c102ba0a549c38dd304f22ca459586230a8a20442da85c324f6176a0aec15b165e28f4596865901c62ac44478a6f063a0cf4595854502ba284422a81618c7226320aecb2f1656188c0e08a1f261a1f3c2f48719162a1db425b858082b72cb40718ab1043218d40e081110b0a1674594910f14220b94373879714dd044605f9182821f28448558b2a81c72cb42df865900ae09f449c87e310a502fe59580bf1652168c64b915c817f43a42d180e3017e2ac2071c939162a18d44b08a1121e64d6c2c5930d268902fe59685bd017e3ba453740bf86c6153431a89390b46186432f888f24d6162c3fa834d161a1a4c07e8191262e32748068410817716fc596408f962a18cc3e7810b1271020e80893611cf2143a034c65700ae15346fe897680cb112c6854055880e430a020c1c111ed00fe5688b8d13864e5454a403b97121efc27b8ea2807346ec6f3400d94aa3e32000cd5f001a102c0008f611ebe00340058f5d04ee3a340208f5900760e3c1fe848b07661d3c39a8039081e3d9451e84da8073002c4304001801a00041ce400d801a3bdc01b81730002063a01bcf5b001a3bdc0008ec5006e12e429c8f62806f357c762800b1eba3d6c02a8e61006e1b1490886f309d600e47b184f31dd6003477b817107de019409e40399eb6002c7ae839108a23b1402a83e3006e1b1490884290a8a1bcc27586cb00d2357c0068ef7000205dc01c8d811ea6023c0d18f57007e3bac09e8e6f002a00ac18e8c1a807f0d8c2e1800d1dee002c7ae82771d1a31d427a86ed029618c415a8e2718be00fc8fb917280733d6c0058f5d07221144762805507c600dc36292110852151437986cb00d239841f78d5f04ee3a34068805900ee000463a8f6720ea171c2bc85a70b8a1e3c78e80390d3a067c04184ef1dd5023e0068ef702ee00040c9408380b2002c7ae807704ee3a34068839100721a740cc800d1dee05dc90886f309d60fbc00080831eae05ac0c9836306660bc49aa932081070c3c97f403780163d747ad8ec500aa39841f7839108a2357c13b8e8d01a201640068ef700ee0104000930902224784087939f02b60ac47b18eeb1eae1e3c78e8039006e10a43b0869f033a) (ReplayFast.packedGroup 6 0xf0c0b342b394c216444f081df2586071c75e81f684ef48f44bc40099d620024724415985de1bd20a9c4dd16d61374129815904ee21540a94277830e436c12b937e82a7196c378906d0e121b94078871102a634a454a812f063e220c51b415989ba094c13b90db10aa2dac56889c30cb603c40ac42778d7a137442a8a8b217e1bc43af8b89171a41b426e8a8b04a60acc2a285c3249e0ad413b84790f2a28da13bc4dd04ee288a15acd2914590ace2a28a5f0b6509de694825284c3027c983885a84bb1fd458692970d25095e1908df708aa18e41a1898d021d094e26e825312ad0956002839284a7094c4a889530ffa1814309853f128618942618a3d0c7a1f247fd87d10eda255487089590b8a30f455b82550f7215f425a89070566299a12ac6790b8a30f455b87b903b64b94192927d05c5094e4a98955147a250c31284c30c7a1f2c3cc91c12252154c2ca87b114be433c93889590b8618e49c08783122d047e230922481f7130c7fa8ec707961584256916301f5039621a834d053a4794072811e84a3174464e85331dc508e617782b8843b0cd43ee8384841f2c943354203a7461efc1ed939083eb2bbc2ed41b99a7606de0918d14836b42f449441b1a63215a20d7c29d230d0666448902e82cb285450f89a0828f29a45888995022315142da40f7803620d2061c6290c5e2d8a025cce51a4e052c679403983d244444f940358c524d1a005cfa31fad00160fa85210cc200140e988350016007c493850d060603da005c5210cc200140fa81d3106a002c634856524161782005c5210cc200140fa81d3106a186c8aa89d100fe10bc6ae83a3006a15842ce800b053a185c31c8caf0a762bc401c400b81aa45a41748b890096077c0054035806a2374674883c8073377c4f94035835223a2002c521000a186c8aa8035007204e406140f78c0e1a540db40c381aa01ec65a859d17120ba402581df23ba0002025c0d5146d00e600280350a42186c8aa80d5124e012c5c482e91e0a07d401c9221100e305c52891dd018615b41e7937719b62ce402f87e11afe4314330842f07464d0430b40c38c364554061855f25e2017a025c5210c36455439580c324cd00e62908927000a186c8aa803505d2012c07b8005194a148430d91550cc200d41748f05007215a42b683cf0b62495c3f085d30d1248848628d7f16720e8c10e40f79a6e349c0a38ce480733c1429093bf0c36455406a8b890cc2184430280c31fde000401c855f0889012e00285210c36455406a804b1711030e3f09198809707d400291211a6e148430d91551e0a29640888d8c806b1484002861b22aa3c140fa803500960f2c06181b724a203be97582ee8187001402583cf0796201c2909221006a0a741588661106a186c8aa8f0503ea10bc00f85c91aba0e8c06181cb260a157c92b861701de0c040d182c905ae377c2ee8001016630740868d8d1a22349c6c8826108960592077cd7f23ce177459990f7171d030e14e834d0c721a4c5598d7e8097001440385212442198441a81f518d215b487c8445085e007c6ae8605161a012c04d92d904221e32025cddf016246648ec89f2806b1484002866103ea444401a804b01861fd40db40c38a42186c64480c301363cc2061c5210cc2001c31c81b6809707d429089f3069a06da01ad1110c36224400f8d5d0746012a002c661035e0014218801f1aba0e8c0da803523ba012e4f98349041d00d60fa93a7006901060e381c1139900d629081af000a10c400f8d5d0746010401a89f3069a330a01ac0c30a4206bc002801f086235740da915503ea00d422280ef0fc235fc02780450096305c42f404b8bae012a077c521018606bc002801f086235740da91550bb2148422285dd189a0b9c6a540c3808206bc002801f086235740fa80ef018603dc2ee80c50d42022a07bc521036a45543f09301063503be00281af003e10c46ae842f03ea00d44f9834d25b2377a061c1f5035e448400280410a42007c2188d5d036a455401a80c3018a414c600902906361614148818d05ce0adc8ac890d1ba62422061c1f5035e44840028521003e10c46ae81b522aa012e1738d7c808314840d78005003e10c46ae81b522aa10bc0fa80ab190643dc8ce400583ea001401ac5211f95003e0e38040800b06bc0fa85210cc23cc404d8239000a477480b81b10eea0d3431c87bb26720c6a002c1f5035e198429084411e62030c0628239238a177421e85e1000a161402583a9224213ac01a813903723224344868f040619cc183839b0c2e00bc29f81990cfa4a348b58059038e154407b80ef001e354c78f41b98a4206e211cc52103ea06da0dcc50d03721b5a101c6770c020c4a0dbc44125b23cc20dac6730c02411a0d7c203063a0c041828673035e06dc00f83a3036a07d435c842f0cc208e41288253166643dc88486c10a75094e330842f07461ae412885dd0d76185c36091e684a314842d180531f92461417782d91a96035408c423984060c740d7801f03ea10bc11c853321ee48e211cc203063a19cc0d781b7003e0e8c0fa8431085e4a8403e86610422005c01491092682040405885210bba437c062844507a6425429d863905d22082101c1af0a4206dc33081f5136a19dc1018b2711060ba49d38c608407198429081af0cee007c2178202845f147485e42038c02)) (q (ReplayFast.packedGroup 6 0xcb40ad40c7a636459c035922b095202640638b931c2512be0788aeb169e1644054909d096a12dc26a83e90caa079c257865501fa2bac2488d6f1dca35147638bec896f164430c8ba71a06191c50e81df19de07a49ae8d4f19cd12d6575931b00d6452c04d81e9093e12be0ef8a1c893f3a4474983fd1d1d0e0698d914b095904960928d7a8367071c0d942058f6e430c20141ffa03a00641e8419d849a010c6b841759a8e07a4924920c815302a432886070ca6406c2d18175182a12a4738838109aa14d41f48d951f62124a0bac6530b4607fc751914b1b2502a6329859d040a168c57d90c3213a406c0ce80a9093e0f7c43d8175031e23cc649449f83a6127c97c89ac893f074c1ed8a39001e3cca102c0a90a820ea40ff86530b0a15420cecc4d26ee0814625819d070d0e0640083808923358c6b5448b87d20fac0168a4e870312a4252912b222d02a6329859d213a28cc0ff86530b0a2dfc0e380a90e321d948e08b8683ff0e040ff87be870319440768490840b31349bb838883ff19440768607145e03e424586510c12406c84e820503be00042b38d4722d2079c92483812006005c1c3832113b245cc4d38e2b03fe2d0a102c0f909161944304909d02da46e42b38d4722d2079c92483812006005c1c3832122e61c9c2e28f8f040a0cb44ba43819a8e49241c0448b81da19443038a2f091512463038a2e89174274236c0f127590f1e1f482a39a36372425c8db684db43bc7b7425d83763c120d9c1c11359037e06f82a324ba2cfc1e384c31d8e059e2cf816681bf06cc2de863b0b2a11b406f8a3d1fc229ac31c848b099e09b47e1834d03ae0972245c47b1c1a3f0a23dc639063e220c1a687750fea05f4954869288db130c31d82a31fe63062151c63b0855037e02b8517098628f423689010c4a132c72f87250782066c06f80ed0c7e486c3e582950e2a056c15781bb088a3b1c6ce89ef05464b52236c4c30c7630647f9805688d745d40ad405b90ea016a234cc9d0162477c349412588ce482409290e288cf48bc678426b84d64d8a22fcc010bc1116622c88f488b718d44c944598312260222ac5d7210a09a40af44538cd61f7c38e85f288a345b40ad444f926a442a224c2930fae32f2214c64d26be194a213c1d10c7d10562a08827038e162c71f440ba6160f2c12a8b9e80c339ac0308056826704cc611440981f2101e0e382af0aa2124438d415182a23cda202c5bd21050f8e190801b20690f26302881e8723456c1c843bd8b3a35ca1dac2b525d50ece2ce90d31ae64d0c1cecc6b10350e4e7578cbc872317045f242b58b420ad2061c62301850e3e2908dc0871b2b8c521438b8c36395a1c1c41512310dd651e8b9a866718ec2d29342864f21e41b3431b8b8a4242006c30506360b9c99181e70002035418a865319ee193c30486050e5641840dd833303e200341938349909a07d611885e083e30d644ee831f0e6e3c8c0fa400d80023e340068a3317162b340f889ce8667101499d431b860a1674174859d23ba000406a8315946e077c5c44307a06a01a2182d3430b3a0c1c51b8b8903be0bac182430f8aca10ec6c3430980ae4ae403443078c760c84175934323ee167c1828161177e20d41838a3315fa254c31384d711810c1e903859f0c76077c50084d71b2613a424f80f119e50c161ef8d4700010c0e144929886030b9499742b5856a20fa08bc3b9022e399a17ec5dd0ec60d5465142fb869a0a7455a8c4f11050b5e0e481ff22da11f438c84f10296321a16ac61b20810ae68da837505f509de49a9292830f29cc8b6415b9522061c13b815b122d061e16a8187152a29dc15c891705fa0ada0c3ca910c46061c16b81bb1e0a0bf60e38a8e85af074431f87cb0e2a0b54941806885ab061c15f8a951c9a0b54547903b14f62a4216ac187057e2a540e88e09152206ec311934e857f18dc6474187830e29842c88a90830f0afc03480f9030e0b5c16a83831a050b5616a8a950b3a061a178cea10c963ad216bc2bf01f90b5615f805700d24c3c41c42bf830e0b5415f81bb23910afe16a8a9514c2166415f8a910c4618f43e587151c9a0aba16ac2b9030d0afe0c382bf05722a5215fca61099629da0c3c187122d0ace0e38e0e830f29845478187152a135c2c982b30fa6294a159c187152a298426b8a8f0b2a164c0e382b312f2043c54b86210ff62a4a159c93d0f9618f43118a90830f0acc54781c7122e061c0788e0e830f2a3c1788a91122e071c84e84c305ca1b3c07882af025a1c640c3876510f6492c4bc42b394c22a3c52981c7122e06240788e0f0d9e04b42668a7683f7071c13e893d03f509de13b80d5152909de54a858f13c209dc481897884ef2a544f081df0c4e163c88a92d11881056e4f081df0c624b0c53b810b057e1c841e4815b122e278454882fd151e0acc53b810b03be162c16a82d704ee485c5a591b91d950b5653b8a9113c229841ed82d48567168c15942fd952227842ce8cb714c24cec53b83db270a32ea178c595152a4b0c17e8a610b2e0bc217ecd3314ee01a402b8cbf122d0bc64f0910f15250b5e65b8a8f13c2323c2d18a910c6a077c2c5832706b23dac6f08ed285ab133408586a71f4248ac86191348573167448b8a77057232dc86082b685732a4453b8a610706292c6d142b780d2015c4fa42b58b3a) (q (ReplayFast.packedGroup 6 0x1d4464808f1c32387c6f991111c2e0784712857b0aea387471185a30b9107860a48311003d023e0a081d311a618dc037807700ea448411681e11e4a444478f808f1aa507860a0912103c108b6469814100de323c83b85a308be064426183011096200a0f0c07100ea10dc2e48b030ffe2bec078822c82af055c46982792725055e469807300e201d411487070e1641b437282af193603b41de806882ab0a4c038807504fa07040f04141828222cc037887100e601dc03888a708f205540c4880e828311c40ab814100e601c40ad831f08fa1c6c3728c9b060d11f623e8cbc88e311c446c815711a618640ad8845063e328424fc8830a021fd20abc15708fb03c44074471919a11f4238925902b511c603b807508e111f618f88d302824e221f0c6371319023e062808e828305044eb43018a3a0c04371906d0ee603e4931430180e601c464d4157998a4962037c3e111a622cc453806f00e601dc03a81570662056c92c847d0e5e07043c4882b09fa0c0446c4157901e22cc28d807300e2055c422448b8bae0e1a238c72d0f021dbc46443e191a611c41f0882a88e302a426181c108e201cc038805700d203e464d92dd0dc511c603980750a3e4b2c23e815a88cf0f5c2e5433b8676353c8e1433f867e228a224c5212081103e1a3828913ed0f4613f8fb112550f1e8f78d3c8777306c89d8316870b45e4126436b84624bfc7cb8216852f0a5c0ea4365a73a39a2181d0db12ad0bd67bd8f8706ca3bf210ed01721fa43e20f2cd55038207920f6c3f701ad051e0a38b888357165449d416f9cda0f0498d415d980a301c33b413582ee0daa08fc1ab0352238c82c40fb881e48aa063cc89160e4a6c25340a98152031c2d19095051a05bc1e884630032407420f40c7a53202a607d83bb026a031c84e8c15023e02a40ae8e8708da1efc9d183db03be3d142458f2082bb07044778e9903da33fc8fa8e9281530eec07d8135182a047c054815c83cb23bc67f40a9a13a02a49248801179a0dcc1bc89b50bae1484842853508e105760548801179a0dfc1bc909d0c9a486430292491b9605746739361271211c20aec92b0b2e1644395895a823f02a484e81d318d619ec08e811f06fe339c495859d0409047e4e881d307d242748b4867b18d604742ce81e481f70eec09a909d0642112408f80fb0606057422783e922d20a2410e81e59aca22246c2820282bb167408f84490cda0f8430c81350152191c6848303077603ec8858b6f03aa012424880c7213a491408e910b16de30541f0815d0a6a0f1a0ced3a319fd05761b0806281f70c8484e83e705ea19ec276819d1f7a168407d864c823f047c1f38d86823f0c8476f84490cda0f841dd8135213a18640ae93610a6a40b4822853903ca0a2406383850966047c8a741e5a47e47fa0aec321015242742338cd90c8e168460a81e502ba11c606380a9213a35ec1bf8dc927162d9c2498ce707b6041437d8db683cb031c054909d03ca49cc7ba935b06e612ca233d09d08ce127c8ab84710b161efa24fc635093d119e054909d0c9a16142519273255e0dcc8dc847108cd128e2c2909d08e2127e24f81c712e2340224fc0c71d123a1c9c584c9017d11c68ab846d221e1c9a224c3e106420eec09a80c7213a186482092a30c0614d400d864d089211c45d38bb5038e455a238c3e707061112224d245023a11241f39203088911265e78bcd09622ea21f6c6190cbe18d455543bb81fa04d62248655026a199c0268ec6826b112432a80c7213a21942918d3307020eec3da849f026a239c9518d3103824dd43d1898e826b11243da8d33018e42744958471038e003c4848321026a0fb224fc0c7015242741bf8d4f207a07ac1f284b288e324ac32a8523070211c42418be11b3a3554248c5c9087d11c6054852307022ed4063909d10ca186460190c317d6079c25944498d7a148c25684a7138a161430692a307960ea484e80a91cf211c466b8d33070211241bd8ce702b62454007916d0e321d9424889510f5e22ac47c4491921222ac47544498a46202c2534135899a254409a895487db40d43068bcd228e452a1e4c05721a201a2196cc9d21090be67a28f4107e23d2a0ffc58b17ad04962c5924681f70c843028d07246a13b403e838513ca31e499540c7818e0cb406380fb0606074a07dc0c701f6168c94c80c903fd03ee84e80a9018e03ec1e482f906fe0fb4699812487db40444328814879346e484a40fb818e427419680fb0ace079c8b481e92492005c04d83ed01150cb62d083c90c9903ee07d86fd05f34a6406340fb87ce031c07d81250336011c76441258152427407e8125120a251c4a2893703be071c07c8e7a824b339c1bf812481f702a41f3909d0c32450c08e9141002a00ac04c80ad011604fc8fc8321043a46ac20d40c7815242745758b4f095e241431881df018e112417c80fb2456430c70840fba13a02a42578905169e18c40ef80c708920be457580fb0922452c24f42f9864a24149ad8567212e2534801832c81f712bc84e8905018e32f438c876d0eca2d3c0ef8aeb0b220ea42ac894501f64d6c4a689f9129103ee98d82f919de03f425180fa85f33a4c1e580fc818f2d3c84e84af120a077c57580ed01f224dc06382f907d2430c8c942f9a13a02a44828aeb05f24d6c2b390971a8e2534801880d065b) (ReplayFast.packedGroup 6 0x41e0378106896701bc8f8418b80de062a257c06f0d3911a6037870e88bf45644ab40a7814e405a22dc27f12ae074406f8faa88874c7443e436b813a327c770432d863e478c24f847a83c307845c442ad8c3622ea13ec257258d06165b182ad168905962e08910819b153406681d3038e09f433c8165019a4c7487b9315056e165c31a832d030a11a40648d4a830b18d40c2864b08d203246aa418587de0612196c679056e0fbc7ba427d819a19e40e3832d056e110c2a681d302ca0fbc7ba836b0b1209f426681fb157509f648f894104fa0f6c795436b8cf20adc1f780cd06d6071c19684431eea15340e981651e5a117c22d8f4488bf03342a6867906d6074c0e38f2d056e0fbc19684431eea05943258f3308b70f6c13e8aba888703344db416fa29605ba1b5c679056e0cb42c48165019a071c22d87a10e3a0dac15780f1123d0dae06681c70cf20adc19685890a9a074c79783ef1eea3d241ed827d13510cb61968165019a2b140fd89b8865b19e42cb82b6833717040e48e3f250d05960668679056e15340e981c70b2e05946758347210a0e141f785d7030b20046ac41658cf20adc2cb80cd038e197c30c930726b60614196906f08be066c1b5836f26ce145c22d879f0f421ddc38e929f206a05940b68a0e86d703349838185065a41bc22f836b08860e220c2c18506d6027404a84432299116e8e08b77249626ea221c0cd038e15340e980a913d6352a1c2c0a924520e1a196c82d279e0cb21b5c635019a15340e980a9260e4d6c0c28cf713e248dc42d91891af9061622f918a819b18d42a6818501520a241908df70bba17442e98443019a17844fb8c710c960a1c6c3838513e20daa221cceb068e466a0c2c4430cf222d422d8ceb01320adc1f7865f0c32061486191ab0bc201b42518d370c9613ea251c94f03122b0a0c2c8b50946148c22d80ad26160612251c67900ae0adc25183af0b2e1022251c0570cf212d415b44438cf222d422d84af19d602b415b84a30886015c2598c3b075e12d65918b210b124b32259c4430b721d62221c44309634c2c21944a38cf222d422d84af19d6026415b83ef0cbe153425190351b864b6c0368814895f05ec0be9272894722d422d80ad0a59116e33c854d056e0fbc22d85d10bb202744fb918d1fda11845bc865f094610fc62588730cf20adc1f7865f0a9a40d46e192db027a2052251c3ef0c32459c8d5836108fb192c760445b88fa033431a925f06a6116a066cca3016203342ee80870a5e14b4021917a88fb328c32f901918e214b481a824d22162dbc3ac42179c16330410b445f8152192c91143bd8152418a19cc2af0cd2117c38c42b796da0ce41de8063056e16142d18b7b16e6215496642b796da0ce41de8063056e2dec5b985bd08fa054c682448d8f4e471223ecb8916f616f459b80570df2117e3b280908607071c75b42b78c6a323c02b8b65168e01a44a782b721a20c0c0e48a2702b611ec4db43bd95e60ad45b543bb8ba60a0c2ed433995e60ce48708a3d16ca165431c834306a60eec1908289021e47b40d743bba24e487c96689ba86cb043c0e9433987760d94031833916ca16541a9865f206a494c64c8a3d02b6348447680df086620dc0768dda867328f41de8a85150e188c0e38338877b0a5451e845f077a071c2c38b2088e30ef44cd445f963e0ef607c8e40877718ec11c80d486cb4384579433b96ba0aba19cc63f0f961c548b6821f14d90c9e1a182e505090c0e7f88b46850b18d434a932725fa4a0210fc0f9055e166c89740819c56020410f8f288403138c100422da50e1c6438e87650cd6401c32c8b94845314c4299906a83c305b4511419b969205b450d41678c6e0d343fa8b0d2315050686e813d002a0eea048c58b16b5023e6168c0e80ef0bbc03ac0fd03220c0c1b240739e0a0f0c0b3407184a6066a037c8cd00de28f403887b30f9a023a038c071119201dc03a876f11b101c6037807106c603540a087cb0faa2e743d8874511920244192834d03c20c9c0394091919205043e587b100de01c41b180d50ec6170c466807380ee01d41164071828221c43e5809104522e74039872906761ec4382807100ea335414240738f622e74370833919aa01cc0388c9b11390ce6002833886771af419c42298f961ec43918b9d04520ce466a81e08673496442e4285990e20c2114c07300ee198c18e822919aa22fc63e9035113908a618e866300e601dc45b8c7d206a224a048c22901220c7433190350f960a1438a86e106763954037861b22aa1f443b68a3d1b0e232421d8c930ada170c29f90a8850b186c8aa830706721ae418e86630dc201dc0389035050a38a446481df067701cc0388c9b10750a1621d828509190ce603b807100ea38b48908d78860f224412a409186722284804829d063a198c30d806f0c7601dc038915506021ae418380051e0a40d48d6809105c609543028c1509d215b421d8e3a860f4024640833b19190c0619c829d063a0a248cd903d0bba095c39b42298452056a116c5450b7508a63e58b9d24b1078692c886682ab03f430e936c828301bc51e808f81be190a037c08f00de21c2047c08f028220aa047c1c104fa023c0388075045207840c481550fed078627887431811023e0e0808e82af42645ff408f82ae05040e988d30c6e1864039807700e2))))) (q (q (q (ReplayFast.packedGroup 6 0x3c8c3028611001a4c8c0ce93790a2a04e461883b925d605620e5c08f001a072a047c31f001a090c16786130c0a3c8c64b808f0d2a0d44733408f863e023a167c00d20c2067419680d5048615a41678c9706a20ea40dd83bb264607ac18f86630bc20a2c651834f052240d40f286aa859f00342b4819d059e136434a42cf863e2d7c00681b10ad24114140844f16e10a060be90288487186c89141858486111201dc639088500360c2803b0376003421387cb0e2a0a0422842ad99a20b3a140c00d030a006c01d859f0b3a067418f832d0502037c3c79043055a137a0c2c00d003600ec2cf859d030a0c7c002832d055a303c26f82810a6a1b1c3c78dc8830b056c2ce819d15a2167401d81bb22da1c4c14a8b89001a15942b081cd039e167c30d8b8d0a8a0bb45a982a30c5e061404b847916d50bb6314831a830b14846f193bb26663ff40c2863920f90a8e2618667181d0a0614592ec84171e3c0c9845e811f38bc29b403b833a00ec047856d0a8e09542ce859f0d3210fc8b382ef09d2303c6c9408f80760c7c1c183cb0abe16740ce859f05de023c2748d9281ef0a2c9d0403b8b3e0a042ce80f70546303c2738301041606742eb85490052417c17786ef040200ec7d68726841709341238675041617748ea8440850303dc1408b7d263d0a062ce80f70546167c60784e7033a157c14085b120850a8e2cf859d239103de2cf859d01ee15b430885fd05460b3e2739336854703dc2cf830122ce1674151852109be0d842498c0f0a6a3722151c2ed0b3e459c00d859d059e139c60782a2859f186c5ef42a395b635ea07bc59f060a459c03c8301003616740ce8a410abe0f2c21d843701ee09042ee84e72186303c3758f8920f60a8c6c9861b059e347c1c542a3981e0d141518aea81ef10ec07b43058b3a0c040ce80d513f60d642cf916705d23622180c3010b3a0c14763819d01aa01da182c59f09ad0c062cf859d09ce167c18086751bde0c0433a830f06090d161778fb0861f16742cf8ec7181e0c3a19fc5330f750c3e31c8d1724420bf42eb8d7b1b26444416282470f76021c29989f6860b19d42ce859f1d8e303c1a986390036186c9268d7b0bae09041cb8690860316742cf8ec7181e0674821838322ce4c7a140c5d7185d067614485dd060a4d0c1808345033a0a1c0438a791d7e361a0cec61b0642006c33b83051bee4d0c2cf830105020f8c22482890bba349419f8067061e0f7c8158c0f0e020672224c2890bba0c149a1859f06023494190861b013a118c00d83e3050219dc033830f09ce303c1b0819c868b0c844e9419d81fa067213ec61b08920f8c30d83450cbe0a246fb93430bba16742e8827d229e0cf43458217050d131e02b8164872703e41c941f78b9e07da12bc257009905960e48164876b16740d342698b3a33dc0d3939705cd09868b082e8843b0a4c52241e185d207820f2c4c324320ba426741a7860e069c02d9182834f016c183821d034e013499d8aeb181e137c6db81e505d63eaa0f2d113147a2e244ca8a090aee15c42b981c103c90876026830707de460c60784df05d63eac51e85911711082664b80b1193a176c134869283cb18bc14992870e321c4c3b6871f0b05069e0f290610c0a069a0f2c5e100b6204a0d3c65f0c3615bc830861126e5013602683070769051e02b806902b603d4104404d89ca0c1c32f86390c36069c0a3804d0ac2185c4e88c6b09120d4c87e84c709de13c2026c353060e016c60781a704c2132c02681470c724d6432f861b09b613d489e8343260e03f410e855f0c2e17b427f82dd23c60dec67381e51255087610e8d7a89eb01341a9830700b6303c0d38261099618e40a384ef09b6197c30d84f5249a35ea27ac65f0c3613c6191908a89b706d404e83530c72197c30d85d720d645443488537100e43143ac83a32231132e0128023223e405c263931d1af5098602d908904c2016c8b3804d036a027473f804d036a0274130805b22ce15b44e8875884c3016c98d41a780b618e432f861b0c2a184c0d3937300da15b404a8a40834f016c31c8147034e159430d8615099601244e8804d060e303c277865f06a6001c13081b5013a1d620d3c30700b6303c27786150c26197c30d863906a6001c0d3826180f601fc88f8c671af6098498e41b586a602c44fb8a4d262901360a3858509de18e402d9359060e303c1a980570cbe186c04f809906aa1d8c3dd853302ee060492682e323ca184c03684f10aca01341b084db19ce06d2278c613034f29042b6406d8f1e01b42b641478c72069c2c6814708870d545f887ba828f016c2218c9706a6051c6b385e0828f016c27785d90b860c1c607881d028e28f46e54443834e004c0118095223e019c221856889df18e40eb87f5069a2c343b18c9d000a41120d3c1a720c91396183805b09bd110e30984c70885136e2e18361028d06de1e38411085a0fe40db8cf8860f066432f83cb206a2e7c183832289b318d431c82e922d2133e18a800083330f2c0cc8e7121c2133c26bc59d09cd133e30d819919a611fc810856f0c0a013602684ca833306642e890eb0d3106662ee865f03321a5c1b79034833306645cf44cb8cbe225a1a2c0ab015e0d142e98822899319ec98d856c896f109c3e581d10dfe3f8432d8b6c884f4cf421344b58c364a2a037c06f18a5) (ReplayFast.packedGroup 6 0x841448c93256a466c24685d1204a17dc922884280e30ccc0388595256e018c2ca917123e626f45188f270c7901c6969863b00e20064031930b0d522c5a038c06325a6293431d83e500e24c6c273864080e3018c9698a4d07ca18ec27387b680a7197c8b78432804318ec01080710a6601f44208229012a1a2464e85e10b4a147c23f861d0cbe014c6bb88de812b01c403e88410452177203ec05700e214cc29880050042148451e80df00fa038404a924f016716548b880d319290256074867300e2148401080050a6214cc0708fcb0452378c1b18689193a068c0a480b3151a28f406f807d0c76197c07e84e3012a4c5c74a8e4b1d323aac75a84bb1d66096c0b5844b08d2086c05a40e980e2148401080050a6214cc0708a3d01be01f431d923b01fa138c04a8c0a81c30c847218603014a32742e9828721e203da052c0a50d25035e8b692c513c50296886914e80e30014038852120824acc2ff85f9071e143c34a914f24ea0a1a038c521014a01c42e186970d224434303838f10590296002913d0b2a00844968a3d11a2143c06f80a501a728f44b4925b1f5101c689e80050b2a008409780df22e2148451e863d0f962e740698969275208bc732829304ca3ea4076807115f6035c2df822105fe2a6206bc9c9135a0eac4e340d3947a037c8b8863d0f961ec45ce892d014a14345188b81151e108c14d90b90b65029623f80571129020e117806880fb196432e87270149008603e863b09c601f404181bb0c3618ec2909041085628f49478095004102d651e8020812b28f402b88ef14421c9a041c07d00ae186c31d8a3d0a42410421580fd012a0f0c27480831d761efc39388ef0c4616fc6554083812a0f3c32f861b2116148482080830c0e013405a917306e21a5428390c4816b01f4290865f0c36422c31d842b01fa455404a83c309d2020c3038615090e02d406b834706da04ec1008f01028a3bba05ac37906de37ec34a82bd0451020e04a855f00fa18ec1e184e9079e03f4290842b0cbe186c845838f10ae02d431c808301a60de41be901504fe08041018f9c81a718ec30d807d0cbe422c290842b012a0f0c274855f016a034c31c83cf22aa03f482080d706f645cc6a782131c4223bc10040d78c7643ea069c38f0a424104345910d105902d603e863b012a0f0c274861b0cbe422c07e842b0c2e02d41b8905718ce10dc06b40b580fa18ec04a83c309d2148499883cf0c3645546f18ffd01064104240838f10ae10ac32f908b0d2a14cc4628c67086e0bac05a837d202a0f4205ac0fd070e38841a088ef19e5025630d852100fa18ec215856d0c2218142a4838f09c6025434a80b504ae4d8205ac0b504ae439a05ac56d0c0a152407e863b265209d4465846d04010256820865f06860db49b39049105a35f4060844480fb147c16a819880370ad403e83b3003501f600d807b89c202a200dd39300364c541da93048037006c03d800d0c0a0ad4974407b856a00340ce842920421382019c62f2521006e006801b0bde0f2c2b785230309009e04f800d264606740098023004e02540518739014e04fc43a806701a602d4050807f00f2008c009807d00f622a415192db0065034e0068881080602d645484de80673dcc7ee8e3d1ef23bc47f58f1b1fc63aec05a803304b206840b480d3057503760ce82e901aa003499181e7099d027e04f80e90c3647ac29a409f813e003406e8f030a6d0376074861b2475027e006805d2646419407491e301ba067404f80ad0a6600ec95280d501de045c0708563087d0386006932320ca197c0ce861b20c222f426c861719a243840704117801a08fc2f040efa64615bc21d931081d3003407485690c0a19d430888b9192e1784145824101de14cc29640ef992e4e3410440e9801a3b6a070c26901d1037600686130ad23b6c0708195001a18242ec81a32646184c1dd901700ba12040d88569033a186c09c9235022e03747fe9281077e03ba06ec61301aa0b9c153826912ae03740f18446822f003499183bb202e325c0ce811722c20ee473380d505d203740bb845e832b00340708c970c36027c91d85368273184c304860f1a1d038629a860f1395017602e808f000a14d206dc23106bd017602e800d0ad2036c22780e081d30ba426f8c0f111a2e22070c31f001a06c42b481f51835036e0ce80db001a01740d88569011e27748fe844f01c249b42ef40e1813e2ce40f840db8272003402e9061011e198c0ce861b053a065406d83bf07320e6c21a82d10592137c26481ae81b70d2c14e884f001a06c42b4831f0cc6067430d937103960c6407480e101b610d47bf81e1041628f406f81e31f55078614588f306b609220e5c00d03ea15a20d7c19108b5065614e800d00ba0d242b44139985a01760068613027221340fa8f050c2604e4426820d0a8e1814308808f0cc600340ce861b000e065402e938f24d506560ce80d5000a06ba02ec19d063e3c8c0069323032a2e241f4831f00ba419c17186c705d207849568b00832b005413b4139803e023c0ce81cb13ba04e404e861b194202bc30286130c220c7c331800d2646001c0ca82ef02b230d48d68015208e40740fa88e4832b1814006864d056a4bac24e856f039e027480e8605001a1934056819d032a151c9758849093a0b4c249892b1552350209cc31f0c26)) (q (ReplayFast.packedGroup 6 0x43fc7c240bf81aa0084021830711e64432021c0210c760372010c5950042010c5184021812200842ca939b017d05e60698060819700f48aa40218b2a4adc0658efb0b2a05ec03092b7004205e43e4877b12a22e146e88b4c81974814065417b8b2a008495b81790f961c540bd9175240a00144f1417b88fe147c0769131094d05e66568a3e817f28c485680be82d720f40bd850e82833b0404840fb82ca15040a040e1875e0242066c03d194101864a780e1094603345b6806102f205ac00d80f110d22d940ad829d038e0abc38d87150dca1cfc1b48c09064a26dc8cf80fb025e233a066c061003603320bcc061003605e4066c0cd16c905e651380e109462db40b5871727161ea20b5c0e1158501860708ac301c22dac06a8c7f16d228f4213806116da441c0ad816b00ae01a41848405043e024412e8b6482d72da4205814316c9018601380e101aa109c3e487cb16d2166c5b280ef0b7a065c2a1806102b5042e183830121a501861d4806081f700f48eb40e1821603845b5842700422db407d89b70b5a2d943e5871503a2045c04892f706121af40ad40fb81f603845b5819d16ca00845b6938b01e23b4207dc10b01c22dac0108b6d03a24af43f740e181f602a4070810a81f7042c4b082e51cba006c193894f0a6a0244078816b12e2071c07d914b0f6a352a0b5cea52296365207dccf301f6480c773416983922592085c10b16d605a42ca8b6482d305a40858b6a82d3067451e8a2705264ea436481c108e1042e05484c3168e289c4a780f11a52042c38d86d10255045e2cf8f05078624d4210920e81df18ec11c80430197165451840438562035201ec0ef0c3619cc01e804303a631540d49234807b00f406586190c3a4e7201ec61d01fa00f43398169049a032c30d8619022d05a61f380ee82bb03e4034414f87fa0242077c6190c3a10ac2718bca81971874041403d807a19c4910403d8bf2180401e80cb02d20dfc1bb80ef05b60b7413386dd0235032e0658b09031900f60a781790c3a03f42fc86010c3205740b582ef06e60b8c6188185007a2ebc0a28baa807b19c401e41858c3218745d280c9234e10ac60541798c3a03f430c815d02d60b2c0bc8957273a2fd45d28bef0192469c0938c0a82f305740ed858504f2109c3e886f703f105ae3388bbd007b03241f3803d0889057630c82eb01dd053e0ae816b029e057430c82ef05d60dcc0e884270fa21bdc0c2811b002a41545e8414f8c3a057430c86710ce62c240b4816b05d60dcc0e8842718b61f4437b80fd029e06140bc81451885061630c82eb04f217e430082e303b607e20b5cca903a203ba0b4c0ad015617e4300837f06ee0b3416e80ee82bb186430d861d13be074c08c80fd273a2fea077c6710c3619cc30c861d01fa03ba08bc11917f503be431815c81232bf404880ef00362bec2c580ef00362bec9668afe812319a4077811700362bec0b48091038e1e8438e8913055d05a6077801b15f60a540a8c6690122071c76c4117822e145c07786191942001444c414182a2259a08bc0ef00362bec92587a10e3a070c97b82af122603bc00d8afb24961e8438687450a2e03bc96588c30a36001455340ef81de2bec08b80570282052645493af055905060778afb022e015c5808141084e1f2c38a8149131d05060778afb022e2c0451e8a010c4e18fc3e587151012015a08bcb01022e03bc8898141084e1f2c37f8aff0b7e263a0a4c1c1067505065808afb147a2804313863f0f961c5450f8963250e32f48de8988822f03bc57d800d022e04e62738ff4822f020c58040ef9602444c2ca84270f9a44948c086f081d32a042e18b2515c9038609884e080c7020c5c680e100c602a42618727064e28d402b88590e361ddc24780e908e62522074c3c916a103860318083168224fc58c83270792285a031c06901c2018c2a6837481c3018c2c2921903222b3c39380fd17ee130c0e387bd0a9e3162031c083171a1c9c2a6805701c2018c1d7840681c3168c56780fd032239da013c0e10c760134006809f004e325c3dd83551ccd00ce019863901c3008406a40df8a8215145ca403381c200cc31a8b890c7228640ef861f01ba2d044d281a70a8a287c2c2859f0e322b9c485403381c218d45c480df0c72187c07480dd034e16142cf803303be03bc53f89b3038207da077c29323d211cc077897d1542206450f40ef88e6077c077899513aa0f6c2a287c10f4a1602077c293269100ce51189e9148e03742a2896f00661c4c97b40e98c7218d451b863501be00141c98b6a81c318d40708b8281bf037c31a8c0f01c22e0c2cf8639270a069c0ce81e481c301a431a8b5308e6153431a8639146e2e2402b87af038e162c332822c816711f416940819c56020470d8e30804300840ce80b2810728f406f808281af331c2918cdf079608da069c65b240102d6268822e816728f406f8021060e020a04ac69508ca1a4a038c595147a45c492e863d0f961c548464021804201c4213810f00fb1f2c38a807c80e328f4010859522e2025457693a700e102562ca863b0356218c31e87cb0e2a4b0203ed3a708a101c651e80df0c7a1f2c38a80d6804301f419e831d00422c9c0388141027a00a4670821080e3008403e80df164e28f418e867900e20fbc15b865b0cbe05f489e90350b2a27bc059407d867a) (q (ReplayFast.packedGroup 6 0x287c20a87190e2600843b6871f034e421c2c283251c8a42a209ad10f22da045a08fc58b059901de07882ce80bb00cc34a4051a57601da017c31f00ba390c00292452216047c12a802f0112014203bc07700930124144819d0e05012602480d48187162c4884049833a008419082890bc217742c285c300920a1c0f780f680930a242ee8049015a23b423280c3000a4cd2061c049015a0a242ee8135064a17440ce80210bc2161439d85c300220b343f880c3056a1a1c11b4135831e466a024c2890bba00446fb8ab92336012413891e7026a00cc7714049833a0c8414485dd1bee2ae41ef919b1bae0924024910b18360bac0c783650dd507be0fe81ee804300845c14237804208da06fc02101bd0b4e010831480ef008403b42d18042117a03ac02100e90b3e010895682a700840a9403f804200fa166c0211711046601081188593008458942bd80422a5215dc0210a090ade010855a856b008436342b380423bd2156c02120b90a8e010939c8543008454e429b8042221a149c02110a909ce010885084d3008446a4267804222c2132c02110ed098e0108a7e84bb00845a9420180422b420fcc021138507460108986839f008441941cd80422b7a0acc021154905260108b62827300845c84117804227a2085c02110d5037601089b281af162404840d580422e3205ac639069a1eec586829d0cbe0c7c8cf808f019a322424f81f50279020e08580dd013e00340e681cf089e26ac31c87bb1ffa41340ac407d8042013477a402788fe0182010c08303a2009c03e819d0042109c3e58715010601f44d580d701da4992010c0210105014e0088148804f009c03e81f9040218ec029800d027208040ad807d01aa109c3e58715147a45b40dd8f0506120242029c0d5084e045c0488053016a1f2c38a933f00d102d651e80b512ea16fc538405381aa109c3e58715135603b415781bb00a5080603e80270402017406a84270f961dc408b80050122018426880f9097d080603e840b00d107e601380d5084e1f2c0fc84b70dfe001455141f980fa035421387cb0e2a015c4d5840b01da11aa09cc01102710086008802083a301f4008847f22624cda0a1c5270365009e013807d80fa020c31d8b81169a0044048814316fd06fe6f8833f0161050e2d28cb1075502ee669806080fb01f40a1863b00fa0bbc05d8523261637bc1f4809109ce3ec203ec0bb00fa153419940bb8022165421387cb056618ec05d41438b2a18ec0a180bb81f202ea0a1c0fd0c760bbc100407da24e050c03e8595084e1f2c38a81c722da383c4bd86bd153505e630681f881df143403040d391a2018203ec54d01a6165403e842681a71534077800502f207440308595084e1f2c06980110aaa02442ca84270cd216f412e88fd037e23c212ec4270f9603c415941bf8f921dec7fd87cb0e4625fc29381bf04c642ba0bcc0050b2a109c3e585c102f107462ca84270f960744002893d00c2165421387cb0ee24a7447784bf1da2269a0dfc479097a428c23381be84b702448c7864084b3095c939914306aa1fd4193864b07de18d49ac801b245230a44009241075212840db815b12a216ac4a9425787de192c8b0863526b2192c00d865f0bc20de44008047093a4902129d06f0ba24202126c01b16fd090e262809084831fcc849423f867a001435e8033012a24c211cc0f9153d055e0ab8f98846f06745cc85bd0cb2015c81b81c7174247dc8e041ed9bfe07b4417423185f208c479f83f31e8508c61fb83fd1e7908be00d81d2845b34ac2798da8834b069467c422986c2106c0484221895e1d4a10fc017002a00640bd82a7091200da0b3c00502cd086e0e4839080a718ec8e4403d807a014a10bc03d2475084e01e8216841b00f417d420b807a2aaa101c03d1b4907e601e92f483eb00f415041f1807a4c5a003c03d000d079601e924c83c700f466641e1807a30aa0efc03d1f9d072e01e8e14838700f455741b1807a1f9a0d7c03d26d506b601e92de835700f418841a1807a360a0cfc03d1fdd066601e8ac8832f00f496b4195807a2faa0c1c03d216905ae01e8c2481b300f44f34073807a3082038c03d0735016e01e81ac808f00f433b4037807a185a008cd3300e6004403880110782067c17b82eb23ba0c5401b4011807a0f04291804726663264985819907ce23fc17b841d0b0a094c26e84c3011210f4006805b1f8200441db81d501da060c06c819505de2efc5578d8b0c72065c217800525e605ac0559324832f068429a8d950d8e25c46f688ac832b00f43948c9322aa29e46eb405b808e32641f383c10a4623fc12984dd011210f4014865520f2334c3068a630caa00a498583e705de06448ac92a70235011e02d83c1248606546698c990cc2060c02390d525e5011e01e80470c72237a0cad30b1932494c219809d21fe00f42918c9924a64c2c219809d015a01e40da83c1032a066469981ab0956181c3068197035e17749b391b705b906be1778272835706ac92985d711da12c20d5c1ab07ce32620d5c3c1083a413c929405b80b6074a0d4c03d238d068642a93b713dd066630a8ffd008e489a0b5c47f214205ac468905b0275065e12a9252832b1ccc08d8483095506160e3899e82f7005c00c854a817f44d404840438a420182010c021012228f418440218042010c05f85231356) (ReplayFast.packedGroup 6 0xfc009803b12c21934261807900d22e0403f80f51c8e056a03fc15b11ee4e54491407980f2056c5c38519138101e60e3815b00d20a5409a847511e900ee009803f00ae0074030865b009600f4166802100fa04640614013803a01e4025803d0c72325c01f801d06a6197c109801305e613b4296824a8027012c01e828b0c72325c009801d007e0d4c32f81e5194600ec14f82910c9a1384087811300fe012c11e81d5221643d4574407f91b62b3c497830322d5004e01f82e1002500fe01f804b007a18e464b810f0162007403c82bf01224d64400842d159e24bc8b585911c1a056a03cc061059a008406a82930b1601c62de865b12ed00fe01f8021003a035408c82932592017608f8020807f0074025803d0c722584326864f057e43dc98a80910a6e096200ec04b007a0d4c31c865f1a2e007423f88410046026401f85e104da359c835828b018a0e94003819b05de193415f81f101224d6492084a1036e003c48785970b22256a01fc841007a006c026827d0105008e31c8d1706a606fa009c01300460404050888b1a0500c6050810b01aa3834010401d809600f431c85e100ba013403c8d17006214cc1a98d670bb202542618209018a007492083a900ae056c9d38069028e49fc47a895505ae254200ec8bd003900c6025803d0c72017489e87bb007e0b14160807f07da00c201fc64f007d00c62f0804b007a0d4c31c8d1700f21eec1aa8d6700ba013492081d3064a07642ec865f03360b040388085006221fc097815b274e1eb2042c095078a138203fc04b007a44f401f405d8bc2012c01e805d00f301e403f90c480bb0a2c31c8d171be20cfc651404b8096033402d85d90bc217446518351010a147c299805c810b012c02d85d90ba21784651847b06a20a2c2e1808f063e4d0c04280330346067417382910502193c18b80d503fa037a042ce4f009702140198635060e0acc025811102a6139a088c08500663fdc34485d881cf0814048404b8096176404ac5d10329012e04a80850c6a00cc183804b214e17642f085d11ace039c18e90f681cf021434585c301ce00cc18386350566008406a860915a60c4c01681fd110a1ecc3c881110752046415b41118832096a073c085006618243038fe701ce39c425486751f8a17640168a2481631ce41364085a4be325c2f08111263a43dc6b38095016218540428111034e09840cd41118bc20cf45938a0d051a4f2414040b18cbe082c92f80b111d240cc2f0828f019245440d3865f248201c412a854b006e21cc08841a3833a38bc64e419d8d221a541a88c9c8163009492f809503d2069c0588a0d183e1a541a885e11ace0b9c0cdc1d311c902c66748693016200b400b831303562dc2058c5e124be00b412a8675063a454422040958c720d343fa8763161a083433a85e10336075c1a98639069a02543fa8b0d0162031401682550881066e31c834d06a60a7480b88e905c630c44f94195883e207404841118cbe011c08890470a0602920afc0d501bf018432d82cd0042037c1c682bb24de2212088c351015637940be925481cf181c2528032814b04f435880e70149022e08c92c880b7023c18f8e428097028416680d50042073c1398545033500f604581110c6a00f4025865f0036016c10f936f0b4602447ba8067033a197c0af408b822218d4045864e81b3024400d864b234e06b4760405b807a012c088863500b62d5c67591950ea9016e088804b007a4dbc31a808b0c9e406c8d381110c6a193c0ca935b2036012c00d865f1afa074c02d8499092a3f4406c882080b7442c92281e100b60a9a0cac03d08aa0442045c2e7007b044431a80a90116323c048803d04ae193a01ec1110c6a022c647909b10b6012c32f819503460d1c835803d03960dc42f741cb8152192c00d8d0d222e10f40d6c1d317ce480c8ac800f1a95068e054864b0c6a42145ab848a832b02a43258635191e3dd4048801b0cbe027483791a7081e3b040e9849d17ce352c00781a122b1057e0d683d28117044404585a300f5022e08880a90c6a193c0258253007a057c42d8fd10cbe17849a1826d051a065427081a30876022c00c8ae8834703f440a418f83a64e9c676415f87ce433421f40a5a0d200da042c65f030609d2025c52103c6063c08886351a2e006c91080a50bba174c9ad81d302be094404c804b18e202141c280310346072c287404b814a177408886350a4248840af825101321784054864b0456378c00d844517b207bc0e5850f0d1e0e148d2804a83df11fc270415f83c60c8c10b40a58a42488408886351a2e09ac0f785d7014a057a0f7c1110a4218d432f81ef0c9d08ae29081110cbe4a6487481ef832a0b9a0f1c11103de0444290865f254618d40c78d17003648840f185d3046e08ac0588755010e110422282470746491402d917c8457148432f92a314ba08aa11bc521244218d468b8ca30bae2974974423380b60a5a115c2e709c2406a0f7c5a3268645820f1c11119261774141815e833b02cc1b0418f822218d40f1847f03b209bc00b84850036148410b823304764a641e98444826b07248b687190e261e0489b8295057104468ee81110092045e17482d30001044616680d50a8a044400883070bc6008408c82b31c7e04d2088c03303f20b342a281c10b7e063c08b811110f208aa0c7c2cd0c62)))) (q (q (ReplayFast.packedGroup 6 0x146009805101c602c409c832902b5038e02482008163004c028804b027209743c2815a8097004c09c800d00964aec01380050a46008432b80e30019012e009813902b6012402583290401012e00982ad000a008465380b1025e20a4398804b0cd5038e8a281f881bb13e40ab85250a4e04bc069405d8026017400680110cae0b2202ec05d01d2003400880050042059407180dc81d3014400680110222044c08b8049001a0044166807701d22af208bc013001a004416441138026003400882c90226003400880490652038c55e4113801a0044028811184c6038e03b82cc81630034069852500961a12024c04901620e7407140b18162003470491c881c700340588cdf001a02c407185650b3e139c73640e3816235cc00640b9804e02e2058c04903a604640718019016216942f186a91ab1038e02481d30232004c05880d5059a16942f183e91e920b242e28d591ea223cc03540b18022003204fc0ab213d003607e82a300ae0034271842b181a038c3c3825c801b0034010804b8b7a0352006c0690026044408980d50b7e07e412e809f001a09a409c820102b609dc19487850472010c02580b0822703542df804903f1044606a85bf00a207e2087c1ad18622082085c0a90c960f9c8d2914b00d648b435480990712005419b88208207312469e808f1a7504066cb80951b2103de6c580971b1903be71a8eed02963a82075cdbf09e63712072c0f50435037e6e78dad1a5d036669e8d3b012a350a068c0950371030e76681231dfd03065e28095179102e601f80ee816b009c01f84a681670a6c09c40b1825e0182052c3ef07b902461eb809081470f64048409787e2024204ac3f90121023e1fb809081170fec04840898b220242043c597012102161ff809081070fd4048408189a6024203fc3f3012101f6200809080f31334048407787b6024203ac4eb135d0186287806080e31444030406d8a260182032c51500c1018e09b806080b710c4030404d8a620182025c48700c100fe28f8060807b1984030403b802e43d2018c3f1006100ce060836a806302e4032402f9f9237e2002c0310526015c06a847f199603b40178669000a0af408182cd08462a248674031852600140108057057a004404885971c1a0352017c0130271008e7968f331cfa3b0c7798f3908ae034425c84b2802700bc01e8005004600c401f8acd137e008c017803100660c9401d801b007e012c009858503f5012e51d89c7043a2b5201fc0130076168c31a93590076006c017803d006600fc347801f0026168c011804b0c9601340e9931b274e352a026c64b01223b04890843e809700ec31a802f0062418a01fc03b0036008c9d3803b0c6a004c2d19359007618d434880130b46008c00d81d3005e4d6c858864b0122004c822804c807700cc01780311a8e045a019c0230026161401f869524e600ec019403f807e00c40178013009618d43259062809b08c46258d54809700c401782e8807f008c0098585007e00cc31a803b860e00ea01fc03f005e00f4009865f0d264664628809902fe05dc02d804d0096167c25a806d05a1013600980230099016e0098023060e012c026c5a31eea036480d404b8046004c2c2803b81aa0a4c01d403f8062008c32f817d007e012c052801b060e01d2025c03f005e00f40be813d054a00a40758c89235a00c40118013006618d434487e5208a08440c9831305a219d42ee8c4d095500fe025817d0cbe0294344803e809700c4017801b05d100fe0178031210a0ba2018c02f047e00f2017c02300260134018802f064e1692017c013005e197c02380310046013419181670b4900c600985a30b0a008c026802102320b3403e90070f421c74018402f8046013400985850a2e00bc2d180d50077022c010403180ee0aba017c675004618e401787630d220d5410b8537208a028c0da402f804618e433a802f002601342d2864b0f2607640e993590122197c2eb84e1064e0644142849d06aa1a3c05981f12242020422c8c38805f18e49ac8023009a004c01880910b4a02a40c8802f224201ac354914b0132005c00a817b040e039409d81ec805f074c01740318a2e008c02680130b0a493c2918091182a00ec0188062807703f40c8916b22ae39d2018c86f00d100be9d38d548047008c31c863500a200f2011c023007a016c066831f0026003432f8005206a00c4349869106a2014405285a30bba00bc1a8865f26b214dc5bc803b063208d421f8dc3033205ec0ef403b863e0c2c025824b01120e9a018c013001a008c01e831f0cbe40d4002805b019a170c2eb802f048a396c07b81fd0876022421c81a3074e0a449ac85a302bd008e01f803b00e2345c009800d004202d401885210026161401182fd010e170c2228e73088101c601d803f05260184009800d00421614038403b816a00ec01f404b8cea10ec514824a8077004c00685850076056c70689508077004c2d18091001a043c9ac81910b0a056c14a804b00f200ec7028b4c80f338148b5404b9c1a093201fc0b5021e004c06a85a301224d640c88acf12aa2e1c5a8803b899a0f6c77e864b1e2100764c1898515b205a452b40138bc20074030804b007a09e4009801b009a027c13e8c97059a035414587bb0a8a0c946f882650216099c1b384790c5e025c39e4013803a0184025803d0c72) (q (ReplayFast.packedGroup 6 0x3a407191bf1b55038e0718dc680a71fa42af8052820715940d7401d80e616e41f4400582060012001c0030039008e011800483070f84002417f800642da0bec0030fb105ee001845882ef000c9af4175800624ba0b6c003065505a600186da82cf476c0024165a3a200120afc8250009056600189dc82af000c48e415380062b3a0a5c00322d5052600192ce828f000c62b41438006246a067c003019d04f600193508277406c002413980064bba09bc003184d04d600192768263323c002412b938a0012094c4350009049e00190a0824741dc002411f8ca6001208cc64d0009045e3238004822b18dc002411389ba0012088c00315ad043e001886c821b000c1ae410b80060d62084c00315950406001835681f7000c0c640ef80062482075c003124903a63258004817f194400240a780062612050c005001202fc31b8c8f01f9006e0c180a68013001407485a30006001407780eb01d200c403484730036015c173935f20ee130c24787790e3a11ac07d831f07c2000c00280eb003603bc02b80e900624d7c83b84c300d211cc24780fb0bc20a2c3bc871d08d60b9c75c80a12286377c0778f030bb2118c00440fb83a64e9c74240ef800a3ae400d8b4d0b162d3a075c0051bb203a60748eb901d6480c67e40eb800a03a475c82f11d5a01fc67e8eb122ce1242074c0e91d6233f404580831d6a433475640e9a45633f206dc00305cd032e0018abc817f000c1738031800a000c05f8f350196006c00881c722d600c205fc0050006032c009801b104a168c8ed81d30c1202fc18f90a701b6178206ac06100da117441e40bf800602fc0678f688197032c7d280e901aa3e6a074d22b1b21035603f8d9126363e4a065c4e10006064400180cb1f3602fc77f894300ee24ba065c0050b9202fc53a8f75044e3e9a061c08100d102fe6c880a91dfe02fc7d2812702523b343e28ea0817f001405f80a909ba032c06180fd1d41032e1f387c5186203ba05fc0a922961aa40358ea1002a026408d80c28153000c0c8404b94b6012a049c5b7000901f6002801b170a021c001807d0a462d546f78b8b201e4d440c880771a7501f6002801b170a015c03480e1081101ce29190c322bd010698d914b017500ee2c5865701f500de1de80048063000c07e91572731000e00280a9006e130c00180310f7a01a2018c0050006006c02080928007001401d8289003601f406582e5113613b403980a9081a0f9c01b80fd02ba4e9c0018e851cf63a0c05f85770061032e01b803b00d2001401b80fd00360a2407c818e8077001401d807c817f001403e81d3006e03f4054864b18da3a2c8ab84c711dd024e002807d05ca02a42619375108e024a020c00500fa01040544093806e061203ec005006e02a42708131006e01f43df846d02ea05b203ec0e9000a00dc07e81011d3e02a407580cb01aa004c08284b91d4a32bc049810d082e104c3f5934300fa02fa074c005015200dc07580e901aa11cc2618057091e1de4369812a82030014054803701fa032c2068cf281d7001406a80e908e602a4261803700ae123c3bc871d08d60cc442c890681d300dc03440d5800a00dc07e80e901aa4d0c2d180ca81ab001406a803701d203f44cc81c1045e39f2074c0d5006e03c449b40d581f20014039803701fa006c2d1934303a606cc73e40cb819633ca039c0730009032e98d806b0d523a74750809d0032025c1f28e9e8183038420340bfa74e39f203ec0050ad6193a03dc21500a23652039c03700f501063259342806f001405484dd017e430c01b931b0c96030402083790bdd01060028037007748a40544037800a02a405f849d09ba00dc8b3803b246210dc04c92cb002632bc61b8d8f017100ee00280a9017e12741908041136900de01d80368083001405f80a909ba4c6c5df403b800a02a405f849d0642006c1448d35019600ea01bc037000a02fc05484dd2636430c03e8005017e02a426e931b0036074c5df849d0942125c322810f033e01cc6be4037800a258405f80a9064e18dc26e931b177e127425084970036043c6a78007006e068408a4037800a024c0e98637177e00dc61f804101a502fe00280a909ba02fc085800501aa02ec05f80a90c9613740098215028217241f583e9015a00ac9b48d8e81ab001405484dd017e13541f4864b028102fe00280a909ba205c00280a909ba035432480be8083352c6ca81430081035600280a909ba035433a8961063a03a406f80ad0b92118405c8c370165035600280a909ba035481a40e981aa080c06fc0df1b8e36ac071c0831b69037e06f8085012a369a06fcdb1012e36ea06acbd3178602145e440c181822f4a059c0df016202cc0758d2c8167021411640b19b8a02146d7407d8202363202ec1c713e9014e0cb92da80a34b8c4ac40499e8e3d3c0478f4c806b168c002402180360012006c15b1c022d52002c0050042014c0064005809201440e88abd002601740e682cd000a149c01a80d480a3014402ec021001a00fc01e8049081606a2028c05103f216fc06a405180a20084205800c80a3014402e8013029202cc23c810880bb004c0ac4051800a0144131862b0a4e0a8440240518cb6083a025c5c901710086028825d03f20034009804b0166196c002801100ba00842e086f120da409c3be81c902ca114c154807d235d) (ReplayFast.packedGroup 6 0x10a001c0210cfe00c42e28017005e32c402385850c52195c02181c70076051c00180a7024a25dc14e893d03b615ec0a8877d05c617d408280648087074c01989c901260704291838116b201e46ab403b838e07ec0c480f11c1e1b3c0968079136100c62e2801701d623ec010803b12b9005e01785c51962011c00b803101d6011433f832902b6054c14e80cd233e468c021812f0e4e1b7a022c0a902a634e2018c021008a32c401780170b8a00cc0188da10092444402f8cf5109a31746a681c702223ebc54c4045805e005c027804503b601248888077109a008465885850b8a019c19481f7038e0442033c5c514f9005e354806b07ce19ec4008017013611bc123404f996200cc022857b1ad6023c6b44045805e32c401985c3008a0f5453a8db6808b171403c8b50806300cc018802501863682012c033263648ac01240318a4601cc1c08d9b0af63582017ccb10b8a170c192804f005e00c403380450a4601c4066815a80e332c401985c30b8a0c94027802f0062019c02280350a460e04039802103a601c40e381c1139101c66a2857b1aa1011601a8021008e00cc2c2807b03a601c4049807f014e0114034409380662cd44e4808101ea0704743914b1aad01fe2a0813300fe268a038c0eb00e2257203dc02100f6257449f80e10e4e3b3a03dc02100f62a64538854100ff038407a855080f7198c18f816101fa1c9c0d28ce702d640f41f24071826623ea033ccb1004217142c285c300ce04440e39153030d019e1928faf12a9019626080ca80c30ac400c40018306000202fc2cb0001013e162800080930b0c0004047822e0002019c0e9000100c61638000805f0b04000402d822a0062015c01d009d00a620e800a8047340c04a8cf8803702546e2401981b6000200ac01501fa070402b8021015208640e98bfd1cc625ac0a5401582ae1efc01091570b16259c2a0814d1e6d002e000822901d2037a000c0130001001e065818912850006005811502be002c00a800109c20454015801b003200a4016829f07d230d40a08497000d006e00084e10056002c00a801b0a9a045405580af1a9e027c1f58141092e127411981f100021534005814117ce093c0b384c3035a4564141802280330004270802b0062002c00a8115202e006416f8165053a05fc01783eb01ed00660059017003205e400084e10056005400d854d022a07d4618811b22fe02b406983eb028238cc6c740198002138400a801907d20f340a0402f8002006c2a68be7001605e400a8115014245640b2807b024e04dc02f40158016045403586a90136026400b8015202e046c61a80ff05b100ae005860d0cda2efc019802f02cd006e010800b022a057c00084e10016045400d8215013e00f4013803f000e4a0409380d5061a30c40e1401b800213845bf801b169a01dc00e80b9008217246c6401b969a01dc6ca922b1f3d002e000804700360cd4432811300161efc0ba8e688017004c023801b228204740158029015607ac056813f006a175400540478036011c00d80011a0e00c480893611cf203dc1128335009210dc410405f8086018202ac0b300e101266c78064808f0fa41f5802b015a0482022c0e101c9006e000801b022602a40229167229601ac3548041013200549b48820808b000400d8113008a135425083e90281011601080130036000408981690152456402281bb03a641fc0ad80cf02161eb474d81451df10116000801b008a02a48ac80210026044c0b48d7d11ca01ec2eb80bb007e012c02381ad063e042c0244045800202a48ac80210026130c0808d47249207a48dc91691b12093c04f816d2706008e0e380228037008400d80a901fa057473481750296162c01a8ea680371384000c09300620114000801b10260312024cd8900be050a000c06722ce006c09d811f017e00c405b8115011e0314625805526ee026c65781351f3e012417a81e900fe11340b1800104be043c0c540c5811e053c05f811502763e441f5815901c5019e086811e808b0314073401b8042024c08f80bf022a019c2ee90d7237200c47ce80c5012e3e546258045003607547294067823e024c01880c50192204c0338f950032025c838410d818a00c2080c1e703d200b458740ff853a0432062c0ff018a01546c640ff9b26053c6c540e3811e3e4423184611eee01f2062c08f1b25028616f82d9053a052203fcf87011e3e2a03ac0ad26d1014e6cf8da1011e366a00dc0170d52006a024cf01011e3bf2012c0251f763efc04b8fb6804b00947dc807f1f6900960a7808f1f65006e00d801325d9006e04e802d07ca08a4029809d018a006c04c8523002614ec00f84408037027401683e5003600843fc82288037005c016802500ea3ff408a809d07ca02a404c8029002604e429d822923f2013c08d82e30036009c24d8ce700a1003e01081d300260144007804880eb02a4009809901360404014812101b6362413f80ce800b1614002405380421fe2027cdc51b72023c6e4401d8a4e01f2004c0a1001201d4027914b003a08a2027c009075200c4050817700ea04642c2914b1792014c010804f0a7e40d45f48d3d0aa2052a027c0a1006205dc004914b1792013c0aa40758062002405080e901c629d41f485c9229600ac00c83a1072a0e7c06d80ff07d604a405c80ad00ea02ca071c0312296))) (q (ReplayFast.packedGroup 5 0x11dc5b080118fda1e9400186810afa15fc22b805903ba0884052400f8f3e1e843bb871d211d00362c5854101c21542005c4c302460202000c31f000100260028068800f021c06040058022002c400800b002219ec8b3800d07d600140048017000e05d400780771e9238e47c18223084a05ea00bc011001a0fac00580a9002e006c787808b01063c548668f08803702a4042809526363c1a00bc0a9000a3c64789808f012e3c6c8668f0c801f035c010814a801b0044005809d00d5002e008800b000a292a005c0a9000a03640058013042a00840088005000e05d40a5801d00ee035c7ef400b801a02a4002800b08c20134232800f01b2001c09e817500ee000c6de400f800a044c58d400b801600fc007806d0012016c12a400f8012018c009853a8017002c01380050c0e004c10a8119092a044c241812b0c2a002433180290b9206c403a80548017001430381190226205a002c047026202a40058005002632bc0118033002e006a005c03300e500160048019053a011c0078655000a05f407d8d4f02e6227a002c00f01da006400b85850012002c00283a9093600840a581290a7e1542007c0170066148c00480b5003e00940b88c31018e339c00740258012006400f834b01560a74023802b02e60092015c0330a4612b40048019053a007c1a5919f2462005c40a402580720b8a00fc0330a46129c24180b50026005c004811b01f6339c10a800f819a003a00dc0050056001a00bc03302dd0036004801f01710026009801100320454006803f004e0104054815b00fa002408c80250016128400d85250062005c4a1802f01dd00c6618818116ea01b2017c62b02b60ca4120401b822a0464020800b0942036415880d3003604bc6188163002e250c0778529065203749428a9f26f609ec0f9806f1a390096013803f0b92009405c4009815201f400c815b001a0104013803f007a045401980b5094a03b4081804b0012001405e8023024e46140298329065e032c07780791a62346c6db81bd038a02440518106804700fc0138033160e008c05a400d815200bc00e8051001a032a017c031042a3c5c01a802f1e1600cc0a78523070234fa01ac031042a4c6c6a0401b9b9e006c6dc4031842a001c00e8035263600c4861817500ee02247ef4031800e08540198523006100d601780330a460e04018cd75005500be0178fe91f9a02c4041922b1fb100be0178085016202549158fc6805f3f4c04b8dcf24563f7a012c4610b920232011d29b01a5005e00b8023078d005e06c91ef01a21042001c0031962011c0198036800732c401a802f0b8a32c400b80310006009401081d3279a) (q (ReplayFast.packedGroup 3 0x1c0108108800300040098021000e2e12000c005004201a407c851d000e000438a877110b20aac2fa848f0986000c08a800a800700845184001800618a43f686830652003400080188017002c091824312890006192800102b50036003800d004226f2006c0050029001e00480f900c2003400981c703fe003c2c581c71c1e150433285bd1d9e001c15783ad07621c4c38d877700222534239848f0986048c08a8a4880231fb43d2862900061a042be8017002211cc8024017853211dc352400d801e00b4009800b0019003e0e38338801b00342c581c71c1e1504007855923820eb41d885e7055e1c6c3bb80f3091e) (ReplayFast.packedGroup 0 0x8b4f12a600845bf800900ba001402b40018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35156 : (runProg 6 (evenMask 217) (s35156,get4 s35156 0) p35156).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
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
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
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
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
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
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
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
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h4 h14 h20 h26 h28 h30 h48 h64 h76 h78 h84 h90 h102 h104 h107 h112 h115 h117 h120 h128
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s35156 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4004 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1038,(R (R Z5447 u48 48) u112 112),Z1038,Z1038⟩,⟨Z1832,Z6120,Z1832,Z1832⟩,⟨(R u121 Z2953 121),Z6928,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z247,(R (R Z4488 u48 48) u112 112),Z247,Z247⟩,⟨Z1210,(R Z5558 u107 107),Z1210,Z1210⟩,⟨(R u121 Z2117 121),Z6440,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3232 u64 64),Z7087,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4800 u76 76),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1475,(R (R Z5691 u48 48) u112 112),Z1475,Z1475⟩,⟨Z2325,(R Z6745 u4 4),Z2325,Z2325⟩,⟨Z3525,(R Z7449 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5240 u48 48) u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1654 u128 128),(R (R (R Z5839 u48 48) u112 112) u117 117),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2637,(R Z6833 u4 4),Z2637,Z2637⟩,⟨Z3729,(R Z7696 u28 28),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4216,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1083,(R (R Z5477 u107 107) u117 117),Z1083,Z1083⟩,⟨(R Z1870 u104 104),(R Z6196 u28 28),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u57 Z3019 57),Z6955,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4582,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1277 121),(R Z5582 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2177,(R Z6536 u28 28),Z2177,Z2177⟩,⟨Z3323,(R (R Z7132 u28 28) u104 104),Z3323,Z3323⟩⟩,⟨⟨(R Z545 u107 107),(R (R (R Z4831 u48 48) u76 76) u112 112),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u126 Z1541 126),(R Z5763 u115 115),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z6764 u4 4),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3574,Z7497,Z3574,Z3574⟩⟩,⟨⟨(R u1 Z823 1),(R Z5272 u115 115),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1701 65),(R Z5871 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2706,(R Z6852 u4 4),Z2706,Z2706⟩,⟨Z3783,(R Z7752 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4336 u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1116,(R (R Z5499 u115 115) u117 117),Z1116,Z1116⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z6284,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7038,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4650 u48 48) u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1368,(R Z5624 u107 107),Z1368,Z1368⟩,⟨Z2215,Z6652,Z2215,Z2215⟩,⟨Z3390,(R Z7192 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4868 u76 76) u107 107),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1585,(R Z5784 u117 117),Z1585,Z1585⟩,⟨(R u57 Z2509 57),(R Z6790 u4 4),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3616,Z7542,Z3616,Z3616⟩⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R (R (R Z5294 u48 48) u112 112) u117 117),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R u102 Z1749 102),(R Z5996 u4 4),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u62 Z2790 62),(R Z6872 u4 4),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3835,Z7795,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4404 u115 115),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5525 u48 48) u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2021 71),(R Z6362 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7067,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4696 u115 115) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1392,(R (R Z5665 u48 48) u112 112),Z1392,Z1392⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),(R Z6716 u4 4),(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z3452,(R Z7297 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4900 u76 76) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1605,(R (R Z5813 u107 107) u117 117),Z1605,Z1605⟩,⟨Z2590,(R Z6809 u4 4),Z2590,Z2590⟩,⟨Z3665,(R Z7593 u28 28),Z3665,Z3665⟩⟩,⟨⟨Z943,(R (R Z5424 u48 48) u112 112),Z943,Z943⟩,⟨Z1790,Z6044,Z1790,Z1790⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),Z6892,(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩,⟨Z3876,Z7831,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4015 u76 76) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1049,Z5452,Z1049,Z1049⟩,⟨Z1848,Z6136,Z1848,Z1848⟩,⟨(R u121 Z2957 121),(R Z6936 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u102 Z292 102),Z4508,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u120 Z1223 120),(R Z5562 u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2131 u107 107),Z6460,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3254,Z7092,Z3254,Z3254⟩⟩,⟨⟨Z500,(R Z4807 u76 76),Z500,Z500⟩,⟨Z1481,Z5697,Z1481,Z1481⟩,⟨Z2334,(R Z6750 u4 4),Z2334,Z2334⟩,⟨Z3531,(R Z7463 u104 104),Z3531,Z3531⟩⟩,⟨⟨(R u14 Z770 14),Z5248,(R u14 Z770 14),(R u14 Z770 14)⟩,⟨(R Z1658 u128 128),(R (R (R Z5845 u48 48) u112 112) u115 115),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2669,(R (R Z6839 u4 4) u28 28),Z2669,Z2669⟩,⟨Z3739,(R (R Z7736 u28 28) u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4226 u48 48) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1097 u30 30),(R Z5483 u115 115),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z1894 u38 38),Z6224,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 Z3029 57),Z6965,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4596 u48 48) u107 107) u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z5591 u48 48) u112 112),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2186,(R Z6562 u28 28),Z2186,Z2186⟩,⟨Z3333,(R Z7136 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z559,(R Z4839 u76 76),Z559,Z559⟩,⟨Z1557,(R (R Z5768 u48 48) u112 112),Z1557,Z1557⟩,⟨Z2418,(R Z6770 u4 4),Z2418,Z2418⟩,⟨Z3591,(R Z7512 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z843 65),(R Z5277 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1712,(R Z5964 u4 4),Z1712,Z1712⟩,⟨Z2723,(R Z6857 u4 4),Z2723,Z2723⟩,⟨Z3789,(R Z7763 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4350 u115 115),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1126 u118 118),(R Z5505 u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1981 7),Z6296,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3107,(R Z7048 u104 104),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4655 u48 48) u112 112) u115 115),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1374,Z5631,Z1374,Z1374⟩,⟨Z2246,Z6672,Z2246,Z2246⟩,⟨Z3427,Z7223,Z3427,Z3427⟩⟩,⟨⟨(R u14 Z656 14),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1590,(R (R Z5791 u107 107) u115 115),Z1590,Z1590⟩,⟨(R u121 Z2542 121),(R Z6795 u4 4),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3632,Z7550,Z3632,Z3632⟩⟩,⟨⟨(R u26 Z882 26),(R Z5299 u117 117),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1754,(R (R Z6012 u4 4) u104 104),Z1754,Z1754⟩,⟨Z2839,(R Z6878 u4 4),Z2839,Z2839⟩,⟨Z3858,Z7801,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4408 u117 117),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u71 Z1163 71),Z5530,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z6384 u104 104),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u62 Z3191 62),(R Z7072 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4720 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5671,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z6732 u4 4),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3469,Z7303,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z720 7),Z5216,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5819 u48 48) u112 112) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2608 u118 118),(R (R Z6813 u4 4) u104 104),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3690,Z7602,Z3690,Z3690⟩⟩,⟨⟨(R (R Z968 u84 84) u115 115),Z5429,(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨(R (R Z1815 u107 107) u115 115),Z6068,(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,⟨(R u57 Z2941 57),(R Z6896 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3880,(R Z7846 u104 104),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4024 u48 48) u76 76) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1072 u117 117),(R (R Z5466 u48 48) u112 112),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1858,Z6162,Z1858,Z1858⟩,⟨(R u121 Z2961 121),Z6940,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4566,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1235,(R (R (R Z5567 u48 48) u112 112) u115 115),Z1235,Z1235⟩,⟨(R Z2161 u58 58),(R Z6476 u104 104),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R Z3258 u128 128),(R Z7102 u104 104),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z517,(R Z4813 u76 76),Z517,Z517⟩,⟨Z1490,(R Z5703 u117 117),Z1490,Z1490⟩,⟨Z2345,(R (R Z6754 u4 4) u28 28),Z2345,Z2345⟩,⟨Z3551,Z7470,Z3551,Z3551⟩⟩,⟨⟨(R (R (R Z807 u76 76) u78 78) u112 112),(R Z5253 u115 115),(R (R (R Z807 u76 76) u78 78) u112 112),(R (R (R Z807 u76 76) u78 78) u112 112)⟩,⟨(R u1 Z1672 1),(R (R Z5852 u48 48) u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u20 Z2676 20),(R (R (R Z6843 u4 4) u28 28) u104 104),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3756,(R Z7741 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z35,(R Z4239 u117 117),Z35,Z35⟩,⟨Z1103,(R (R Z5488 u48 48) u112 112),Z1103,Z1103⟩,⟨(R u102 Z1902 102),Z6244,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u57 Z3033 57),(R Z6982 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4616 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1341,(R (R Z5610 u48 48) u112 112),Z1341,Z1341⟩,⟨Z2196,(R Z6584 u104 104),Z2196,Z2196⟩,⟨Z3372,(R Z7153 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u14 Z609 14),(R (R Z4845 u76 76) u117 117),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1574,(R (R Z5773 u48 48) u112 112),Z1574,Z1574⟩,⟨Z2441,(R Z6779 u4 4),Z2441,Z2441⟩,⟨Z3596,(R Z7522 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5281 u107 107) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1732,(R Z5972 u4 4),Z1732,Z1732⟩,⟨Z2738,(R Z6861 u4 4),Z2738,Z2738⟩,⟨Z3803,(R Z7768 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4364,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1132 7),Z5513,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1990 7),(R Z6312 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3120 u128 128),Z7056,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4666 u48 48) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1379,(R (R Z5636 u48 48) u112 112),Z1379,Z1379⟩,⟨Z2256,Z6695,Z2256,Z2256⟩,⟨Z3437,(R Z7254 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u14 Z667 14),(R (R (R Z4883 u48 48) u76 76) u112 112),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1595,(R (R (R (R Z5798 u48 48) u107 107) u112 112) u117 117),Z1595,Z1595⟩,⟨Z2576,(R Z6799 u4 4),Z2576,Z2576⟩,⟨Z3642,Z7566,Z3642,Z3642⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5305 u115 115),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1758,(R Z6022 u4 4),Z1758,Z1758⟩,⟨(R u120 Z2859 120),Z6884,(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3862,Z7813,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4443 u48 48) u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5547 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,Z6404,Z2083,Z2083⟩,⟨(R u126 Z3205 126),Z7076,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),(R (R Z4775 u76 76) u107 107),(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨Z1447,(R Z5679 u107 107),Z1447,Z1447⟩,⟨Z2306,(R Z6737 u4 4),Z2306,Z2306⟩,⟨Z3505,Z7393,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z733 71),Z5221,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1635,(R Z5824 u117 117),Z1635,Z1635⟩,⟨Z2616,(R Z6817 u4 4),Z2616,Z2616⟩,⟨Z3708,Z7622,Z3708,Z3708⟩⟩,⟨⟨(R u20 Z977 20),(R Z5434 u107 107),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1819,Z6104,Z1819,Z1819⟩,⟨(R u57 Z2945 57),Z6900,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4033 u76 76) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1076,Z5471,Z1076,Z1076⟩,⟨(R Z1865 u104 104),Z6176,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6947,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4572 u115 115),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5573 u117 117),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2166,(R Z6496 u28 28),Z2166,Z2166⟩,⟨Z3317,Z7124,Z3317,Z3317⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4822 u76 76) u117 117),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1498,(R (R Z5757 u107 107) u117 117),Z1498,Z1498⟩,⟨(R u62 Z2354 62),(R (R Z6759 u4 4) u104 104),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3568,(R Z7481 u104 104),Z3568,Z3568⟩⟩,⟨⟨Z811,(R Z5268 u107 107),Z811,Z811⟩,⟨(R u65 Z1694 65),Z5862,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u20 Z2686 20),(R (R Z6847 u4 4) u28 28),(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3776,(R Z7747 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4330,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1108,(R (R Z5493 u48 48) u112 112),Z1108,Z1108⟩,⟨(R u102 Z1959 102),Z6260,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u121 Z3057 121),Z7020,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4630 u115 115),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1359,Z5615,Z1359,Z1359⟩,⟨Z2207,Z6600,Z2207,Z2207⟩,⟨Z3384,(R Z7165 u104 104),Z3384,Z3384⟩⟩,⟨⟨Z644,(R (R (R Z4861 u48 48) u76 76) u112 112),Z644,Z644⟩,⟨Z1580,Z5778,Z1580,Z1580⟩,⟨(R (R Z2450 u107 107) u112 112),(R Z6784 u4 4),(R (R Z2450 u107 107) u112 112),(R (R Z2450 u107 107) u112 112)⟩,⟨Z3611,(R Z7528 u28 28),Z3611,Z3611⟩⟩,⟨⟨Z859,(R Z5287 u115 115),Z859,Z859⟩,⟨Z1741,(R Z5984 u4 4),Z1741,Z1741⟩,⟨Z2744,(R Z6866 u4 4),Z2744,Z2744⟩,⟨Z3824,(R Z7777 u104 104),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4394 u48 48) u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1141 7),Z5519,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1996 7),Z6340,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7061,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4671 u48 48) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1388,(R (R Z5643 u115 115) u117 117),Z1388,Z1388⟩,⟨(R Z2264 u48 48),Z6712,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3446,(R Z7284 u104 104),Z3446,Z3446⟩⟩,⟨⟨(R (R u14 Z678 14) u30 30),(R (R (R Z4888 u48 48) u76 76) u112 112),(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨Z1601,(R (R Z5803 u107 107) u117 117),Z1601,Z1601⟩,⟨(R Z2584 u58 58),(R Z6804 u4 4),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3649,(R Z7589 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5312,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1770,Z6031,Z1770,Z1770⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),Z6888,(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩,⟨Z3868,(R Z7824 u104 104),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4474,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1182,(R Z5553 u107 107),Z1182,Z1182⟩,⟨(R u57 Z2095 57),Z6416,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3211,Z7081,Z3211,Z3211⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),(R (R Z4779 u76 76) u115 115),(R u26 (R u14 Z459 14) 26),(R u26 (R u14 Z459 14) 26)⟩,⟨Z1464,Z5686,Z1464,Z1464⟩,⟨Z2318,(R Z6741 u4 4),Z2318,Z2318⟩,⟨Z3519,(R Z7444 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5228 u48 48) u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1643,(R Z5831 u115 115),Z1643,Z1643⟩,⟨Z2630,(R Z6823 u4 4),Z2630,Z2630⟩,⟨Z3715,Z7683,Z3715,Z3715⟩⟩,⟨⟨(R (R u20 (R Z995 u4 4) 20) u28 28),(R Z5439 u117 117),(R (R u20 (R Z995 u4 4) 20) u28 28),(R (R u20 (R Z995 u4 4) 20) u28 28)⟩,⟨Z1824,Z6112,Z1824,Z1824⟩,⟨(R u121 Z2949 121),(R Z6922 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z3992 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4011 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1044,Z5448,Z1044,Z1044⟩,⟨Z1835,Z6124,Z1835,Z1835⟩,⟨(R u121 Z2954 121),Z6932,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4494 u115 115),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u120 Z1212 120),(R (R Z5559 u48 48) u112 112),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2119 121),Z6448,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3233 u64 64),Z7088,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R Z4803 u76 76),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1476,(R (R Z5692 u48 48) u112 112),Z1476,Z1476⟩,⟨Z2328,(R Z6746 u4 4),Z2328,Z2328⟩,⟨Z3527,(R Z7450 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u71 Z751 71),Z5241,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1655 u128 128),(R (R Z5841 u48 48) u112 112),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2639,(R (R Z6834 u4 4) u104 104),Z2639,Z2639⟩,⟨Z3733,Z7716,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4220 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1088,(R Z5479 u107 107),Z1088,Z1088⟩,⟨Z1871,Z6200,Z1871,Z1871⟩,⟨(R u57 Z3020 57),Z6957,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4592 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1279 121),(R Z5583 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2180,(R (R Z6552 u28 28) u104 104),Z2180,Z2180⟩,⟨Z3326,(R Z7133 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z547,(R Z4832 u76 76),Z547,Z547⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5764 u117 117),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u126 (R u102 Z2391 102) 126),(R Z6765 u4 4),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3575,(R Z7502 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u1 Z825 1),(R Z5273 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1703 65),(R Z5956 u4 4),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 Z2709 120),(R Z6854 u4 4),(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3784,(R Z7753 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4342 u48 48) u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1119,(R Z5501 u115 115),Z1119,Z1119⟩,⟨(R (R u102 Z1975 102) u118 118),Z6286,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7041,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4651 u48 48) u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1369,(R (R Z5625 u48 48) u112 112),Z1369,Z1369⟩,⟨Z2242,(R Z6656 u104 104),Z2242,Z2242⟩,⟨Z3422,(R Z7205 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z651,(R (R (R (R Z4869 u48 48) u76 76) u107 107) u112 112),Z651,Z651⟩,⟨Z1586,(R Z5785 u117 117),Z1586,Z1586⟩,⟨(R u57 Z2512 57),(R Z6791 u4 4),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3617,(R Z7547 u104 104),Z3617,Z3617⟩⟩,⟨⟨(R u20 Z877 20),(R (R Z5296 u48 48) u112 112),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u102 Z1750 102),(R Z6000 u4 4),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2825,(R (R Z6874 u4 4) u104 104),Z2825,Z2825⟩,⟨Z3837,(R Z7798 u104 104),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4405 u117 117),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1149 7),Z5526,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2022 71),(R Z6364 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7068,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4704 u115 115),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1393,(R Z5667 u115 115),Z1393,Z1393⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),(R Z6718 u4 4),(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3454,Z7299,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z714 7),Z5210,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1606,(R Z5816 u107 107),Z1606,Z1606⟩,⟨Z2596,(R Z6810 u4 4),Z2596,Z2596⟩,⟨Z3668,(R Z7594 u28 28),Z3668,Z3668⟩⟩,⟨⟨(R Z964 u84 84),Z5425,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1791,Z6052,Z1791,Z1791⟩,⟨(R u57 Z2938 57),Z6893,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3877,Z7838,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4020 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1050,Z5453,Z1050,Z1050⟩,⟨Z1852,Z6154,Z1852,Z1852⟩,⟨(R u121 Z2958 121),Z6937,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4556 u107 107),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u120 Z1224 120),Z5564,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2151,Z6464,Z2151,Z2151⟩,⟨Z3255,Z7093,Z3255,Z3255⟩⟩,⟨⟨Z503,(R (R Z4808 u76 76) u115 115),Z503,Z503⟩,⟨Z1484,(R (R Z5698 u115 115) u117 117),Z1484,Z1484⟩,⟨Z2336,(R Z6751 u4 4),Z2336,Z2336⟩,⟨Z3533,Z7465,Z3533,Z3533⟩⟩,⟨⟨(R Z783 u48 48),(R Z5249 u107 107),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1659,(R (R (R Z5846 u48 48) u112 112) u115 115),Z1659,Z1659⟩,⟨(R u20 Z2670 20),(R (R Z6840 u4 4) u28 28),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3741,(R Z7737 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4227 u48 48) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1098 u30 30),(R Z5484 u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1897,Z6232,Z1897,Z1897⟩,⟨(R u57 Z3030 57),(R Z6972 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4602 u107 107) u115 115),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5593 u115 115),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2187,(R Z6568 u28 28),Z2187,Z2187⟩,⟨Z3337,Z7141,Z3337,Z3337⟩⟩,⟨⟨(R (R Z570 u4 4) u28 28),(R (R (R Z4842 u48 48) u76 76) u112 112),(R (R Z570 u4 4) u28 28),(R (R Z570 u4 4) u28 28)⟩,⟨Z1560,(R (R (R Z5769 u48 48) u112 112) u115 115),Z1560,Z1560⟩,⟨(R Z2423 u48 48),(R Z6771 u4 4),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3593,Z7515,Z3593,Z3593⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5278 u48 48) u107 107) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1715,(R Z5966 u4 4),Z1715,Z1715⟩,⟨Z2729,(R (R Z6858 u4 4) u104 104),Z2729,Z2729⟩,⟨Z3792,(R Z7764 u28 28),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4352 u115 115),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1127 u118 118),Z5508,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1984 7),Z6300,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3117,Z7049,Z3117,Z3117⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4658 u48 48) u112 112) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1375,(R (R Z5632 u48 48) u112 112),Z1375,Z1375⟩,⟨Z2250,(R Z6680 u104 104),Z2250,Z2250⟩,⟨Z3428,Z7225,Z3428,Z3428⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z4874 u76 76) u107 107),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1591,(R Z5794 u107 107),Z1591,Z1591⟩,⟨(R (R Z2556 u115 115) u117 117),(R (R Z6796 u4 4) u28 28),(R (R Z2556 u115 115) u117 117),(R (R Z2556 u115 115) u117 117)⟩,⟨Z3633,(R Z7557 u104 104),Z3633,Z3633⟩⟩,⟨⟨(R u26 Z884 26),Z5301,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u102 Z1755 102),(R Z6014 u4 4),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R Z2848 u56 56),(R Z6879 u4 4),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3859,(R Z7808 u104 104),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4416,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u71 Z1165 71),Z5531,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2054 u38 38) u48 48) u56 56),Z6392,(R (R (R Z2054 u38 38) u48 48) u56 56),(R (R (R Z2054 u38 38) u48 48) u56 56)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z7073,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨Z436,(R Z4769 u76 76),Z436,Z436⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z5673 u48 48) u107 107) u112 112),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2295,(R Z6733 u4 4),Z2295,Z2295⟩,⟨Z3500,(R Z7322 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z722 7),(R Z5217 u115 115),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5821 u48 48) u112 112),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2610,(R Z6814 u4 4),Z2610,Z2610⟩,⟨Z3691,Z7603,Z3691,Z3691⟩⟩,⟨⟨(R Z969 u115 115),Z5430,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R (R Z1816 u107 107) u115 115),Z6092,(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,⟨(R u57 Z2942 57),Z6897,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3881,Z7849,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4028 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1073 u117 117),Z5467,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1859,Z6164,Z1859,Z1859⟩,⟨(R u121 Z2962 121),(R Z6941 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4567,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R (R Z5568 u48 48) u112 112) u117 117),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R Z2162 u58 58),Z6484,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R Z3259 u128 128),Z7103,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z518,(R Z4814 u76 76),Z518,Z518⟩,⟨Z1495,Z5707,Z1495,Z1495⟩,⟨Z2346,(R Z6755 u4 4),Z2346,Z2346⟩,⟨Z3563,Z7472,Z3563,Z3563⟩⟩,⟨⟨(R (R Z808 u78 78) u112 112),(R Z5254 u117 117),(R (R Z808 u78 78) u112 112),(R (R Z808 u78 78) u112 112)⟩,⟨(R u1 Z1674 1),(R Z5855 u115 115),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2680,(R (R Z6844 u4 4) u28 28),Z2680,Z2680⟩,⟨Z3757,(R (R Z7743 u28 28) u104 104),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4248,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1104,(R (R (R Z5489 u48 48) u112 112) u115 115),Z1104,Z1104⟩,⟨(R Z1923 u117 117),Z6248,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z3034 57),Z6988,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z334,(R (R Z4623 u48 48) u112 112),Z334,Z334⟩,⟨Z1352,Z5611,Z1352,Z1352⟩,⟨Z2198,Z6588,Z2198,Z2198⟩,⟨Z3373,Z7154,Z3373,Z3373⟩⟩,⟨⟨Z615,(R Z4847 u76 76),Z615,Z615⟩,⟨Z1577,(R Z5774 u115 115),Z1577,Z1577⟩,⟨Z2443,(R Z6780 u4 4),Z2443,Z2443⟩,⟨Z3608,(R Z7524 u28 28),Z3608,Z3608⟩⟩,⟨⟨(R u65 Z853 65),(R Z5283 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1734 u38 38),(R Z5974 u4 4),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2740,(R Z6863 u4 4),Z2740,Z2740⟩,⟨Z3805,Z7769,Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z88,Z4384,Z88,Z88⟩,⟨(R u7 Z1135 7),(R (R Z5514 u48 48) u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1992 7),Z6316,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3123 u128 128),(R Z7058 u28 28),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4667 u48 48) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1384,(R (R Z5637 u48 48) u112 112),Z1384,Z1384⟩,⟨Z2257,Z6700,Z2257,Z2257⟩,⟨Z3439,Z7263,Z3439,Z3439⟩⟩,⟨⟨(R (R u14 Z675 14) u30 30),(R (R (R (R Z4884 u48 48) u76 76) u112 112) u115 115),(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨Z1597,(R (R (R Z5800 u48 48) u107 107) u112 112),Z1597,Z1597⟩,⟨Z2579,(R Z6800 u4 4),Z2579,Z2579⟩,⟨Z3644,(R Z7568 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5306 u115 115),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1762,(R Z6024 u4 4),Z1762,Z1762⟩,⟨(R u120 Z2860 120),Z6885,(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3863,Z7815,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4448,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1172 71),Z5550,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2086 57),(R Z6410 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3206 126),(R Z7077 u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4776 u76 76),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1458,(R (R Z5680 u48 48) u112 112),Z1458,Z1458⟩,⟨Z2310,(R (R Z6738 u4 4) u28 28),Z2310,Z2310⟩,⟨Z3508,(R Z7401 u28 28),Z3508,Z3508⟩⟩,⟨⟨(R u71 Z736 71),Z5222,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1637,Z5826,Z1637,Z1637⟩,⟨Z2619,(R Z6818 u4 4),Z2619,Z2619⟩,⟨Z3710,Z7628,Z3710,Z3710⟩⟩,⟨⟨(R u20 Z983 20),Z5435,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1820,Z6108,Z1820,Z1820⟩,⟨(R u57 Z2946 57),Z6918,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4035 u76 76) u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1077,(R Z5473 u107 107),Z1077,Z1077⟩,⟨(R Z1866 u104 104),Z6180,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6949 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4574 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1248 57),(R (R Z5577 u115 115) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2171,Z6500,Z2171,Z2171⟩,⟨Z3318,(R Z7128 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4825 u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1499,(R Z5759 u107 107),Z1499,Z1499⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z6760 u4 4),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3569,Z7484,Z3569,Z3569⟩⟩,⟨⟨(R u1 Z814 1),Z5269,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1695 65),(R (R Z5864 u115 115) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2687 u56 56),(R Z6849 u4 4),(R Z2687 u56 56),(R Z2687 u56 56)⟩,⟨Z3778,(R (R Z7749 u28 28) u104 104),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4331,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1110,(R Z5494 u115 115),Z1110,Z1110⟩,⟨(R u102 Z1968 102),Z6268,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z3071,Z7023,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z342 7),(R Z4632 u115 115),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1363 u28 28),(R Z5617 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2209,Z6632,Z2209,Z2209⟩,⟨Z3385,Z7168,Z3385,Z3385⟩⟩,⟨⟨(R Z646 u78 78),(R Z4862 u76 76),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1581,(R (R Z5779 u115 115) u117 117),Z1581,Z1581⟩,⟨(R (R Z2452 u107 107) u112 112),(R Z6786 u4 4),(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,⟨Z3613,(R Z7530 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z864,(R Z5288 u117 117),Z864,Z864⟩,⟨(R u102 Z1743 102),(R Z5988 u4 4),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2745,(R Z6867 u4 4),Z2745,Z2745⟩,⟨Z3825,Z7778,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4396 u48 48) u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1143 7),Z5520,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2016 71),Z6342,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7062,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4676 u115 115),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1389,(R Z5646 u115 115),Z1389,Z1389⟩,⟨(R Z2268 u48 48),(R Z6713 u4 4),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3447,Z7293,Z3447,Z3447⟩⟩,⟨⟨Z705,(R (R Z4889 u76 76) u115 115),Z705,Z705⟩,⟨Z1602,(R (R (R Z5807 u107 107) u115 115) u117 117),Z1602,Z1602⟩,⟨(R Z2585 u58 58),(R Z6806 u4 4),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3651,(R Z7590 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z917,Z5419,Z917,Z917⟩,⟨Z1773,Z6032,Z1773,Z1773⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),Z6889,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,⟨Z3873,(R Z7825 u104 104),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4478 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u20 Z1187 20),(R (R Z5554 u107 107) u115 115),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u57 Z2100 57),Z6424,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3229,Z7082,Z3229,Z3229⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R (R Z4780 u76 76) u117 117),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R Z1469 u30 30),(R (R Z5687 u48 48) u112 112),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2320,(R Z6742 u4 4),Z2320,Z2320⟩,⟨Z3521,(R Z7445 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z745 71),(R Z5231 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1644,(R Z5833 u117 117),Z1644,Z1644⟩,⟨Z2632,(R Z6828 u4 4),Z2632,Z2632⟩,⟨Z3716,(R Z7690 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R (R u20 (R Z996 u4 4) 20) u28 28),Z5441,(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R u20 (R Z996 u4 4) 20) u28 28)⟩,⟨Z1826,Z6114,Z1826,Z1826⟩,⟨(R u121 Z2950 121),Z6924,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z3996 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4012 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1046,(R Z5449 u115 115),Z1046,Z1046⟩,⟨Z1846,(R Z6130 u28 28),Z1846,Z1846⟩,⟨(R u121 Z2955 121),Z6933,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4498 u117 117),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u120 Z1217 120),Z5560,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u121 Z2126 121),Z6452,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3234 u64 64),(R Z7090 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z493,(R (R Z4804 u76 76) u107 107),Z493,Z493⟩,⟨Z1478,(R Z5693 u115 115),Z1478,Z1478⟩,⟨Z2330,(R Z6747 u4 4),Z2330,Z2330⟩,⟨Z3528,(R Z7451 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z754,(R Z5243 u117 117),Z754,Z754⟩,⟨(R Z1656 u128 128),(R (R Z5842 u48 48) u112 112),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2666,(R Z6835 u4 4),Z2666,Z2666⟩,⟨Z3735,(R Z7733 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4224,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1092,(R Z5480 u107 107),Z1092,Z1092⟩,⟨Z1888,Z6208,Z1888,Z1888⟩,⟨(R u57 Z3021 57),Z6958,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4594 u48 48) u107 107) u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1280 121),Z5586,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2183,(R Z6554 u28 28),Z2183,Z2183⟩,⟨Z3327,(R Z7134 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z550,(R (R Z4834 u76 76) u117 117),Z550,Z550⟩,⟨Z1553,Z5766,Z1553,Z1553⟩,⟨Z2401,(R Z6766 u4 4),Z2401,Z2401⟩,⟨Z3579,Z7506,Z3579,Z3579⟩⟩,⟨⟨(R u1 Z827 1),Z5275,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1704 65),(R Z5958 u4 4),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2716 u84 84) u115 115),(R Z6855 u4 4),(R (R Z2716 u84 84) u115 115),(R (R Z2716 u84 84) u115 115)⟩,⟨Z3786,(R (R Z7759 u28 28) u104 104),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4343 u48 48) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1124 u118 118),(R Z5502 u115 115),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z6288,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨Z3105,Z7044,Z3105,Z3105⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4652 u48 48) u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1372,(R Z5627 u115 115),Z1372,Z1372⟩,⟨Z2244,Z6664,Z2244,Z2244⟩,⟨Z3424,(R Z7217 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u14 Z653 14),(R (R Z4870 u76 76) u107 107),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1588,Z5788,Z1588,Z1588⟩,⟨(R u57 Z2518 57),(R Z6793 u4 4),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3619,Z7548,Z3619,Z3619⟩⟩,⟨⟨(R u26 (R u20 Z878 20) 26),(R (R Z5297 u48 48) u112 112),(R u26 (R u20 Z878 20) 26),(R u26 (R u20 Z878 20) 26)⟩,⟨(R u102 Z1751 102),(R Z6004 u4 4),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2836,(R (R Z6875 u4 4) u104 104),Z2836,Z2836⟩,⟨Z3841,Z7799,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4406 u117 117),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1158 71),(R Z5527 u115 115),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2023 71),Z6368,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z3181 62),Z7069,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4708 u115 115),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1427,(R Z5668 u117 117),Z1427,Z1427⟩,⟨(R (R Z2292 u76 76) u107 107),(R (R Z6721 u4 4) u28 28),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3456,Z7300,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z716 7),Z5212,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1614,(R (R Z5817 u48 48) u112 112),Z1614,Z1614⟩,⟨Z2602,(R Z6811 u4 4),Z2602,Z2602⟩,⟨Z3670,(R Z7595 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R (R Z966 u84 84) u115 115),(R Z5426 u115 115),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨(R Z1813 u107 107),Z6056,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u57 Z2939 57),Z6894,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3878,(R Z7843 u104 104),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4022 u48 48) u76 76) u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1051,(R Z5464 u107 107),Z1051,Z1051⟩,⟨Z1853,Z6155,Z1853,Z1853⟩,⟨(R u121 Z2959 121),Z6938,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4562 u48 48) u112 112),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u120 Z1228 120),Z5565,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2157 u58 58),Z6468,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3256,(R Z7097 u28 28),Z3256,Z3256⟩⟩,⟨⟨Z514,(R (R Z4809 u76 76) u117 117),Z514,Z514⟩,⟨Z1485,(R Z5700 u115 115),Z1485,Z1485⟩,⟨Z2342,(R Z6752 u4 4),Z2342,Z2342⟩,⟨Z3534,Z7466,Z3534,Z3534⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),Z5250,(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨(R u1 Z1663 1),(R (R (R Z5848 u48 48) u112 112) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2674,(R (R Z6841 u4 4) u28 28),Z2674,Z2674⟩,⟨Z3752,(R Z7739 u28 28),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4232,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1101 u30 30),Z5486,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u102 Z1898 102),Z6236,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u57 Z3031 57),Z6976,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4604 u107 107) u115 115),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5596,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2188,Z6576,Z2188,Z2188⟩,⟨Z3339,(R Z7147 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R Z4843 u76 76),(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨Z1566,(R (R (R Z5770 u48 48) u112 112) u117 117),Z1566,Z1566⟩,⟨(R Z2425 u48 48),(R (R Z6774 u4 4) u104 104),(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3594,Z7518,Z3594,Z3594⟩⟩,⟨⟨(R u65 Z847 65),(R Z5279 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1720,(R Z5968 u4 4),Z1720,Z1720⟩,⟨Z2731,(R Z6859 u4 4),Z2731,Z2731⟩,⟨Z3799,(R Z7765 u28 28),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4354 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1128 u118 118),Z5509,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1986 7),Z6304,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z3118 u128 128),Z7054,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R Z386 u104 104),(R (R (R Z4659 u48 48) u112 112) u117 117),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1376,(R (R (R Z5633 u48 48) u112 112) u115 115),Z1376,Z1376⟩,⟨Z2251,(R Z6688 u104 104),Z2251,Z2251⟩,⟨Z3430,(R (R Z7252 u28 28) u104 104),Z3430,Z3430⟩⟩,⟨⟨(R u14 Z663 14),(R (R Z4875 u76 76) u107 107),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1592,(R (R (R Z5796 u48 48) u107 107) u112 112),Z1592,Z1592⟩,⟨Z2560,(R Z6797 u4 4),Z2560,Z2560⟩,⟨Z3635,(R Z7558 u104 104),Z3635,Z3635⟩⟩,⟨⟨Z897,Z5302,Z897,Z897⟩,⟨(R u102 Z1756 102),(R Z6016 u4 4),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2850 u56 56),(R Z6880 u4 4),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3860,(R Z7809 u104 104),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4441 u48 48) u112 112),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u71 Z1167 71),Z5543,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2055 u48 48) u56 56),Z6395,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u126 Z3198 126),Z7074,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z440,(R Z4770 u76 76),Z440,Z440⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5674 u107 107),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2297,(R Z6734 u4 4),Z2297,Z2297⟩,⟨Z3501,(R (R Z7357 u28 28) u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z723 7),(R Z5218 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1633,(R (R Z5822 u48 48) u112 112),Z1633,Z1633⟩,⟨(R Z2611 u118 118),(R Z6815 u4 4),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3696,Z7612,Z3696,Z3696⟩⟩,⟨⟨(R u20 Z971 20),Z5431,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R (R Z1817 u107 107) u115 115),Z6100,(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨(R u57 Z2943 57),Z6898,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3882,Z7850,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4030 u76 76) u115 115),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1074 u117 117),(R Z5468 u115 115),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1860,Z6168,Z1860,Z1860⟩,⟨(R u121 Z2963 121),Z6942,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4568,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z5570 u48 48) u112 112),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2163,Z6488,Z2163,Z2163⟩,⟨(R Z3260 u128 128),Z7114,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z519,(R Z4818 u76 76),Z519,Z519⟩,⟨Z1496,(R (R (R Z5754 u48 48) u107 107) u112 112),Z1496,Z1496⟩,⟨Z2347,(R Z6757 u4 4),Z2347,Z2347⟩,⟨Z3564,(R Z7479 u104 104),Z3564,Z3564⟩⟩,⟨⟨(R (R Z809 u76 76) u112 112),Z5256,(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨(R u65 Z1689 65),(R Z5858 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u20 Z2681 20),(R (R Z6845 u4 4) u28 28),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3763,(R Z7744 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4316,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1105,(R (R (R Z5490 u48 48) u112 112) u117 117),Z1105,Z1105⟩,⟨(R u102 Z1955 102),Z6252,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u121 Z3045 121),(R (R Z6996 u28 28) u104 104),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4624 u48 48) u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1353,(R Z5612 u115 115),Z1353,Z1353⟩,⟨Z2200,Z6592,Z2200,Z2200⟩,⟨Z3380,(R Z7163 u104 104),Z3380,Z3380⟩⟩,⟨⟨Z625,(R Z4848 u76 76),Z625,Z625⟩,⟨Z1578,(R Z5775 u117 117),Z1578,Z1578⟩,⟨(R (R Z2448 u107 107) u112 112),(R Z6782 u4 4),(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩,⟨Z3609,(R (R Z7526 u28 28) u104 104),Z3609,Z3609⟩⟩,⟨⟨(R u65 Z854 65),(R Z5284 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1735 u38 38),(R Z5976 u4 4),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2741,(R (R Z6864 u4 4) u104 104),Z2741,Z2741⟩,⟨Z3806,(R Z7771 u104 104),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4388 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5516 u115 115),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1993 7),Z6324,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3124,Z7059,Z3124,Z3124⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4668 u48 48) u112 112),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1385,(R Z5638 u115 115),Z1385,Z1385⟩,⟨Z2258,Z6704,Z2258,Z2258⟩,⟨Z3443,Z7274,Z3443,Z3443⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),(R (R (R (R Z4885 u48 48) u76 76) u112 112) u117 117),(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨Z1598,(R (R (R Z5801 u48 48) u107 107) u112 112),Z1598,Z1598⟩,⟨(R Z2581 u58 58),(R (R Z6801 u4 4) u104 104),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3645,(R Z7578 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5308 u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1765,(R Z6028 u4 4),Z1765,Z1765⟩,⟨(R (R Z2877 u115 115) u117 117),Z6886,(R (R Z2877 u115 115) u117 117),(R (R Z2877 u115 115) u117 117)⟩,⟨Z3864,Z7822,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4452 u115 115),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1174 71),(R Z5551 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2089 57),(R Z6411 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3209 126),Z7078,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u26 Z456 26),(R (R (R Z4777 u48 48) u76 76) u112 112),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1459,(R Z5682 u115 115),Z1459,Z1459⟩,⟨Z2313,(R Z6739 u4 4),Z2313,Z2313⟩,⟨Z3509,Z7409,Z3509,Z3509⟩⟩,⟨⟨(R u71 Z739 71),Z5225,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1638,Z5827,Z1638,Z1638⟩,⟨Z2620,(R Z6820 u4 4),Z2620,Z2620⟩,⟨Z3712,(R Z7633 u28 28),Z3712,Z3712⟩⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R (R Z5436 u48 48) u112 112),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1821,Z6110,Z1821,Z1821⟩,⟨(R u57 Z2947 57),Z6919,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z3984 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4036 u76 76) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1079,(R (R (R Z5474 u48 48) u107 107) u112 112),Z1079,Z1079⟩,⟨(R Z1867 u104 104),Z6184,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6952,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4575 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1274 121),(R Z5579 u115 115),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2173,Z6512,Z2173,Z2173⟩,⟨Z3319,(R Z7129 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4828 u76 76),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u126 Z1530 126),(R (R Z5761 u48 48) u112 112),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z6762 u4 4),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3570,(R Z7491 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5270 u48 48) u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1698 65),(R (R Z5865 u115 115) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 Z2703 120),(R Z6850 u4 4),(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3780,(R Z7750 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4332,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1113,(R Z5495 u117 117),Z1113,Z1113⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z6272,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7032,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4633 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1364 u28 28),(R (R (R Z5618 u48 48) u107 107) u112 112),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2210,(R Z6636 u104 104),Z2210,Z2210⟩,⟨Z3386,Z7175,Z3386,Z3386⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4863 u76 76) u115 115),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1583,(R Z5781 u115 115),Z1583,Z1583⟩,⟨(R Z2453 u107 107),(R (R Z6788 u4 4) u104 104),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3614,Z7539,Z3614,Z3614⟩⟩,⟨⟨(R u26 (R u20 Z866 20) 26),(R (R Z5292 u48 48) u112 112),(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨(R u102 Z1744 102),(R (R Z5990 u4 4) u28 28),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u62 Z2777 62),(R Z6868 u4 4),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3830,Z7779,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4399,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5523 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2018 71),Z6348,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7063 u104 104),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4688,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1390,(R Z5649 u117 117),Z1390,Z1390⟩,⟨Z2282,(R Z6714 u4 4),Z2282,Z2282⟩,⟨Z3449,Z7294,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4890 u76 76) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1603,(R (R Z5809 u107 107) u115 115),Z1603,Z1603⟩,⟨(R Z2586 u58 58),(R Z6807 u4 4),(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3661,(R Z7591 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u20 Z921 20),(R Z5422 u107 107),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1787,Z6036,Z1787,Z1787⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),Z6890,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩,⟨Z3874,Z7828,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4480 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u20 Z1193 20),(R (R Z5555 u107 107) u117 117),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u57 Z2102 57),Z6428,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3230,(R Z7085 u28 28),Z3230,Z3230⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R Z4783 u76 76),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨(R Z1470 u30 30),(R (R (R Z5688 u48 48) u112 112) u115 115),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2321,(R (R Z6743 u4 4) u104 104),Z2321,Z2321⟩,⟨Z3522,(R Z7446 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z746 71),Z5233,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1646,(R Z5834 u117 117),Z1646,Z1646⟩,⟨Z2634,(R (R Z6829 u4 4) u28 28),Z2634,Z2634⟩,⟨Z3718,(R (R Z7692 u28 28) u104 104),Z3718,Z3718⟩⟩,⟨⟨Z1023,Z5444,Z1023,Z1023⟩,⟨Z1829,Z6115,Z1829,Z1829⟩,⟨(R u121 Z2951 121),Z6925,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4002 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4014 u76 76) u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1047,(R Z5450 u117 117),Z1047,Z1047⟩,⟨Z1847,(R Z6132 u28 28),Z1847,Z1847⟩,⟨(R u121 Z2956 121),Z6934,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u102 Z289 102),Z4506,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1222,(R Z5561 u115 115),Z1222,Z1222⟩,⟨(R u121 Z2128 121),(R Z6456 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3237,Z7091,Z3237,Z3237⟩⟩,⟨⟨Z497,(R (R (R Z4806 u48 48) u76 76) u112 112),Z497,Z497⟩,⟨Z1479,Z5696,Z1479,Z1479⟩,⟨Z2332,(R Z6749 u4 4),Z2332,Z2332⟩,⟨Z3530,Z7461,Z3530,Z3530⟩⟩,⟨⟨Z758,Z5245,Z758,Z758⟩,⟨(R Z1657 u128 128),(R (R (R (R Z5843 u48 48) u112 112) u115 115) u117 117),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2668,(R Z6837 u4 4),Z2668,Z2668⟩,⟨Z3737,(R Z7734 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4225 u48 48) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1095,(R (R Z5481 u48 48) u112 112),Z1095,Z1095⟩,⟨(R Z1893 u38 38),Z6212,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z3022 57),(R Z6961 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4595 u48 48) u107 107) u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1282 u90 90),Z5590,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2185,(R Z6560 u28 28),Z2185,Z2185⟩,⟨Z3331,(R Z7135 u28 28),Z3331,Z3331⟩⟩,⟨⟨Z553,(R Z4837 u76 76),Z553,Z553⟩,⟨Z1554,Z5767,Z1554,Z1554⟩,⟨Z2413,(R (R Z6769 u4 4) u28 28),Z2413,Z2413⟩,⟨Z3589,Z7508,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z840 65),Z5276,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1706,(R Z5960 u4 4),Z1706,Z1706⟩,⟨Z2722,(R Z6856 u4 4),Z2722,Z2722⟩,⟨Z3787,(R (R Z7760 u28 28) u104 104),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4344 u48 48) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1125 u118 118),(R Z5504 u117 117),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1977,Z6292,Z1977,Z1977⟩,⟨Z3106,Z7046,Z3106,Z3106⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4654 u48 48) u112 112) u115 115),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1373,(R Z5628 u117 117),Z1373,Z1373⟩,⟨Z2245,Z6668,Z2245,Z2245⟩,⟨Z3425,Z7220,Z3425,Z3425⟩⟩,⟨⟨(R u14 Z654 14),(R (R (R Z4871 u76 76) u107 107) u115 115),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1589,(R (R (R Z5789 u48 48) u107 107) u112 112),Z1589,Z1589⟩,⟨(R u121 Z2541 121),(R Z6794 u4 4),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3620,Z7549,Z3620,Z3620⟩⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R Z5298 u115 115),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1752,(R Z6008 u4 4),Z1752,Z1752⟩,⟨Z2838,(R (R Z6876 u4 4) u104 104),Z2838,Z2838⟩,⟨Z3854,Z7800,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4407 u117 117),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1161 71),(R Z5528 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2052 u38 38) u48 48),Z6380,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R u62 Z3182 62),Z7070,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4718 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5670,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),(R Z6731 u4 4),(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3458,(R Z7302 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5215 u48 48) u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5818 u48 48) u112 112) u115 115),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2607 u118 118),(R Z6812 u4 4),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3689,(R Z7596 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R (R Z967 u84 84) u115 115),(R Z5427 u117 117),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨(R Z1814 u115 115),Z6060,(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u57 Z2940 57),Z6895,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3879,(R Z7844 u104 104),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4023 u48 48) u76 76) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1054,Z5465,Z1054,Z1054⟩,⟨Z1854,Z6160,Z1854,Z1854⟩,⟨(R u121 Z2960 121),Z6939,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4564 u48 48) u112 112),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1229 u84 84),(R (R Z5566 u48 48) u112 112),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2159 u58 58),Z6472,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3257,Z7099,Z3257,Z3257⟩⟩,⟨⟨Z515,(R Z4812 u76 76),Z515,Z515⟩,⟨Z1487,(R Z5701 u115 115),Z1487,Z1487⟩,⟨Z2344,(R Z6753 u4 4),Z2344,Z2344⟩,⟨Z3550,(R Z7469 u104 104),Z3550,Z3550⟩⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u112 112),(R (R Z5251 u48 48) u112 112),(R (R (R Z806 u76 76) u78 78) u112 112),(R (R (R Z806 u76 76) u78 78) u112 112)⟩,⟨(R u1 Z1666 1),(R (R (R Z5849 u48 48) u112 112) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u20 Z2675 20),(R (R Z6842 u4 4) u28 28),(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3754,(R Z7740 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4236 u115 115),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1102 u30 30),Z5487,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u102 Z1899 102),Z6240,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u57 Z3032 57),Z6978,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4614 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5597,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2194,Z6580,Z2194,Z2194⟩,⟨Z3341,Z7148,Z3341,Z3341⟩⟩,⟨⟨Z599,(R (R Z4844 u76 76) u115 115),Z599,Z599⟩,⟨Z1568,(R (R Z5772 u48 48) u112 112),Z1568,Z1568⟩,⟨Z2427,(R Z6777 u4 4),Z2427,Z2427⟩,⟨Z3595,Z7520,Z3595,Z3595⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5280 u107 107) u115 115),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1726,(R Z5970 u4 4),Z1726,Z1726⟩,⟨Z2735,(R Z6860 u4 4),Z2735,Z2735⟩,⟨Z3801,(R Z7766 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4356 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1129,(R Z5512 u107 107),Z1129,Z1129⟩,⟨(R u7 Z1987 7),Z6308,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z3119 u128 128),Z7055,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z387,(R (R (R Z4660 u48 48) u112 112) u117 117),Z387,Z387⟩,⟨Z1377,(R (R (R Z5634 u48 48) u112 112) u117 117),Z1377,Z1377⟩,⟨Z2252,Z6692,Z2252,Z2252⟩,⟨Z3433,(R Z7253 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u14 Z665 14),(R (R (R Z4876 u48 48) u76 76) u112 112),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1594,(R (R (R (R Z5797 u48 48) u107 107) u112 112) u115 115),Z1594,Z1594⟩,⟨Z2572,(R Z6798 u4 4),Z2572,Z2572⟩,⟨Z3637,Z7561,Z3637,Z3637⟩⟩,⟨⟨Z909,(R (R Z5303 u115 115) u117 117),Z909,Z909⟩,⟨(R u102 Z1757 102),(R Z6020 u4 4),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2851,(R Z6881 u4 4),Z2851,Z2851⟩,⟨Z3861,(R Z7810 u104 104),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4442 u48 48) u112 112),Z194,Z194⟩,⟨(R u71 Z1169 71),(R (R Z5544 u48 48) u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z2056 u38 38) u48 48) u56 56),Z6400,(R (R (R Z2056 u38 38) u48 48) u56 56),(R (R (R Z2056 u38 38) u48 48) u56 56)⟩,⟨(R u126 Z3199 126),Z7075,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u26 (R u14 Z446 14) 26),(R Z4774 u76 76),(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5675 u107 107) u115 115),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2304,(R Z6735 u4 4),Z2304,Z2304⟩,⟨Z3503,(R Z7358 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z725 7),Z5220,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1634,(R Z5823 u115 115),Z1634,Z1634⟩,⟨(R Z2612 u118 118),(R Z6816 u4 4),(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3707,Z7616,Z3707,Z3707⟩⟩,⟨⟨(R u20 Z974 20),Z5433,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1818,Z6102,Z1818,Z1818⟩,⟨(R u57 Z2944 57),Z6899,(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4032 u76 76) u115 115),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1075 u117 117),(R Z5469 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1864,Z6172,Z1864,Z1864⟩,⟨(R u121 Z2964 121),Z6946,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4570 u115 115),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R Z5571 u48 48) u112 112),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2164,Z6492,Z2164,Z2164⟩,⟨(R Z3261 u128 128),(R Z7118 u28 28),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z531,(R (R (R Z4819 u48 48) u76 76) u112 112),Z531,Z531⟩,⟨Z1497,(R Z5755 u107 107),Z1497,Z1497⟩,⟨Z2348,(R Z6758 u4 4),Z2348,Z2348⟩,⟨Z3566,(R Z7480 u104 104),Z3566,Z3566⟩⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u112 112),Z5257,(R (R (R Z810 u76 76) u78 78) u112 112),(R (R (R Z810 u76 76) u78 78) u112 112)⟩,⟨(R u65 Z1692 65),(R Z5859 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u20 Z2682 20),(R (R Z6846 u4 4) u28 28),(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3775,(R Z7745 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4322,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1107,(R (R Z5492 u48 48) u112 112),Z1107,Z1107⟩,⟨(R u102 Z1957 102),(R Z6256 u28 28),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z3048 121),(R Z7000 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4627,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1358,(R Z5613 u117 117),Z1358,Z1358⟩,⟨Z2204,Z6596,Z2204,Z2204⟩,⟨Z3382,(R Z7164 u104 104),Z3382,Z3382⟩⟩,⟨⟨Z641,(R (R Z4859 u76 76) u107 107),Z641,Z641⟩,⟨Z1579,Z5777,Z1579,Z1579⟩,⟨(R (R Z2449 u107 107) u112 112),(R (R Z6783 u4 4) u28 28),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3610,(R Z7527 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5285 u48 48) u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1740,(R Z5980 u4 4),Z1740,Z1740⟩,⟨Z2743,(R Z6865 u4 4),Z2743,Z2743⟩,⟨Z3823,Z7772,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4393 u48 48) u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5517 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1995 7),Z6328,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7060,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4670 u48 48) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1386,(R Z5639 u117 117),Z1386,Z1386⟩,⟨Z2262,Z6708,Z2262,Z2262⟩,⟨Z3445,Z7276,Z3445,Z3445⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R (R (R Z4887 u48 48) u76 76) u112 112),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1600,(R (R Z5802 u107 107) u115 115),Z1600,Z1600⟩,⟨(R Z2582 u58 58),(R Z6802 u4 4),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3647,(R Z7588 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R Z915 u90 90),(R Z5309 u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1767,Z6030,Z1767,Z1767⟩,⟨(R u120 Z2911 120),Z6887,(R u120 Z2911 120),(R u120 Z2911 120)⟩,⟨Z3866,(R Z7823 u104 104),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4464,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z5552 u48 48) u107 107) u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2093 57),(R Z6412 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),Z7080,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨(R u26 (R u14 Z457 14) 26),(R Z4778 u76 76),(R u26 (R u14 Z457 14) 26),(R u26 (R u14 Z457 14) 26)⟩,⟨Z1461,Z5685,Z1461,Z1461⟩,⟨Z2316,(R Z6740 u4 4),Z2316,Z2316⟩,⟨Z3512,(R Z7413 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z740 71),Z5227,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1640,(R (R Z5828 u115 115) u117 117),Z1640,Z1640⟩,⟨Z2623,(R Z6822 u4 4),Z2623,Z2623⟩,⟨Z3713,Z7639,Z3713,Z3713⟩⟩,⟨⟨(R (R u20 (R Z994 u4 4) 20) u28 28),(R Z5438 u115 115),(R (R u20 (R Z994 u4 4) 20) u28 28),(R (R u20 (R Z994 u4 4) 20) u28 28)⟩,⟨Z1823,Z6111,Z1823,Z1823⟩,⟨(R (R u57 Z2948 57) u58 58),Z6920,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,(R Z3991 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4196,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1082,(R (R Z5476 u107 107) u115 115),Z1082,Z1082⟩,⟨(R Z1869 u104 104),Z6188,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z3018,Z6953,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z324 71),(R Z4576 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1276 121),(R Z5580 u115 115),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2175,Z6532,Z2175,Z2175⟩,⟨Z3321,(R Z7130 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4830 u76 76),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u126 Z1535 126),Z5762,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2380 126),(R Z6763 u4 4),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3572,Z7495,Z3572,Z3572⟩⟩,⟨⟨(R u1 Z819 1),Z5271,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1700 65),(R Z5868 u115 115),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 Z2704 120),(R (R Z6851 u4 4) u104 104),(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3782,(R Z7751 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4334 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1114,Z5498,Z1114,Z1114⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R Z6276 u104 104),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7037,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4635 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1365 u28 28),(R Z5623 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2212,Z6644,Z2212,Z2212⟩,⟨Z3388,(R Z7178 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z4864 u76 76) u117 117),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1584,(R Z5782 u115 115),Z1584,Z1584⟩,⟨Z2507,(R Z6789 u4 4),Z2507,Z2507⟩,⟨Z3615,(R Z7541 u104 104),Z3615,Z3615⟩⟩,⟨⟨(R u26 Z873 26),(R (R (R Z5293 u48 48) u112 112) u115 115),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1746,(R (R Z5992 u4 4) u28 28),Z1746,Z1746⟩,⟨(R u62 Z2781 62),(R (R Z6869 u4 4) u104 104),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3833,(R Z7787 u104 104),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4400,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1146 7),Z5524,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2019 71),Z6356,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7064,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4692,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1391,Z5652,Z1391,Z1391⟩,⟨(R (R Z2289 u107 107) u112 112),(R Z6715 u4 4),(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3451,Z7295,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z710 7),(R Z4893 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1604,(R (R Z5812 u107 107) u117 117),Z1604,Z1604⟩,⟨Z2589,(R (R Z6808 u4 4) u28 28),Z2589,Z2589⟩,⟨Z3663,(R (R Z7592 u28 28) u104 104),Z3663,Z3663⟩⟩,⟨⟨(R u20 Z926 20),Z5423,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1788,Z6040,Z1788,Z1788⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),(R Z6891 u28 28),(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩,⟨Z3875,Z7830,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4486 u48 48) u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1206 u56 56),(R Z5557 u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 Z2115 121),(R Z6432 u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3231,Z7086,Z3231,Z3231⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4799 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1472 u30 30),(R (R (R Z5689 u48 48) u112 112) u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2322,(R Z6744 u4 4),Z2322,Z2322⟩,⟨Z3524,(R (R Z7448 u28 28) u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z748 71),Z5237,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1649,(R (R (R Z5838 u48 48) u112 112) u115 115),Z1649,Z1649⟩,⟨Z2635,(R Z6832 u4 4),Z2635,Z2635⟩,⟨Z3725,(R Z7693 u28 28),Z3725,Z3725⟩⟩,⟨⟨Z1032,Z5446,Z1032,Z1032⟩,⟨Z1830,Z6116,Z1830,Z1830⟩,⟨(R u121 Z2952 121),(R Z6927 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4003 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35156 ok35156)
