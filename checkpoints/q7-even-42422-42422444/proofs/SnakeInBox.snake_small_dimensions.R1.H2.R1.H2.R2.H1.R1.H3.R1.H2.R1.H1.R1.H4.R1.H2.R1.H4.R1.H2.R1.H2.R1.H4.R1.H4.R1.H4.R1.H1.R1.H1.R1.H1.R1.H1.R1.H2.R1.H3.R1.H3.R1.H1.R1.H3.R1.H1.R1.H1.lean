import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s32924 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1105960) (lf 57349) (lf 57349)) (node (lf 12013838499) (lf 123151745187880) (lf 12013838499) (lf 12013838499)) (node (lf 936859236700815496) (lf 9150639008433912496192) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040943791) (lf 122055723565076) (lf 16040943791) (lf 16040943791))) (node (node (lf 221195) (lf 9328836660) (lf 221195) (lf 221195)) (node (lf 12819243183) (lf 12214517814) (lf 12819243183) (lf 12819243183)) (node (lf 6510223439) (lf 765696607303057434) (lf 6510223439) (lf 6510223439)) (node (lf 1933500) (lf 127555698114586) (lf 1933500) (lf 1933500))) (node (node (lf 12013707411) (lf 1117004866834595916) (lf 12013707411) (lf 12013707411)) (node (lf 136352328261814) (lf 1035927976698888244) (lf 136352328261814) (lf 136352328261814)) (node (lf 123710025195727) (lf 91268592222216) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195179) (lf 891813892429758502) (lf 3195179) (lf 3195179))) (node (node (lf 88521223397525) (lf 9150404801462079504412) (lf 88521223397525) (lf 88521223397525)) (node (lf 869299194305052832) (lf 8633977046484216512566) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 131407277777123) (lf 6494019602851450667020) (lf 131407277777123) (lf 131407277777123)) (node (lf 3375461) (lf 1044949476047454278) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1204363) (lf 119855827861544) (lf 1204363) (lf 1204363)) (node (lf 15302172834) (lf 102260353220648) (lf 15302172834) (lf 15302172834)) (node (lf 8634058124478226456714) (lf 8412724213885960978504) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 974899) (lf 828753600967917590) (lf 974899) (lf 974899))) (node (node (lf 918813498284261508) (lf 981884783653765174) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105564995960976) (lf 109964048269376) (lf 105564995960976) (lf 105564995960976)) (node (lf 1728595) (lf 114361558327376) (lf 1728595) (lf 1728595)) (node (lf 3449251) (lf 7453250305681208459296) (lf 3449251) (lf 3449251))) (node (node (lf 1237015) (lf 1053965467167572064) (lf 1237015) (lf 1237015)) (node (lf 855787295844155546) (lf 1116998268757737524) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 123709957996704) (lf 127555697967112) (lf 123709957996704) (lf 123709957996704)) (node (lf 3391803) (lf 15570649130) (lf 3391803) (lf 3391803))) (node (node (lf 2214846487) (lf 8043681221830785957916) (lf 2214846487) (lf 2214846487)) (node (lf 15235375299) (lf 9150566945342316298294) (lf 15235375299) (lf 15235375299)) (node (lf 136904835916005) (lf 108861046964236) (lf 136904835916005) (lf 136904835916005)) (lf 3457393))) (node (node (node (lf 9463472261) (lf 13422362631) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981061849222) (lf 112155958018088) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912724082829) (lf 9150593979034708475980) (lf 114912724082829) (lf 114912724082829)) (node (lf 958517) (lf 107762206408726) (lf 958517) (lf 958517))) (node (node (lf 1433735) (lf 1035930177937129530) (lf 1433735) (lf 1433735)) (node (lf 1387172460461703188) (lf 13690912844) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 52232641372183) (lf 5534689829625983565832) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293455) (lf 122056528871456) (lf 3293455) (lf 3293455))) (node (node (lf 153933775552520) (lf 1026906483658653724) (lf 153933775552520) (lf 153933775552520)) (node (lf 12953575611) (lf 126450683002932) (lf 12953575611) (lf 12953575611)) (node (lf 15504007363) (lf 7305577262904345001996) (lf 15504007363) (lf 15504007363)) (node (lf 3342661) (lf 909831590682116158) (lf 3342661) (lf 3342661))) (node (node (lf 14966841503) (lf 8265123215508996046876) (lf 14966841503) (lf 14966841503)) (node (lf 15369609413) (lf 8412616119798322495546) (lf 15369609413) (lf 15369609413)) (node (lf 109412288167125515646877738) (lf 7231817312605183361044) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3187075))) (node (node (node (lf 1237127) (lf 15301640203) (lf 1237127) (lf 1237127)) (node (lf 129205167022243) (lf 1053967664244621352) (lf 129205167022243) (lf 129205167022243)) (node (lf 6375989323) (lf 8486529217773582450784) (lf 6375989323) (lf 6375989323)) (node (lf 206716307161204) (lf 87971265249306) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 9731940489) (lf 1026930672914726919) (lf 9731940489) (lf 9731940489)) (node (lf 135802102669479) (lf 136354072559706) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245001371) (lf 6051252706886319079432) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178785) (lf 12349374500) (lf 3178785) (lf 3178785))) (node (node (lf 6862900449933387776138) (lf 136349911810076) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 175926223028272) (lf 8043618185729653817398) (lf 175926223028272) (lf 175926223028272)) (node (lf 130307766132933) (lf 84671790792716) (lf 130307766132933) (lf 130307766132933)) (node (lf 3539287) (lf 14899675230) (lf 3539287) (lf 3539287))) (node (node (lf 123708011454609) (lf 13422362664) (lf 123708011454609) (lf 123708011454609)) (node (lf 1035941177416278150) (lf 8265042170506912530496) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 893035) (lf 90169885884436) (lf 893035) (lf 893035)) (lf 10470121500)))) (node (node (node (node (lf 286739) (lf 9328558120) (lf 286739) (lf 286739)) (node (lf 15235080355) (lf 837769590141796392) (lf 15235080355) (lf 15235080355)) (node (lf 1044949476249731208) (lf 8412634141893413404744) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7449747505) (lf 6272586621870053474326) (lf 7449747505) (lf 7449747505))) (node (node (lf 1269899) (lf 126452897726516) (lf 1269899) (lf 1269899)) (node (lf 16040452267) (lf 126456051843126) (lf 16040452267) (lf 16040452267)) (node (lf 114912858317001) (lf 936836691678330912) (lf 114912858317001) (lf 114912858317001)) (node (lf 16040845503) (lf 111061009776666) (lf 16040845503) (lf 16040845503))) (node (node (lf 14161207443) (lf 126452897726550) (lf 14161207443) (lf 14161207443)) (node (lf 11585104751532957909034) (lf 981886979388424244) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14967070927) (lf 1044928581165465608) (lf 14967070927) (lf 14967070927)) (node (lf 3260721) (lf 108862791794726) (lf 3260721) (lf 3260721))) (node (node (lf 103914386186389) (lf 8043618171436002656284) (lf 103914386186389) (lf 103914386186389)) (node (lf 4765294659) (lf 8265060179407863906358) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777095) (lf 7674611223571009454092) (lf 131407277777095) (lf 131407277777095)) (node (lf 3539301) (lf 114362765934666) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1597587) (lf 126452897726504) (lf 1597587) (lf 1597587)) (node (lf 15302172804) (lf 900825483422728232) (lf 15302172804) (lf 15302172804)) (node (lf 44535388921925) (lf 9150611991234194735176) (lf 44535388921925) (lf 44535388921925)) (node (lf 811059) (lf 7453250300183650320406) (lf 811059) (lf 811059))) (node (node (lf 385041) (lf 1035927978913873974) (lf 385041) (lf 385041)) (node (lf 3959857203) (lf 123158187999296) (lf 3959857203) (lf 3959857203)) (node (lf 1728707) (lf 936857581996605510) (lf 1728707) (lf 1728707)) (node (lf 3178761) (lf 891813892027105312) (lf 3178761) (lf 3178761))) (node (node (lf 5838921751) (lf 1117018060974129252) (lf 5838921751) (lf 5838921751)) (node (lf 12685107357) (lf 1008916274136809524) (lf 12685107357) (lf 12685107357)) (node (lf 1859683) (lf 108860778528776) (lf 1859683) (lf 1859683)) (node (lf 3277119) (lf 127555698294832) (lf 3277119) (lf 3277119))) (node (node (lf 4228112407) (lf 8633977032190565351452) (lf 4228112407) (lf 4228112407)) (node (lf 55530505150531) (lf 8486529194683838267446) (lf 55530505150531) (lf 55530505150531)) (node (lf 1117020816129425608) (lf 15570403340) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3359091))) (node (node (node (lf 10000375941) (lf 13690830859) (lf 10000375941) (lf 10000375941)) (node (lf 22542605918217) (lf 1035940071326973992) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306155323589) (lf 1117015860944044118) (lf 130306155323589) (lf 130306155323589)) (node (lf 8121147447) (lf 114359276273686) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695919) (lf 900825487919087680) (lf 1695919) (lf 1695919)) (node (lf 34638307581975) (lf 128656551526476) (lf 34638307581975) (lf 34638307581975)) (node (lf 12618104419007622332438) (lf 828743704423596040) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3408153) (lf 7305658340891777351716) (lf 3408153) (lf 3408153))) (node (node (lf 50031738724379) (lf 10469408796) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953575599) (lf 1026940568519524404) (lf 12953575599) (lf 12953575599)) (node (lf 8634112179769926238370) (lf 7305586270103599759372) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3260743) (lf 909834889216999492) (lf 3260743) (lf 3260743))) (node (node (lf 4362346525) (lf 9150566931048665137180) (lf 4362346525) (lf 4362346525)) (node (lf 8412634141899923931268) (lf 8265060181606887161914) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130307900334283) (lf 84672327663636) (lf 130307900334283) (lf 130307900334283)) (lf 3416479))) (node (node (node (lf 2751537157) (lf 16644104312) (lf 2751537157) (lf 2751537157)) (node (lf 1053944578863022218) (lf 13422362676) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7449862223) (lf 9150639026026098540640) (lf 7449862223) (lf 7449862223)) (node (lf 16712122600) (lf 7453232287984164061210) (lf 16712122600) (lf 16712122600))) (node (node (lf 10805715081) (lf 1117002666804314119) (lf 10805715081) (lf 10805715081)) (node (lf 135802505322647) (lf 136354475212896) (lf 135802505322647) (lf 135802505322647)) (node (lf 122060489179290) (lf 87970057289736) (lf 122060489179290) (lf 122060489179290)) (node (lf 3178789) (lf 108862657576996) (lf 3178789) (lf 3178789))) (node (node (lf 1286173) (lf 85767678754844) (lf 1286173) (lf 1286173)) (node (lf 106115691421881) (lf 9150422830154240180278) (lf 106115691421881) (lf 106115691421881)) (node (lf 1062977070778040516) (lf 6125039685380314759180) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3473755) (lf 130857454469230) (lf 3473755) (lf 3473755))) (node (node (lf 8265006124671624773776) (lf 15033172008) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 40136939708425) (lf 8265060184905422045248) (lf 40136939708425) (lf 40136939708425)) (node (lf 893005) (lf 7453250299084138692628) (lf 893005) (lf 893005)) (lf 837755301658050588)))) (node (node (node (node (lf 1138821) (lf 105562176487464) (lf 1138821) (lf 1138821)) (node (lf 1351717) (lf 1008906378532012072) (lf 1351717) (lf 1351717)) (node (lf 129206509478091) (lf 1026930672914841672) (lf 129206509478091) (lf 129206509478091)) (node (lf 1657385143260282928) (lf 84672461881366) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 9887580933094851559428) (lf 837769595309211702) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1450033) (lf 109963645616186) (lf 1450033) (lf 1450033)) (node (lf 114912724066449) (lf 11006861348) (lf 114912724066449) (lf 114912724066449)) (node (lf 15973728446) (lf 6493992592248802672672) (lf 15973728446) (lf 15973728446))) (node (node (lf 1220629) (lf 1008926172627337306) (lf 1220629) (lf 1220629)) (node (lf 103916399648939) (lf 1116994970222805044) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332689952801) (lf 7674638242969750470664) (lf 53332689952801) (lf 53332689952801)) (node (lf 3424565) (lf 122056931524646) (lf 3424565) (lf 3424565))) (node (node (lf 103914654638221) (lf 864776896133988380) (lf 103914654638221) (lf 103914654638221)) (node (lf 13356277955) (lf 1008906378532274230) (lf 13356277955) (lf 13356277955)) (node (lf 135805726941351) (lf 96766418878476) (lf 135805726941351) (lf 135805726941351)) (node (lf 3359083) (lf 15570960464) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1409359877) (lf 1138740) (lf 1409359877) (lf 1409359877)) (node (lf 88858040197222780681601030) (lf 918844280247222312) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 42336231399437) (lf 1117004865827684428) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023635) (lf 855785094336987158) (lf 2023635) (lf 2023635))) (node (node (lf 1187975) (lf 900822189115768890) (lf 1187975) (lf 1187975)) (node (lf 12550856883) (lf 112163608428616) (lf 12550856883) (lf 12550856883)) (node (lf 14161584277) (lf 13959651408) (lf 14161584277) (lf 14161584277)) (node (lf 3195149) (lf 104464342564896) (lf 3195149) (lf 3195149))) (node (node (lf 100065692762246) (lf 819740897712603164) (lf 100065692762246) (lf 100065692762246)) (node (lf 35738356244535) (lf 981896874993221684) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181492323) (lf 114358336749576) (lf 7181492323) (lf 7181492323)) (node (lf 3408193) (lf 107763951239216) (lf 3408193) (lf 3408193))) (node (node (lf 10805829783) (lf 8265060165114212745244) (lf 10805829783) (lf 10805829783)) (node (lf 125907571876035) (lf 9150639002936354357302) (lf 125907571876035) (lf 125907571876035)) (node (lf 136355080093896) (lf 6124994653782087483412) (lf 136355080093896) (lf 136355080093896)) (lf 3252619))) (node (node (node (lf 13221666949) (lf 1138774) (lf 13221666949) (lf 13221666949)) (node (lf 1333088032240467976) (lf 125351037157416) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1062963875027697860) (lf 1117019159478976598) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2040055) (lf 6051252716781923729434) (lf 2040055) (lf 2040055))) (node (node (lf 2214731789) (lf 1008911878707740736) (lf 2214731789) (lf 2214731789)) (node (lf 11437512780695877238806) (lf 15301640278) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 50033349713947) (lf 828744803935240200) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244315) (lf 1044926384021225508) (lf 3244315) (lf 3244315))) (node (node (lf 87421711769747) (lf 109961632350236) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819325111) (lf 1035951066443415604) (lf 12819325111) (lf 12819325111)) (node (lf 13134604257418382426148) (lf 6125012663782550487052) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3391821) (lf 936857586492899398) (lf 3391821) (lf 3391821))) (node (node (lf 6510092321) (lf 9150593952646429409308) (lf 6510092321) (lf 6510092321)) (node (lf 56630151028807) (lf 8412697184591615311930) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407411765419) (lf 828750302298767380) (lf 131407411765419) (lf 131407411765419)) (lf 3539325))) (node (node (node (lf 79791760605864921497911300) (lf 100064886702132) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288719399) (lf 15033172020) (lf 3288719399) (lf 3288719399)) (node (lf 16040730831) (lf 693631316683603980) (lf 16040730831) (lf 16040730831)) (node (lf 1007723) (lf 7305676349792728727578) (lf 1007723) (lf 1007723))) (node (node (lf 14027071633) (lf 112159246434380) (lf 14027071633) (lf 14027071633)) (node (lf 9076626847213796245654) (lf 136354877866086) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241869853) (lf 7305649318299359805448) (lf 6241869853) (lf 6241869853)) (node (lf 3162407) (lf 1044949473765752868) (lf 3162407) (lf 3162407))) (node (node (lf 15944730714125) (lf 1035913683047710748) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691389089) (lf 8043645207327418089526) (lf 106115691389089) (lf 106115691389089)) (node (lf 1062977070777794724) (lf 7674566187574735667212) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3375457) (lf 108864805060676) (lf 3375457) (lf 3375457))) (node (node (lf 2617548835) (lf 16643981352) (lf 2617548835) (lf 2617548835)) (node (lf 114912455614661) (lf 8265123235300205346880) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676941) (lf 12349243412) (lf 15906676941) (lf 15906676941)) (lf 918820095219302428)))) (node (node (node (node (lf 1138823) (lf 112159246352424) (lf 1138823) (lf 1138823)) (node (lf 55528894275589) (lf 1116992771199516712) (lf 55528894275589) (lf 55528894275589)) (node (lf 129207314800843) (lf 8412697192288196706376) (lf 129207314800843) (lf 129207314800843)) (node (lf 958547) (lf 1044923084546768918) (lf 958547) (lf 958547))) (node (node (lf 112710479126669) (lf 900819990360948790) (lf 112710479126669) (lf 112710479126669)) (node (lf 105564995960976) (lf 125356808634426) (lf 105564995960976) (lf 105564995960976)) (node (lf 941365585509941392) (lf 101166881873968) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3227907) (lf 828753601639006240) (lf 3227907) (lf 3227907))) (node (node (lf 3556941829) (lf 1053962166686400523) (lf 3556941829) (lf 3556941829)) (node (lf 105015911211163) (lf 981890277923356724) (lf 105015911211163) (lf 105015911211163)) (node (lf 1585320401457250336) (lf 882806691161735176) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3359031) (lf 107763548586026) (lf 3359031) (lf 3359031))) (node (node (lf 846764701413228684) (lf 8486367050803601473564) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 13624729795) (lf 1116992771199778870) (lf 13624729795) (lf 13624729795)) (node (lf 8781695141208057757862) (lf 12349177868) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3285391))) (node (node (node (lf 2483134469) (lf 12483354682) (lf 2483134469) (lf 2483134469)) (node (lf 127005875298467) (lf 1026930672914726952) (lf 127005875298467) (lf 127005875298467)) (node (lf 100344827939107644646129676) (lf 8634058123372137234508) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1728691) (lf 127555698081814) (lf 1728691) (lf 1728691))) (node (node (lf 1302667) (lf 102263910219834) (lf 1302667) (lf 1302667)) (node (lf 12550824083) (lf 125357748158536) (lf 12550824083) (lf 12550824083)) (node (lf 14094467220) (lf 5903588682303826657288) (lf 14094467220) (lf 14094467220)) (node (lf 3326221) (lf 7674755349754201849888) (lf 3326221) (lf 3326221))) (node (node (lf 1543675913) (lf 918820090991149084) (lf 1543675913) (lf 1543675913)) (node (lf 11732412989545260630046) (lf 1117004865827602484) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15772459235) (lf 8781650052977196253192) (lf 15772459235) (lf 15772459235)) (node (lf 3522881) (lf 114361021104176) (lf 3522881) (lf 3522881))) (node (node (lf 12819095707) (lf 9150503880653881835548) (lf 12819095707) (lf 12819095707)) (node (lf 13758963909) (lf 7527172404258653405242) (lf 13758963909) (lf 13758963909)) (node (lf 58830516477995) (lf 7010438369321756573716) (lf 58830516477995) (lf 58830516477995)) (lf 3449251))) (node (node (node (lf 188423) (lf 15033491552) (lf 188423) (lf 188423)) (node (lf 10994520702000933650442) (lf 1053962166686400552) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1062963875027648652) (lf 9150593986731289870426) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2023607) (lf 7231844337501482516506) (lf 2023607) (lf 2023607))) (node (node (lf 5435957257) (lf 1053947873035026443) (lf 5435957257) (lf 5435957257)) (node (lf 105015777091751) (lf 123159932829786) (lf 105015777091751) (lf 105015777091751)) (node (lf 104576584816600607743361050) (lf 5903651732698609958920) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3440925) (lf 7674638258362913259556) (lf 3440925) (lf 3440925))) (node (node (lf 120407060603027) (lf 123155772080156) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819292319) (lf 1117018059967332404) (lf 12819292319) (lf 12819292319)) (node (lf 128108474425541) (lf 7231817308207136849932) (lf 128108474425541) (lf 128108474425541)) (node (lf 3539277) (lf 13557497930) (lf 3539277) (lf 3539277))) (node (node (lf 123708011454623) (lf 426024) (lf 123708011454623) (lf 123708011454623)) (node (lf 127007486189767) (lf 8634103149472806371386) (lf 127007486189767) (lf 127007486189767)) (node (lf 1071986469458493610) (lf 87970862596116) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 85764591550475))) (node (node (node (lf 109960357789828) (lf 109960223064116) (lf 109960357789828) (lf 109960357789828)) (node (lf 4228243495) (lf 16643981364) (lf 4228243495) (lf 4228243495)) (node (lf 14966972615) (lf 936831194120192022) (lf 14966972615) (lf 14966972615)) (node (lf 1007709) (lf 1044928582373425178) (lf 1007709) (lf 1007709))) (node (node (lf 1543675923) (lf 1008918475777507404) (lf 1543675923) (lf 1543675923)) (node (lf 12886417590) (lf 100061329932340) (lf 12886417590) (lf 12886417590)) (node (lf 1826911) (lf 1044925282630533128) (lf 1826911) (lf 1826911)) (node (lf 3408169) (lf 7305703377987562766374) (lf 3408169) (lf 3408169))) (node (node (lf 10478164982626875818004) (lf 819740899860201500) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 106115557105825) (lf 8043681236124437119030) (lf 106115557105825) (lf 106115557105825)) (node (lf 61029808136231) (lf 1044925282898968588) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490145) (lf 15570862148) (lf 3490145) (lf 3490145))) (node (node (lf 3422871587) (lf 109955995041832) (lf 3422871587) (lf 3422871587)) (node (lf 128107132035269) (lf 9150566950839874437184) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943847) (lf 7674737328758622568468) (lf 16040943847) (lf 16040943847)) (lf 1026906486276390940))))) (node (node (node (node (node (lf 155653) (lf 327691) (lf 155653) (lf 155653)) (node (lf 15235063971) (lf 125351036878888) (lf 15235063971) (lf 15235063971)) (node (lf 8560226109437932765320) (lf 918844280918343752) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911055) (lf 15570468884) (lf 16040911055) (lf 16040911055))) (node (node (lf 352267) (lf 119856096297012) (lf 352267) (lf 352267)) (node (lf 16040468655) (lf 119858981978166) (lf 16040468655) (lf 16040468655)) (node (lf 5436448841) (lf 909811795379175450) (lf 5436448841) (lf 5436448841)) (node (lf 16577847519) (lf 7453340374375221149722) (lf 16577847519) (lf 16577847519))) (node (node (lf 14161191059) (lf 119855827861590) (lf 14161191059) (lf 14161191059)) (node (lf 16644571321) (lf 1053942375476805684) (lf 16644571321) (lf 16644571321)) (node (lf 15101321435) (lf 1044926382142177288) (lf 15101321435) (lf 15101321435)) (node (lf 3309867) (lf 12349390886) (lf 3309867) (lf 3309867))) (node (node (lf 88521223397517) (lf 7084387479601361141788) (lf 88521223397517) (lf 88521223397517)) (node (lf 869299194036617376) (lf 9150485880549023481910) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 128108608643271) (lf 828755799320117260) (lf 128108608643271) (lf 128108608643271)) (node (lf 3391845) (lf 122059079008326) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1335435) (lf 119852807553035) (lf 1335435) (lf 1335435)) (node (lf 125355399856260) (lf 981886979388424232) (lf 125355399856260) (lf 125355399856260)) (node (lf 8634058123378647646346) (lf 8486511190180933402696) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1007715) (lf 7305658333195195957270) (lf 1007715) (lf 1007715))) (node (node (lf 918820095555379338) (lf 1008906381149601846) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 12886352016) (lf 112163071557696) (lf 12886352016) (lf 12886352016)) (node (lf 6107619411) (lf 1507451) (lf 6107619411) (lf 6107619411)) (node (lf 3482023) (lf 93469226123296) (lf 3482023) (lf 3482023))) (node (node (lf 3691175955) (lf 1117015861950873696) (lf 3691175955) (lf 3691175955)) (node (lf 846779546229620890) (lf 918844280247222324) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15101313184) (lf 104462731952136) (lf 15101313184) (lf 15101313184)) (node (lf 3440955) (lf 909828291610361904) (lf 3440955) (lf 3440955))) (node (node (lf 4228128799) (lf 8265042150715703230492) (lf 4228128799) (lf 4228128799)) (node (lf 8338874188302428700867) (lf 8412724203990356328502) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108608659657) (lf 111060070252556) (lf 128108608659657) (lf 128108608659657)) (lf 3482023))) (node (node (node (lf 10000343173) (lf 13422878792) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981531652230) (lf 981896874993221672) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 130305886871749) (lf 8634103159368411021388) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023543) (lf 7674737329858134196246) (lf 2023543) (lf 2023543))) (node (node (lf 1695879) (lf 1053944576715079738) (lf 1695879) (lf 1695879)) (node (lf 11363716796102272647188) (lf 119860458373196) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 65426780905495) (lf 5682263782215928414216) (lf 65426780905495) (lf 65426780905495)) (node (lf 3326223) (lf 15570567200) (lf 3326223) (lf 3326223))) (node (node (lf 153933775536136) (lf 1035913683047612444) (lf 153933775536136) (lf 153933775536136)) (node (lf 106115691372719) (lf 128649974693940) (lf 106115691372719) (lf 106115691372719)) (node (lf 15504007331) (lf 81373255860236) (lf 15504007331) (lf 15504007331)) (node (lf 3162439) (lf 12752191550) (lf 3162439) (lf 3162439))) (node (node (lf 1318945) (lf 8412697168098940895260) (lf 1318945) (lf 1318945)) (node (lf 13758931077) (lf 8633977048683239768122) (lf 13758931077) (lf 13758931077)) (node (lf 131407546245347) (lf 7305604288900155785236) (lf 131407546245347) (lf 131407546245347)) (lf 3219847))) (node (node (node (lf 1368199) (lf 15435874315) (lf 1368199) (lf 1368199)) (node (lf 837765199679471754) (lf 12214255668) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7449731147) (lf 8634103170363527299168) (lf 7449731147) (lf 7449731147)) (node (lf 206716307161204) (lf 7453223280784909303834) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10805715085) (lf 1026930672914726923) (lf 10805715085) (lf 10805715085)) (node (lf 135802102669463) (lf 125359358771296) (lf 135802102669463) (lf 135802102669463)) (node (lf 120410684874907) (lf 6125039683181291503624) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211553) (lf 127555698196516) (lf 3211553) (lf 3211553))) (node (node (lf 8043492070650799079562) (lf 864776894657495068) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 175926223028256) (lf 8264979114614571089974) (lf 175926223028256) (lf 175926223028256)) (node (lf 130307766132901) (lf 1044919785340747788) (lf 130307766132901) (lf 130307766132901)) (node (lf 3359067) (lf 1900728) (lf 3359067) (lf 3359067))) (node (node (lf 864779649745649808) (lf 13690830888) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1035941177349128326) (lf 8412616123096857378880) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315742821) (lf 7674593213570546450452) (lf 7315742821) (lf 7315742821)) (lf 85771235524636)))) (node (node (node (node (lf 548899) (lf 100064618266664) (lf 548899) (lf 548899)) (node (lf 12013887651) (lf 900819985864507432) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 9150503904843137646664) (lf 1663051) (lf 1663051)) (node (lf 7315529777) (lf 828747003898052630) (lf 7315529777) (lf 7315529777))) (node (node (lf 1400971) (lf 126453166161972) (lf 1400971) (lf 1400971)) (node (lf 12819226791) (lf 128655075131446) (lf 12819226791) (lf 12819226791)) (node (lf 123709085573325) (lf 10738376736) (lf 123709085573325) (lf 123709085573325)) (node (lf 16510730462) (lf 8781559990880253329434) (lf 16510730462) (lf 16510730462))) (node (node (lf 12013756563) (lf 128651921014870) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957909018) (lf 1008908577555300404) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14967070879) (lf 828759097586614280) (lf 14967070879) (lf 14967070879)) (node (lf 3309873) (lf 111061815083046) (lf 3309873) (lf 3309873))) (node (node (lf 103914386186381) (lf 8412553052910864777244) (lf 103914386186381) (lf 103914386186381)) (node (lf 5033746499) (lf 8412634131997808754742) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777063) (lf 8781415867995595816972) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359079) (lf 122059347443786) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1597603) (lf 136348502523944) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 105558888153128) (lf 1368103) (lf 1368103)) (node (lf 51132727140427) (lf 981896874993303628) (lf 51132727140427) (lf 51132727140427)) (node (lf 679987) (lf 93468555034646) (lf 679987) (lf 679987))) (node (node (lf 385055) (lf 1053942377423388726) (lf 385055) (lf 385055)) (node (lf 3557187619) (lf 125357211287616) (lf 3557187619) (lf 3557187619)) (node (lf 1728659) (lf 13288562758) (lf 1728659) (lf 1728659)) (node (lf 3211529) (lf 909828290536620064) (lf 3211529) (lf 3211529))) (node (node (lf 84023517546408279781031942) (lf 1117019160485757030) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953559197) (lf 1026930672914726964) (lf 12953559197) (lf 12953559197)) (node (lf 6913040483) (lf 8191246156226359771144) (lf 6913040483) (lf 6913040483)) (node (lf 3309887) (lf 1071957878195994672) (lf 3309887) (lf 3309887))) (node (node (lf 6375596055) (lf 9150485866255372320796) (lf 6375596055) (lf 6375596055)) (node (lf 11953832472922519257092) (lf 9150611981338590085174) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 136355080093924) (lf 130851279847436) (lf 136355080093924) (lf 136355080093924)) (lf 3391859))) (node (node (node (lf 11074117765) (lf 13691347020) (lf 11074117765) (lf 11074117765)) (node (lf 26940786663433) (lf 1053954470104891432) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912724033677) (lf 1053967664244621398) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986798679) (lf 122055857782806) (lf 7986798679) (lf 7986798679))) (node (node (lf 7600842271574581133446) (lf 918839886160166976) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11437260579116744491030) (lf 136353133035596) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 103367511432038389123694614) (lf 81372987424776) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3490073) (lf 7674593222366639472676) (lf 3490073) (lf 3490073))) (node (node (lf 85231410240267290920763402) (lf 100066027552796) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953575583) (lf 1053962166686400564) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 7453160222693544607756) (lf 1876069) (lf 1876069)) (node (lf 3293511) (lf 936856486981271620) (lf 3293511) (lf 3293511))) (node (node (lf 6509830173) (lf 8412724189696705167388) (lf 6509830173) (lf 6509830173)) (node (lf 47833655337027) (lf 8412634134196832010298) (lf 47833655337027) (lf 47833655337027)) (node (lf 130307900137643) (lf 6051252713483388846100) (lf 130307900137643) (lf 130307900137643)) (lf 3441021))) (node (node (node (lf 4899020805) (lf 16643981323) (lf 4899020805) (lf 4899020805)) (node (lf 8633913991695749628042) (lf 13690830900) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14027448523) (lf 9150639028225121796196) (lf 14027448523) (lf 14027448523)) (node (lf 136905708339384) (lf 6494019610548032061466) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 11879456905) (lf 1117002667811340360) (lf 11879456905) (lf 11879456905)) (node (lf 7010591510958326464662) (lf 126459138850916) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120410617757850) (lf 1044923083607244808) (lf 120410617757850) (lf 120410617757850)) (node (lf 3195173) (lf 1044943976207532068) (lf 3195173) (lf 3195173))) (node (node (lf 18143888236565) (lf 981870486713958428) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691421873) (lf 7379562420672666271798) (lf 106115691421873) (lf 106115691421873)) (node (lf 1062977070778040484) (lf 6272613637970259607564) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3490139) (lf 108864402407486) (lf 3490139) (lf 3490139))) (node (node (lf 1008911880453079184) (lf 15301640232) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 44535120453641) (lf 8412634137495366893632) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315693645) (lf 93468420816916) (lf 7315693645) (lf 7315693645)) (lf 837755301926486044)))) (node (node (node (node (lf 1204357) (lf 105557411561483) (lf 1204357) (lf 1204357)) (node (lf 55528894275619) (lf 1026920777309929512) (lf 55528894275619) (lf 55528894275619)) (node (lf 120410282221763) (lf 1035937872303800392) (lf 120410282221763) (lf 120410282221763)) (node (lf 202317522141232) (lf 828750302432985110) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 81000833945388945089052676) (lf 837769595577647158) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4362477609) (lf 112162668904506) (lf 4362477609) (lf 4362477609)) (node (lf 123709085556881) (lf 127554355683364) (lf 123709085556881) (lf 123709085556881)) (node (lf 135255903944894) (lf 90170691190816) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 3556941843) (lf 1026940568519524363) (lf 3556941843) (lf 3556941843)) (node (lf 103916399583387) (lf 900825483422728244) (lf 103916399583387) (lf 103916399583387)) (node (lf 1585320401457348688) (lf 96766150443016) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3473717) (lf 15570616358) (lf 3473717) (lf 3473717))) (node (node (lf 103914386137229) (lf 8043645193033766928412) (lf 103914386137229) (lf 103914386137229)) (node (lf 13624713411) (lf 1026920777310191670) (lf 13624713411) (lf 13624713411)) (node (lf 131407143297191) (lf 882806691430170636) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391851) (lf 1071984268622544976) (lf 3391851) (lf 3391851)))) (node (node (node (lf 2483101701) (lf 12214919222) (lf 2483101701) (lf 2483101701)) (node (lf 88859811084653856798556166) (lf 109956934729768) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388872717) (lf 8265123241897275113548) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023603) (lf 891813891356016662) (lf 2023603) (lf 2023603))) (node (node (lf 1302673) (lf 900822189384204346) (lf 1302673) (lf 1302673)) (node (lf 12282388643) (lf 13422477384) (lf 12282388643) (lf 12282388643)) (node (lf 1720516) (lf 1900667) (lf 1720516) (lf 1720516)) (node (lf 3244301) (lf 1044939577892519968) (lf 3244301) (lf 3244301))) (node (node (lf 100066162565254) (lf 837755296490520604) (lf 100066162565254) (lf 100066162565254)) (node (lf 96111964126363120197550110) (lf 1008918473160097844) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7181459523) (lf 122054918258696) (lf 7181459523) (lf 7181459523)) (node (lf 3440961) (lf 7674737344151785357360) (lf 3440961) (lf 3440961))) (node (node (lf 12819112095) (lf 8412634117704157593628) (lf 12819112095) (lf 12819112095)) (node (lf 13758931139) (lf 7379562422871689527354) (lf 13758931139) (lf 13758931139)) (node (lf 136355080077512) (lf 6272568606372032331796) (lf 136355080077512) (lf 136355080077512)) (lf 3375481))) (node (node (node (lf 13221798021) (lf 14630838362) (lf 13221798021) (lf 13221798021)) (node (lf 1333091880732508168) (lf 136347495612456) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 936861435992506508) (lf 1117021358502264918) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16712130791) (lf 6125039693076896153626) (lf 16712130791) (lf 16712130791))) (node (node (lf 3288473613) (lf 1026926277217255488) (lf 3288473613) (lf 3288473613)) (node (lf 11437512784544503480342) (lf 15435874390) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 104576584825608357357961290) (lf 7305586267904576503816) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3277083) (lf 7453250307880231714852) (lf 3277083) (lf 3277083))) (node (node (lf 102815008792731) (lf 112160655638556) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325103) (lf 1053965465221333044) (lf 12819325103) (lf 12819325103)) (node (lf 13134604253569890156580) (lf 6272586616372495335436) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3440973) (lf 13289062470) (lf 3440973) (lf 3440973))) (node (node (lf 87046201075363972919820304) (lf 8486529180390187106332) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 56630687899719) (lf 8634058113476532584506) (lf 56630687899719) (lf 56630687899719)) (node (lf 129207851638955) (lf 7231844334202947633172) (lf 129207851638955) (lf 129207851638955)) (lf 3383707))) (node (node (node (lf 79174032212100) (lf 102263641554996) (lf 79174032212100) (lf 79174032212100)) (node (lf 4228259887) (lf 15301640244) (lf 4228259887) (lf 4228259887)) (node (lf 13893198023) (lf 909804098797781004) (lf 13893198023) (lf 13893198023)) (node (lf 1007707) (lf 7453250302382673575962) (lf 1007707) (lf 1007707))) (node (node (lf 14027202705) (lf 981896878013235276) (lf 14027202705) (lf 14027202705)) (node (lf 9076653869361651826838) (lf 136355146301546) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321741) (lf 7453223270889304653832) (lf 6510321741) (lf 6510321741)) (node (lf 3211559) (lf 122056797306916) (lf 3211559) (lf 3211559))) (node (node (lf 18143888187405) (lf 1116978477548339228) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691323553) (lf 8633941017687197483062) (lf 106115691323553) (lf 106115691323553)) (node (lf 1892455) (lf 87970325725196) (lf 1892455) (lf 1892455)) (node (lf 3408225) (lf 111063828348996) (lf 3408225) (lf 3408225))) (node (node (lf 2885984291) (lf 100059182432296) (lf 2885984291) (lf 2885984291)) (node (lf 128106595147973) (lf 8412697187890150195264) (lf 128106595147973) (lf 128106595147973)) (node (lf 130307833233612) (lf 127555698065428) (lf 130307833233612) (lf 130307833233612)) (lf 85770967367708)))) (node (node (node (node (lf 1204359) (lf 112155286634507) (lf 1204359) (lf 1204359)) (node (lf 10773132748219717271556) (lf 864793387331960872) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 129207314768067) (lf 8486484168583169130568) (lf 129207314768067) (lf 129207314768067)) (node (lf 1007735) (lf 6125057705276382412822) (lf 1007735) (lf 1007735))) (node (node (lf 112710479093893) (lf 918834388602028086) (lf 112710479093893) (lf 112710479093893)) (node (lf 12886352046) (lf 126456320278586) (lf 12886352046) (lf 12886352046)) (node (lf 1008921229322190992) (lf 101166881923120) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3293443) (lf 91270202834976) (lf 3293443) (lf 3293443))) (node (node (lf 10537312403) (lf 1117012563415990362) (lf 10537312403) (lf 10537312403)) (node (lf 102816351084699) (lf 1008911876090232884) (lf 102816351084699) (lf 102816351084699)) (node (lf 1585320401323032608) (lf 891813890416492552) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3408183) (lf 108863060230186) (lf 3408183) (lf 3408183))) (node (node (lf 846763051944411276) (lf 8633941003393546321948) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 14161600707) (lf 8265123229802647207990) (lf 14161600707) (lf 14161600707)) (node (lf 9076843046387410583718) (lf 127555697999884) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3375473))) (node (node (node (lf 4630618117) (lf 12482723851) (lf 4630618117) (lf 4630618117)) (node (lf 127005875364007) (lf 1035937872303685672) (lf 127005875364007) (lf 127005875364007)) (node (lf 100344827939109294114897932) (lf 9150566957436944203852) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 135255098540210) (lf 1071957876451164182) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1433739) (lf 981886982408585274) (lf 1433739) (lf 1433739)) (node (lf 837769598262853778) (lf 126457259802696) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1605780) (lf 6272523563778688778248) (lf 1605780) (lf 1605780)) (node (lf 3162383) (lf 111061412429856) (lf 3162383) (lf 3162383))) (node (node (lf 2214780937) (lf 85767678656540) (lf 2214780937) (lf 2214780937)) (node (lf 106115691405495) (lf 119852807929908) (lf 106115691405495) (lf 106115691405495)) (node (lf 15369789635) (lf 5534689831825006821388) (lf 15369789635) (lf 15369789635)) (node (lf 3547567) (lf 1044949474571059248) (lf 3547567) (lf 3547567))) (node (node (lf 14966579355) (lf 981870486714236956) (lf 14966579355) (lf 14966579355)) (node (lf 125907840344261) (lf 900822185827434554) (lf 125907840344261) (lf 125907840344261)) (node (lf 109412288176133265261609034) (lf 82473304375316) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3473785))) (node (node (node (lf 319495) (lf 15033171979) (lf 319495) (lf 319495)) (node (lf 10994736874783047434250) (lf 1117012562409111592) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 5436465227) (lf 8634103167064992415834) (lf 5436465227) (lf 5436465227)) (node (lf 16577781943) (lf 7305631313796454940698) (lf 16577781943) (lf 16577781943))) (node (node (lf 3288604689) (lf 1116998269764829248) (lf 3288604689) (lf 3288604689)) (node (lf 105015777091735) (lf 125358956118106) (lf 105015777091735) (lf 105015777091735)) (node (lf 104576584825607806998102042) (lf 6272586614173472079880) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3473693) (lf 96768029491236) (lf 3473693) (lf 3473693))) (node (node (lf 120409073885339) (lf 125354795368476) (lf 120409073885339) (lf 120409073885339)) (node (lf 7084410014100092207262) (lf 1117021358502264884) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 128108474425509) (lf 7305604284502109274124) (lf 128108474425509) (lf 128108474425509)) (node (lf 3359063) (lf 127556906319946) (lf 3359063) (lf 3359063))) (node (node (lf 106113677893777) (lf 12214255656) (lf 106113677893777) (lf 106113677893777)) (node (lf 927851487757353094) (lf 7527172407557188288576) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1062978719843958954) (lf 6125057704176870785044) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 85771235426332))) (node (node (node (lf 109960827576454) (lf 109960491499572) (lf 109960827576454) (lf 109960827576454)) (node (lf 7449468967) (lf 105565330604086) (lf 7449468967) (lf 7449468967)) (node (lf 16040714439) (lf 10067337238) (lf 16040714439) (lf 16040714439)) (node (lf 893021) (lf 8781415875692177211418) (lf 893021) (lf 893021))) (node (node (lf 1812127763) (lf 1008918473160097803) (lf 1812127763) (lf 1812127763)) (node (lf 136352328261814) (lf 981884780365135924) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690034775) (lf 6272640657369000624136) (lf 53332690034775) (lf 53332690034775)) (node (lf 3457321) (lf 7674638259462424887334) (lf 3457321) (lf 3457321))) (node (node (lf 10478164982626875817996) (lf 8043600157037493141532) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 106115288670369) (lf 8265042165009354391606) (lf 106115288670369) (lf 106115288670369)) (node (lf 13208400242012121219142) (lf 6272640659568023879692) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3514795) (lf 130855037943876) (lf 3514795) (lf 3514795))) (node (node (lf 6644097059) (lf 112155286732840) (lf 6644097059) (lf 6644097059)) (node (lf 114912455598217) (lf 8412724209487914467392) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407411994831) (lf 108861583835156) (lf 131407411994831) (lf 131407411994831)) (lf 1035913685531148316))))) (node (node (node (node (node (lf 286725) (lf 1138728) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 126450682724392) (lf 11476983971) (lf 11476983971)) (node (lf 1044945627757707400) (lf 8043699260418551283784) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040911023) (lf 5903651740395191353366) (lf 16040911023) (lf 16040911023))) (node (node (lf 614411) (lf 125353386082356) (lf 614411) (lf 614411)) (node (lf 11745452199) (lf 123157516910646) (lf 11745452199) (lf 11745452199)) (node (lf 6510223437) (lf 936833393143447578) (lf 6510223437) (lf 6510223437)) (node (lf 16577847487) (lf 7453376403172240179226) (lf 16577847487) (lf 16577847487))) (node (node (lf 10403111059) (lf 119856096297046) (lf 10403111059) (lf 10403111059)) (node (lf 1531963) (lf 1116992771199516724) (lf 1531963) (lf 1531963)) (node (lf 15101321423) (lf 828755799051681800) (lf 15101321423) (lf 15101321423)) (node (lf 3178801) (lf 127555698212902) (lf 3178801) (lf 3178801))) (node (node (lf 103914654638235) (lf 7379535384781250838556) (lf 103914654638235) (lf 103914654638235)) (node (lf 869298094524989600) (lf 918834385313693750) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 128108608643239) (lf 7305676342096147333132) (lf 128108608643239) (lf 128108608643239)) (node (lf 3424613) (lf 15570878534) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1597579) (lf 123154362794024) (lf 1597579) (lf 1597579)) (node (lf 125355399856260) (lf 1026922976333217832) (lf 125355399856260) (lf 125355399856260)) (node (lf 8634058124478159274122) (lf 8634085142770878251080) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1007667) (lf 91269531746326) (lf 1007667) (lf 1007667))) (node (node (lf 918820095354028164) (lf 1026920779659116598) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1466419) (lf 12885606464) (lf 1466419) (lf 1466419)) (node (lf 5839151171) (lf 15570763899) (lf 5839151171) (lf 5839151171)) (node (lf 3514795) (lf 96767761055776) (lf 3514795) (lf 3514795))) (node (node (lf 3691241495) (lf 1053967666190827620) (lf 3691241495) (lf 3691241495)) (node (lf 855786745484361882) (lf 109956934729780) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123709957996704) (lf 107761266884616) (lf 123709957996704) (lf 123709957996704)) (node (lf 3506491) (lf 936849889374634032) (lf 3506491) (lf 3506491))) (node (node (lf 2080595991) (lf 8412616103305648078876) (lf 2080595991) (lf 2080595991)) (node (lf 1613893) (lf 8634085132875273601078) (lf 1613893) (lf 1613893)) (node (lf 136904835915977) (lf 8191264172823892541452) (lf 136904835915977) (lf 136904835915977)) (lf 3506545))) (node (node (node (lf 11074084997) (lf 13422911560) (lf 11074084997) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 1008918473160097832) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112713566560397) (lf 1026943867054456918) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147495) (lf 108861718052886) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433759) (lf 1116994971229945914) (lf 1433759) (lf 1433759)) (node (lf 1387172460461588500) (lf 123158993305676) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 12618104422856248672326) (lf 5903624711100845686792) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3211543) (lf 130852622024736) (lf 3211543) (lf 3211543))) (node (node (lf 1269787) (lf 1053928081825529884) (lf 1269787) (lf 1269787)) (node (lf 106115691372703) (lf 136347495612468) (lf 106115691372703) (lf 106115691372703)) (node (lf 15772442819) (lf 5682272791614206427148) (lf 15772442819) (lf 15772442819)) (node (lf 3211591) (lf 127556101013566) (lf 3211591) (lf 3211591))) (node (node (lf 2214846493) (lf 8486484144393913319452) (lf 2214846493) (lf 2214846493)) (node (lf 125907840311429) (lf 9150485882748046737466) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407546245323) (lf 7453178241490100633620) (lf 131407546245323) (lf 131407546245323)) (lf 3375485))) (node (node (node (lf 1630343) (lf 15704342539) (lf 1630343) (lf 1630343)) (node (lf 1053937981793255562) (lf 12482723892) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 6375989319) (lf 9150612004428334268512) (lf 6375989319) (lf 6375989319)) (node (lf 25233924212) (lf 90170288537626) (lf 25233924212) (lf 25233924212))) (node (node (lf 11879456909) (lf 1026930675532202056) (lf 11879456909) (lf 11879456909)) (node (lf 105015642841255) (lf 126458870415456) (lf 105015642841255) (lf 105015642841255)) (node (lf 122060489244874) (lf 6493974564656153624584) (lf 122060489244874) (lf 122060489244874)) (node (lf 3277089) (lf 104464611000356) (lf 3277089) (lf 3277089))) (node (node (lf 8043618172539944263818) (lf 900805692213329948) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1441187619047604256) (lf 8412553067204515938358) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 128108474179749) (lf 8781343810401557757964) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391835) (lf 15973417070) (lf 3391835) (lf 3391835))) (node (node (lf 1008894837821505680) (lf 704552) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1646665) (lf 9150485886046581620800) (lf 1646665) (lf 1646665)) (node (lf 7315742797) (lf 91269397528596) (lf 7315742797) (lf 7315742797)) (lf 819740903148535836)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102263641554984) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 918834384642424872) (lf 15235113123) (lf 15235113123)) (node (lf 58829979623499) (lf 981894675970048072) (lf 58829979623499) (lf 58829979623499)) (node (lf 202317522370640) (lf 7010456384819777716246) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 1663115) (lf 136348502523956) (lf 1663115) (lf 1663115)) (node (lf 16040452263) (lf 136351656640566) (lf 16040452263) (lf 16040452263)) (node (lf 123709085573321) (lf 10738425888) (lf 123709085573321) (lf 123709085573321)) (node (lf 16510730430) (lf 15570518042) (lf 16510730430) (lf 16510730430))) (node (node (lf 14161240211) (lf 136348502523990) (lf 14161240211) (lf 14161240211)) (node (lf 11585104749883086422042) (lf 1026922976333217844) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1008928926708908190) (lf 7231916385199915925512) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3375413) (lf 114360350015526) (lf 3375413) (lf 3375413))) (node (node (lf 88521223348365) (lf 7379562406379015110684) (lf 88521223348365) (lf 88521223348365)) (node (lf 6644359235) (lf 9150503894947532996662) (lf 6644359235) (lf 6644359235)) (node (lf 135805324288199) (lf 828759097855049740) (lf 135805324288199) (lf 135805324288199)) (node (lf 3424615) (lf 15570911306) (lf 3424615) (lf 3424615)))) (node (node (node (lf 7158066364012550996100) (lf 1105972) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540153895) (lf 1008911876090232872) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535388921869) (lf 1008918473160179788) (lf 44535388921869) (lf 44535388921869)) (node (lf 111830139851395718072385586) (lf 828759098526138390) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 81605370723245044590002182) (lf 1116992772206690358) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3557187603) (lf 128655746220096) (lf 3557187603) (lf 3557187603)) (node (lf 14698569923) (lf 936859781019861066) (lf 14698569923) (lf 14698569923)) (node (lf 3227913) (lf 12349341728) (lf 3227913) (lf 3227913))) (node (node (lf 819742003734659206) (lf 10469310492) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105565801365660) (lf 1117002666804314164) (lf 105565801365660) (lf 105565801365660)) (node (lf 7181475939) (lf 1044943974328483848) (lf 7181475939) (lf 7181475939)) (node (lf 3350935) (lf 7305793455477668479024) (lf 3350935) (lf 3350935))) (node (node (lf 6375858207) (lf 918820091662532636) (lf 6375858207) (lf 6375858207)) (node (lf 97926681079912863791333380) (lf 8634112154473037873206) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108541542600) (lf 5682272796012252938260) (lf 128108541542600) (lf 128108541542600)) (lf 3424627))) (node (node (node (lf 13221601413) (lf 1106006) (lf 13221601413) (lf 13221601413)) (node (lf 26940786647049) (lf 119852807929896) (lf 26940786647049) (lf 26940786647049)) (node (lf 130306155323533) (lf 1117018059967332438) (lf 130306155323533) (lf 130306155323533)) (node (lf 7986798647) (lf 15570485270) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187857) (lf 105562176667712) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503578662) (lf 14630469718) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1794139) (lf 5682272789415183171592) (lf 1794139) (lf 1794139)) (node (lf 3162395) (lf 91270471270436) (lf 3162395) (lf 3162395))) (node (node (lf 85232590831888008332066826) (lf 102265050841116) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911309487) (lf 1117012562409111604) (lf 105015911309487) (lf 105015911309487)) (node (lf 55531981545509) (lf 82472767504396) (lf 55531981545509) (lf 55531981545509)) (node (lf 3342663) (lf 13154844740) (lf 3342663) (lf 3342663))) (node (node (lf 53330676293661) (lf 8486511165991677591580) (lf 53330676293661) (lf 53330676293661)) (node (lf 56629748359235) (lf 1116994970223034426) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407411962059) (lf 6125039689778361270292) (lf 131407411962059) (lf 131407411962059)) (lf 3473789))) (node (node (node (lf 4899086345) (lf 16644137080) (lf 4899086345) (lf 4899086345)) (node (lf 1433647) (lf 704564) (lf 1433647) (lf 1433647)) (node (lf 14027448519) (lf 675614719150833672) (lf 14027448519) (lf 14027448519)) (node (lf 16712122552) (lf 828755800259641370) (lf 16712122552) (lf 16712122552))) (node (node (lf 14026940553) (lf 1117002666804314123) (lf 14026940553) (lf 14026940553)) (node (lf 9076653869361651925158) (lf 128658162139236) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321755) (lf 6272631650169745866760) (lf 6510321755) (lf 6510321755)) (node (lf 3227941) (lf 114360215797796) (lf 3227941) (lf 3227941))) (node (node (lf 18143888236557) (lf 1008892084880834588) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691421857) (lf 7527136373262611120182) (lf 106115691421857) (lf 106115691421857)) (node (lf 1044961022799544484) (lf 7231844329804901122060) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3539291) (lf 114361960628286) (lf 3539291) (lf 3539291))) (node (node (lf 1008911880453062800) (lf 15435874344) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 44535120437257) (lf 9150503900445091135552) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726117) (lf 7305703368091958116372) (lf 15906726117) (lf 15906726117)) (lf 900805696709787676)))) (node (node (node (node (lf 1335429) (lf 109960223064104) (lf 1335429) (lf 1335429)) (node (lf 29139809902597) (lf 1035927976698888232) (lf 29139809902597) (lf 29139809902597)) (node (lf 129206375243971) (lf 1117002666804428872) (lf 129206375243971) (lf 129206375243971)) (node (lf 202317387923504) (lf 7010483406417541988374) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 9887797105876965343236) (lf 864791193073483830) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 4362477585) (lf 119859250413626) (lf 4362477585) (lf 4362477585)) (node (lf 123709085524113) (lf 127554489901094) (lf 123709085524113) (lf 123709085524113)) (node (lf 3187075) (lf 1044925284241145888) (lf 3187075) (lf 3187075))) (node (node (lf 29139004465171) (lf 1026940571136852058) (lf 29139004465171) (lf 29139004465171)) (node (lf 105015911276715) (lf 918839882200645684) (lf 105015911276715) (lf 105015911276715)) (node (lf 1585320401457348640) (lf 1044931879700398088) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3506485) (lf 12349423658) (lf 3506485) (lf 3506485))) (node (node (lf 720662262378037388) (lf 8265006121918684200988) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14161584323) (lf 1035927976699150390) (lf 14161584323) (lf 14161584323)) (node (lf 9076870068535266394310) (lf 909828289194442764) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3441003) (lf 15571075166) (lf 3441003) (lf 3441003)))) (node (node (node (lf 4630585349) (lf 12214255627) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 981894675969933352) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 100344827939109294114947140) (lf 8412697194487219961932) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1859795) (lf 936849887629803542) (lf 1859795) (lf 1859795))) (node (node (lf 1433745) (lf 918836587625283642) (lf 1433745) (lf 1433745)) (node (lf 12282388627) (lf 119860189937736) (lf 12282388627) (lf 12282388627)) (node (lf 1720468) (lf 5460866824533992112136) (lf 1720468) (lf 1720468)) (node (lf 3260685) (lf 107762877497376) (lf 3260685) (lf 3260685))) (node (node (lf 819742003734659206) (lf 864776894657396764) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11732417495893935570974) (lf 1026932871938015284) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 106993846205060452603936802) (lf 15570370568) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3473729) (lf 108863462883376) (lf 3473729) (lf 3473729))) (node (node (lf 14966595743) (lf 8486421093999130017820) (lf 14966595743) (lf 14966595743)) (node (lf 125907840311491) (lf 7527136375461634375738) (lf 125907840311491) (lf 125907840311491)) (node (lf 1925227) (lf 6493929535256949604372) (lf 1925227) (lf 1925227)) (lf 3408249))) (node (node (node (lf 1105927) (lf 14630469643) (lf 1105927) (lf 1105927)) (node (lf 1333091880732491784) (lf 1008926169741606952) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1062963875027697804) (lf 8412724223781565628506) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16712130743) (lf 6272613645666841002010) (lf 16712130743) (lf 16712130743))) (node (node (lf 5435957261) (lf 1035933476472012864) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091763) (lf 15704342614) (lf 105015777091763) (lf 105015777091763)) (node (lf 104576584825608357357961242) (lf 82472499068936) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3293467) (lf 93469494558756) (lf 3293467) (lf 3293467))) (node (node (lf 120407194837147) (lf 10469687324) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325087) (lf 1117015860944044084) (lf 12819325087) (lf 12819325087)) (node (lf 107598678076771388835266596) (lf 828747003226963980) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457357) (lf 127556637884486) (lf 3457357) (lf 3457357))) (node (node (lf 106113677910173) (lf 8634103132980131954716) (lf 106113677910173) (lf 106113677910173)) (node (lf 56630687883331) (lf 9150566947541339553850) (lf 56630687883331) (lf 56630687883331)) (node (lf 1071986469458690250) (lf 7305631310497920057364) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 9060401163))) (node (node (node (lf 900799099506311300) (lf 102263909990452) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3154468903) (lf 15435874356) (lf 3154468903) (lf 3154468903)) (node (lf 14966972619) (lf 855766400827375638) (lf 14966972619) (lf 14966972619)) (node (lf 1007675) (lf 7674611231267590848538) (lf 1007675) (lf 1007675))) (node (node (lf 7674638256168252833928) (lf 981896874993221643) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 9076653868811560468630) (lf 900819985864507444) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321693) (lf 90169080578056) (lf 6510321693) (lf 6510321693)) (node (lf 3227943) (lf 15570599972) (lf 3227943) (lf 3227943))) (node (node (lf 10477894764999764770828) (lf 7379517370382741323804) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115557171377) (lf 7527172402059630149686) (lf 106115557171377) (lf 106115557171377)) (node (lf 61029808365607) (lf 6272631652368769122316) (lf 61029808365607) (lf 61029808365607)) (node (lf 3440993) (lf 114362363281476) (lf 3440993) (lf 3440993))) (node (node (lf 6644080675) (lf 102258474123304) (lf 6644080675) (lf 6644080675)) (node (lf 128107132035271) (lf 8486484164185122619456) (lf 128107132035271) (lf 128107132035271)) (node (lf 1957999) (lf 104463537258516) (lf 1957999) (lf 1957999)) (lf 85771235803164)))) (node (node (node (node (lf 1335431) (lf 9060401192) (lf 1335431) (lf 1335431)) (node (lf 10773348921001831055364) (lf 900822184887795752) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8043708269824413548682) (lf 8634058121173113978952) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974947) (lf 7674584207470803320854) (lf 974947) (lf 974947))) (node (node (lf 702640716170477700) (lf 100064618528822) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11879694480) (lf 128655343566906) (lf 11879694480) (lf 11879694480)) (node (lf 1008921229322158224) (lf 11812118576) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3318163) (lf 1044926383752790048) (lf 3318163) (lf 3318163))) (node (node (lf 10537312389) (lf 1026943869403299936) (lf 10537312389) (lf 10537312389)) (node (lf 855787295844221098) (lf 1026926274868150324) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 123710025113761) (lf 936849886690279432) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522871) (lf 8781541985277836836906) (lf 3522871) (lf 3522871))) (node (node (lf 846764701413179532) (lf 7527172387765978988572) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 15235342531) (lf 8412697182392592056374) (lf 15235342531) (lf 15235342531)) (node (lf 9076870068535266164902) (lf 107761535320076) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408241))) (node (node (node (lf 2483200005) (lf 12483387450) (lf 2483200005) (lf 2483200005)) (node (lf 819750800901554310) (lf 1053952271081603112) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912724082885) (lf 8412724216084984234060) (lf 114912724082885) (lf 114912724082885)) (node (lf 991349) (lf 104463671476246) (lf 991349) (lf 991349))) (node (node (lf 1695883) (lf 1026922978682372154) (lf 1695883) (lf 1695883)) (node (lf 29140480991253) (lf 128656283091016) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232641470535) (lf 76974940848136) (lf 52232641470535) (lf 52232641470535)) (node (lf 3211535) (lf 114359947362336) (lf 3211535) (lf 3211535))) (node (node (lf 2214764553) (lf 981870486713860124) (lf 2214764553) (lf 2214764553)) (node (lf 106115691405487) (lf 123151745466420) (lf 106115691405487) (lf 106115691405487)) (node (lf 15369789603) (lf 6051198665889813790732) (lf 15369789603) (lf 15369789603)) (node (lf 3178821) (lf 15570698288) (lf 3178821) (lf 3178821))) (node (node (lf 12819095703) (lf 1026906483659030556) (lf 12819095703) (lf 12819095703)) (node (lf 15369576645) (lf 8043681238323460374586) (lf 15369576645) (lf 15369576645)) (node (lf 109412288176133265261609002) (lf 6051225691885624573972) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3506553))) (node (node (node (lf 581639) (lf 15033524320) (lf 581639) (lf 581639)) (node (lf 102816082649251) (lf 1026943867054456872) (lf 102816082649251) (lf 102816082649251)) (node (lf 5436465223) (lf 9150621008329054142554) (lf 5436465223) (lf 5436465223)) (node (lf 2039929) (lf 7453205266386399789082) (lf 2039929) (lf 2039929))) (node (node (lf 5436088337) (lf 109960223178824) (lf 5436088337) (lf 5436088337)) (node (lf 135802505339063) (lf 126458467762266) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610245066955) (lf 7453178234893030866952) (lf 122610245066955) (lf 122610245066955)) (node (lf 3490077) (lf 8191147092427720228900) (lf 3490077) (lf 3490077))) (node (node (lf 120409073901723) (lf 126454307012636) (lf 120409073901723) (lf 120409073901723)) (node (lf 1581121) (lf 7379535399074901999670) (lf 1581121) (lf 1581121)) (node (lf 130307497681061) (lf 7453178237092054122508) (lf 130307497681061) (lf 130307497681061)) (node (lf 3424599) (lf 13960151120) (lf 3424599) (lf 3424599))) (node (node (lf 123705863938193) (lf 12482723880) (lf 123705863938193) (lf 123705863938193)) (node (lf 8486430125394151096454) (lf 900825484362317888) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1071985919098699946) (lf 6493992585651732906004) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 10470088732))) (node (node (node (lf 1138699) (lf 112159246352436) (lf 1138699) (lf 1138699)) (node (lf 11879702699) (lf 109963377180726) (lf 11879702699) (lf 11879702699)) (node (lf 16040845519) (lf 127553416159254) (lf 16040845519) (lf 16040845519)) (node (lf 1711434936395595868) (lf 7453277323980437848090) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 10134659219) (lf 1008918476045942860) (lf 10134659219) (lf 10134659219)) (node (lf 136352328261814) (lf 1008906378532012084) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690001999) (lf 828753600028393480) (lf 53332690001999) (lf 53332690001999)) (node (lf 3522857) (lf 96768163708966) (lf 3522857) (lf 3522857))) (node (node (lf 10478164980977407000588) (lf 8264961085922410414108) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 869299194305118384) (lf 8412616117599299239990) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13208400242012121219110) (lf 91268860657676) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3539297) (lf 111063962566726) (lf 3539297) (lf 3539297))) (node (node (lf 11208532131) (lf 5771788328) (lf 11208532131) (lf 11208532131)) (node (lf 128106595131529) (lf 8486511185782886891584) (lf 128106595131529) (lf 128106595131529)) (node (lf 131407411994799) (lf 114359142055956) (lf 131407411994799) (lf 131407411994799)) (lf 1053928081825431563))))) (node (node (node (node (node (lf 548869) (lf 9060122664) (lf 548869) (lf 548869)) (node (lf 12013854883) (lf 136347495333928) (lf 12013854883) (lf 12013854883)) (node (lf 1044949476249747592) (lf 8265060189303468556360) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1076488969238724782) (lf 6125012669280108625942) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1155211) (lf 125351036878859) (lf 1155211) (lf 1155211)) (node (lf 12819226795) (lf 125356540198966) (lf 12819226795) (lf 12819226795)) (node (lf 6510223433) (lf 792721503199559712) (lf 6510223433) (lf 6510223433)) (node (lf 16577716415) (lf 7674755346455666966554) (lf 16577716415) (lf 16577716415))) (node (node (lf 12013723795) (lf 123154362794070) (lf 12013723795) (lf 12013723795)) (node (lf 34638576050203) (lf 900822184887795764) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321375) (lf 93467615510536) (lf 15101321375) (lf 15101321375)) (node (lf 3211569) (lf 107763280150566) (lf 3211569) (lf 3211569))) (node (node (lf 86322065875085) (lf 7527109337371195686940) (lf 86322065875085) (lf 86322065875085)) (node (lf 1597507) (lf 8043699250522946633782) (lf 1597507) (lf 1597507)) (node (lf 135805726957799) (lf 7453250294686092181516) (lf 135805726957799) (lf 135805726957799)) (node (lf 3457381) (lf 130855172161606) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1335443) (lf 125353386082344) (lf 1335443) (lf 1335443)) (node (lf 125355399856260) (lf 1053944574500093992) (lf 125355399856260) (lf 125355399856260)) (node (lf 1679437) (lf 9150593976835685220424) (lf 1679437) (lf 1679437)) (node (lf 811091) (lf 7305676347593705472022) (lf 811091) (lf 811091))) (node (node (lf 139275) (lf 1026920777309929483) (lf 139275) (lf 139275)) (node (lf 3691421747) (lf 119859653066816) (lf 3691421747) (lf 3691421747)) (node (lf 1794259) (lf 127556100513854) (lf 1794259) (lf 1794259)) (node (lf 3547567) (lf 1044931881311010848) (lf 3547567) (lf 3547567))) (node (node (lf 5838725143) (lf 1053967664244621323) (lf 5838725143) (lf 5838725143)) (node (lf 12953559227) (lf 981894675969933364) (lf 12953559227) (lf 12953559227)) (node (lf 15101198496) (lf 7453376393276635529224) (lf 15101198496) (lf 15101198496)) (node (lf 3244351) (lf 12349472816) (lf 3244351) (lf 3244351))) (node (node (lf 4228112411) (lf 8486403079600620503068) (lf 4228112411) (lf 4228112411)) (node (lf 55530236715075) (lf 9150593966940080570422) (lf 55530236715075) (lf 55530236715075)) (node (lf 136904835899593) (lf 114358605185036) (lf 136904835899593) (lf 136904835899593)) (lf 3539313))) (node (node (node (lf 13221568645) (lf 13691314252) (lf 13221568645) (lf 13221568645)) (node (lf 26940786663461) (lf 1026932871938015272) (lf 26940786663461) (lf 26940786663461)) (node (lf 130305886871693) (lf 1053965465221333078) (lf 130305886871693) (lf 130305886871693)) (node (lf 8121147479) (lf 7674755344256643710998) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695903) (lf 900825487650652224) (lf 1695903) (lf 1695903)) (node (lf 1499191) (lf 125358016593996) (lf 1499191) (lf 1499191)) (node (lf 12618104422856248672278) (lf 6051198663690790535176) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3227927) (lf 828753601907441700) (lf 3227927) (lf 3227927))) (node (node (lf 50029859676187) (lf 1116978477548240924) (lf 50029859676187) (lf 50029859676187)) (node (lf 12953575607) (lf 1008926169741606964) (lf 12953575607) (lf 12953575607)) (node (lf 15772442787) (lf 6272568601973985820684) (lf 15772442787) (lf 15772442787)) (node (lf 3227975) (lf 891820490707484740) (lf 3227975) (lf 3227975))) (node (node (lf 4362346527) (lf 8634058096983858167836) (lf 4362346527) (lf 4362346527)) (node (lf 15369543813) (lf 8043699252721969889338) (lf 15369543813) (lf 15369543813)) (node (lf 131407546245291) (lf 7674539170375017906196) (lf 131407546245291) (lf 131407546245291)) (lf 3391869))) (node (node (node (lf 1122313) (lf 15704612970) (lf 1122313) (lf 1122313)) (node (lf 1053944579064422538) (lf 12885426228) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 7449731143) (lf 9150621011627589025888) (lf 7449731143) (lf 7449731143)) (node (lf 136905775456441) (lf 6272640667264605274138) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14026940557) (lf 1035937874518523976) (lf 14026940557) (lf 14026940557)) (node (lf 105015642841239) (lf 128657893703776) (lf 105015642841239) (lf 105015642841239)) (node (lf 122060489244826) (lf 828750301493461000) (lf 122060489244826) (lf 122060489244826)) (node (lf 3293473) (lf 7674737337554715590692) (lf 3293473) (lf 3293473))) (node (node (lf 8043618172539877081226) (lf 918820090991247388) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 175926222913568) (lf 8633913996089433210934) (lf 175926222913568) (lf 175926222913568)) (node (lf 130307497435301) (lf 6051252709085342334988) (lf 130307497435301) (lf 130307497435301)) (node (lf 3440987) (lf 127558248497246) (lf 3440987) (lf 3440987))) (node (node (lf 1008911880453079196) (lf 14630469672) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 44535120453701) (lf 8043699256020504772672) (lf 44535120453701) (lf 44535120453701)) (node (lf 893029) (lf 828755799856988180) (lf 893029) (lf 893029)) (lf 819740903416971292)))) (node (node (node (node (lf 1106053) (lf 102263909990440) (lf 1106053) (lf 1106053)) (node (lf 8338730055520019054755) (lf 100061329932328) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 120410416455883) (lf 1008916274136924232) (lf 120410416455883) (lf 120410416455883)) (node (lf 202317522370608) (lf 7453178242589612261398) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 1155085) (lf 136348770959412) (lf 1155085) (lf 1155085)) (node (lf 16040583343) (lf 105565599039546) (lf 16040583343) (lf 16040583343)) (node (lf 123709085556937) (lf 936838890701586468) (lf 123709085556937) (lf 123709085556937)) (node (lf 16510599358) (lf 6125057710773940551712) (lf 16510599358) (lf 16510599358))) (node (node (lf 7748434236364146507923) (lf 1008926169741606923) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105016045559979) (lf 1035930175722176564) (lf 105016045559979) (lf 105016045559979)) (node (lf 1843297) (lf 7305703361494888349704) (lf 1843297) (lf 1843297)) (node (lf 3391797) (lf 1044949473899970598) (lf 3391797) (lf 3391797))) (node (node (lf 103914654638229) (lf 7527136358968959959068) (lf 103914654638229) (lf 103914654638229)) (node (lf 6644392003) (lf 981884780365398070) (lf 6644392003) (lf 6644392003)) (node (lf 131407143526567) (lf 7453277316283856453644) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457383) (lf 122059750096976) (lf 3457383) (lf 3457383)))) (node (node (node (lf 872488965) (lf 425995) (lf 872488965) (lf 872488965)) (node (lf 56628540203047) (lf 1026926274868150312) (lf 56628540203047) (lf 56628540203047)) (node (lf 51132458688581) (lf 1026932871938097228) (lf 51132458688581) (lf 51132458688581)) (node (lf 2023651) (lf 96767089967126) (lf 2023651) (lf 2023651))) (node (node (lf 1187979) (lf 864793392096739386) (lf 1187979) (lf 1187979)) (node (lf 3959873587) (lf 136352327729216) (lf 3959873587) (lf 3959873587)) (node (lf 14698569875) (lf 13959602256) (lf 14698569875) (lf 14698569875)) (node (lf 3178765) (lf 127555698163744) (lf 3178765) (lf 3178765))) (node (node (lf 86871553228934) (lf 85765396955164) (lf 86871553228934) (lf 86871553228934)) (node (lf 1564735) (lf 112155958018100) (lf 1564735) (lf 1564735)) (node (lf 6778806339) (lf 111059801817096) (lf 6778806339) (lf 6778806339)) (node (lf 3375425) (lf 7674728336952530599984) (lf 3375425) (lf 3375425))) (node (node (lf 10805829787) (lf 8043699236229295472668) (lf 10805829787) (lf 10805829787)) (node (lf 13490495683) (lf 9150620988537844842550) (lf 13490495683) (lf 13490495683)) (node (lf 1117020816129425608) (lf 5903633724897170210836) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3506547))) (node (node (node (lf 11074183301) (lf 704523) (lf 11074183301) (lf 11074183301)) (node (lf 1333091880732508196) (lf 123151745466408) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 130305886822541) (lf 1053968763756265558) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986667575) (lf 130851950936086) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140957193) (lf 981890280943468608) (lf 1140957193) (lf 1140957193)) (node (lf 11437512784544503578646) (lf 15033172054) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232909840411) (lf 6124994647185017716744) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195163) (lf 8191102056431446442020) (lf 3195163) (lf 3195163))) (node (node (lf 85232590957989897410068490) (lf 105563585773596) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911309471) (lf 1026943867054456884) (lf 105015911309471) (lf 105015911309471)) (node (lf 13134604257418382426180) (lf 6051225687487578062860) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3457353) (lf 127556503666756) (lf 3457353) (lf 3457353))) (node (node (lf 4362346513) (lf 8634085118581622439964) (lf 4362346513) (lf 4362346513)) (node (lf 47834058006599) (lf 8265123232001670463546) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407411962027) (lf 6493974571253223391252) (lf 131407411962027) (lf 131407411962027)) (lf 3506557))) (node (node (node (lf 4899282953) (lf 100064618266676) (lf 4899282953) (lf 4899282953)) (node (lf 3288719403) (lf 14630469684) (lf 3288719403) (lf 3288719403)) (node (lf 14966989007) (lf 9127813128) (lf 14966989007) (lf 14966989007)) (node (lf 136905708339384) (lf 7010528444612839030810) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 11879587985) (lf 1117002668079775816) (lf 11879587985) (lf 11879587985)) (node (lf 9076653869361651925142) (lf 136354743648356) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241869901) (lf 828752500516749320) (lf 6241869901) (lf 6241869901)) (node (lf 3309861) (lf 8191291207615796346916) (lf 3309861) (lf 3309861))) (node (node (lf 51129505521691) (lf 1026906483658752028) (lf 51129505521691) (lf 51129505521691)) (node (lf 106115691389105) (lf 864791189785149494) (lf 106115691389105) (lf 106115691389105)) (node (lf 1062975421309026468) (lf 7305631306099873546252) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3318163) (lf 15570812990) (lf 3318163) (lf 3318163))) (node (node (lf 1335331) (lf 15704342568) (lf 1335331) (lf 1335331)) (node (lf 1477224663142137864) (lf 1026926274868330560) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 15906726093) (lf 96766955749396) (lf 15906726093) (lf 15906726093)) (lf 918820094950866972)))) (node (node (node (node (lf 1597573) (lf 109960491499560) (lf 1597573) (lf 1597573)) (node (lf 55528894308389) (lf 1053942375476805672) (lf 55528894308389) (lf 55528894308389)) (node (lf 129207314784459) (lf 8265123239698251857992) (lf 129207314784459) (lf 129207314784459)) (node (lf 974965) (lf 87970996813846) (lf 974965) (lf 974965))) (node (node (lf 86321394720901) (lf 900819990092513334) (lf 86321394720901) (lf 86321394720901)) (node (lf 11215908654132681310224) (lf 123157785346106) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1008921229322191048) (lf 909820591472197674) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3195139) (lf 6494001599448057430048) (lf 3195139) (lf 3195139))) (node (node (lf 3557007381) (lf 1035947770123173978) (lf 3557007381) (lf 3557007381)) (node (lf 105015911276699) (lf 105558888153140) (lf 105015911276699) (lf 105015911276699)) (node (lf 12986944728738600452128) (lf 855785093397463048) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3522869) (lf 127555698245674) (lf 3522869) (lf 3522869))) (node (node (lf 846764701413228692) (lf 8412580074508629049372) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 15235326147) (lf 1053942375477067830) (lf 15235326147) (lf 15235326147)) (node (lf 9076870068535266394278) (lf 936849886958714892) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457387) (lf 15973810286) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1409392645) (lf 12214951990) (lf 1409392645) (lf 1409392645)) (node (lf 100617059360931) (lf 1008916274136809512) (lf 100617059360931) (lf 100617059360931)) (node (lf 100344827939109294114947084) (lf 8486484170782192386124) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1859763) (lf 12349259798) (lf 1859763) (lf 1859763))) (node (node (lf 1695889) (lf 102263641784378) (lf 1695889) (lf 1695889)) (node (lf 12550824099) (lf 123158724870216) (lf 12550824099) (lf 12550824099)) (node (lf 14094467220) (lf 5682227753418909384712) (lf 14094467220) (lf 14094467220)) (node (lf 3293453) (lf 108862389141536) (lf 3293453) (lf 3293453))) (node (node (lf 2214780949) (lf 900805692213231644) (lf 2214780949) (lf 2214780949)) (node (lf 11732417495893935505438) (lf 1035940071326974004) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15504023779) (lf 130851011411976) (lf 15504023779) (lf 15504023779)) (node (lf 3506497) (lf 111062486171696) (lf 3506497) (lf 3506497))) (node (node (lf 10671579287) (lf 8633995046589074866204) (lf 10671579287) (lf 10671579287)) (node (lf 15369543875) (lf 8043645209526441345082) (lf 15369543875) (lf 15369543875)) (node (lf 61030076604459) (lf 828744804740546580) (lf 61030076604459) (lf 61030076604459)) (lf 3424633))) (node (node (node (lf 73735) (lf 14630871130) (lf 73735) (lf 73735)) (node (lf 1400875) (lf 1026940568519524392) (lf 1400875) (lf 1400875)) (node (lf 1062962225558880396) (lf 8634085152666482901082) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023655) (lf 7010483408616565243930) (lf 2023655) (lf 2023655))) (node (node (lf 3288473609) (lf 1053947874981527616) (lf 3288473609) (lf 3288473609)) (node (lf 101717107957927) (lf 16643981398) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357895706) (lf 1044917586049024008) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3391773) (lf 828759099465662500) (lf 3391773) (lf 3391773))) (node (node (lf 102814874558611) (lf 119857237147676) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819292335) (lf 1053967664244621364) (lf 12819292335) (lf 12819292335)) (node (lf 13134604257418382180388) (lf 7010456379322219577356) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3490125) (lf 936859785516154954) (lf 3490125) (lf 3490125))) (node (node (lf 123705863954589) (lf 9150611967044938924060) (lf 123705863954589) (lf 123705863954589)) (node (lf 98531217785703672605851654) (lf 8412724206189379584058) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1071986469458690218) (lf 7674566191972782178324) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 85764591550471))) (node (node (node (lf 900799099506311300) (lf 105562176487476) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228243499) (lf 15704342580) (lf 4228243499) (lf 4228243499)) (node (lf 16040714443) (lf 936831193717538838) (lf 16040714443) (lf 16040714443)) (node (lf 1007725) (lf 8191120065332397817882) (lf 1007725) (lf 1007725))) (node (node (lf 1204243) (lf 981896878281670732) (lf 1204243) (lf 1204243)) (node (lf 136902151184567) (lf 918834384642424884) (lf 136902151184567) (lf 136902151184567)) (node (lf 6241755165) (lf 8191093033839028895752) (lf 6241755165) (lf 6241755165)) (node (lf 3309863) (lf 828759099599880230) (lf 3309863) (lf 3309863))) (node (node (lf 85837127537679366701088780) (lf 7527091322972686172188) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 106115557171361) (lf 900819986804178998) (lf 106115557171361) (lf 106115557171361)) (node (lf 56631493189671) (lf 90169349013516) (lf 56631493189671) (lf 56631493189671)) (node (lf 3473761) (lf 122058944790596) (lf 3473761) (lf 3473761))) (node (node (lf 2886000675) (lf 105557411659816) (lf 2886000675) (lf 2886000675)) (node (lf 128106595147913) (lf 8634058116775067467840) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449960551) (lf 7674728321559367811092) (lf 7449960551) (lf 7449960551)) (lf 981870489734168604)))) (node (node (node (node (lf 1597575) (lf 5771689995) (lf 1597575) (lf 1597575)) (node (lf 11074289796) (lf 918836583665713192) (lf 11074289796) (lf 11074289796)) (node (lf 8634004080183119200394) (lf 9150566955237920948296) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 974931) (lf 90170020102166) (lf 974931) (lf 974931))) (node (node (lf 7526974222789667537028) (lf 981884783385329718) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 105564995960976) (lf 136351925076026) (lf 105564995960976) (lf 105564995960976)) (node (lf 1008921229187940496) (lf 114361558278224) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3350935) (lf 828755800662294560) (lf 3350935) (lf 3350935))) (node (node (lf 85771907383428) (lf 1035951068658057312) (lf 85771907383428) (lf 85771907383428)) (node (lf 855787295844221082) (lf 1035933474257109044) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15101313232) (lf 12349145096) (lf 15101313232) (lf 15101313232)) (node (lf 3359035) (lf 7674755355251759988778) (lf 3359035) (lf 3359035))) (node (node (lf 2214846491) (lf 900805693153017884) (lf 2214846491) (lf 2214846491)) (node (lf 14161633475) (lf 8634058111277509328950) (lf 14161633475) (lf 14161633475)) (node (lf 9076870067985174806694) (lf 7453376395475658784780) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3441009))) (node (node (node (lf 4630814725) (lf 12885426187) (lf 4630814725) (lf 4630814725)) (node (lf 1035923583015338118) (lf 1117002666804314152) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130306155323595) (lf 8634085144969901506636) (lf 130306155323595) (lf 130306155323595)) (node (lf 958565) (lf 7305793441184017317910) (lf 958565) (lf 958565))) (node (node (lf 1302663) (lf 1026922976333217803) (lf 1302663) (lf 1302663)) (node (lf 1387172460461703204) (lf 136352864600136) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 47834326425623) (lf 1044912088490803208) (lf 47834326425623) (lf 47834326425623)) (node (lf 3244303) (lf 8191291205416773091360) (lf 3244303) (lf 3244303))) (node (node (lf 153933775552532) (lf 1008892084880736284) (lf 153933775552532) (lf 153933775552532)) (node (lf 106115691405471) (lf 125351037157428) (lf 106115691405471) (lf 106115691405471)) (node (lf 15772475619) (lf 6124985642184786214924) (lf 15772475619) (lf 15772475619)) (node (lf 3293509) (lf 891817192172601406) (lf 3293509) (lf 3293509))) (node (node (lf 14966579351) (lf 1116978477548617756) (lf 14966579351) (lf 14966579351)) (node (lf 13490495621) (lf 8265042167208377647162) (lf 13490495621) (lf 13490495621)) (node (lf 109412288176133265261412394) (lf 6125012668180596998164) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3539321))) (node (node (node (lf 1122439) (lf 15301927012) (lf 1122439) (lf 1122439)) (node (lf 129205167055019) (lf 1117015860944044072) (lf 129205167055019) (lf 129205167055019)) (node (lf 5302214727) (lf 9150639022727563657306) (lf 5302214727) (lf 5302214727)) (node (lf 206716307161204) (lf 7674566195271317061658) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 5436219409) (lf 1008916276754251848) (lf 5436219409) (lf 5436219409)) (node (lf 101717107859607) (lf 128657491050586) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245066907) (lf 84671522357256) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522845) (lf 1044931881579446308) (lf 3522845) (lf 3522845))) (node (node (lf 120409073868947) (lf 128653330300956) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738356162593) (lf 7527109351664846848054) (lf 35738356162593) (lf 35738356162593)) (node (lf 125909316706469) (lf 7674539165976971395084) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490135) (lf 127557308973136) (lf 3490135) (lf 3490135))) (node (node (lf 123708011454621) (lf 12885426216) (lf 123708011454621) (lf 123708011454621)) (node (lf 1035937878814244998) (lf 8043681241621995257920) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941613) (lf 7674584206371291693076) (lf 1941613) (lf 1941613)) (lf 10469212171))) (node (node (node (lf 106507) (lf 9060401204) (lf 106507) (lf 106507)) (node (lf 11879702695) (lf 112162400469046) (lf 11879702695) (lf 11879702695)) (node (lf 1712209) (lf 1071939182941552662) (lf 1712209) (lf 1712209)) (node (lf 1941693) (lf 12349292570) (lf 1941693) (lf 1941693))) (node (node (lf 10403094675) (lf 1026932871938015243) (lf 10403094675) (lf 10403094675)) (node (lf 16644513974) (lf 1026920777309929524) (lf 16644513974) (lf 16644513974)) (node (lf 53332690001951) (lf 7305658325498614562824) (lf 53332690001951) (lf 53332690001951)) (node (lf 3162411) (lf 1044931881713664038) (lf 3162411) (lf 3162411))) (node (node (lf 10478164982626875768844) (lf 8412535038512355262492) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 869299194305118368) (lf 8486403093894271664182) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 13208400242012120989734) (lf 1044926382410612748) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3195235) (lf 114362497499206) (lf 3195235) (lf 3195235))) (node (node (lf 11476967587) (lf 119852807651368) (lf 11476967587) (lf 11476967587)) (node (lf 128107132035209) (lf 8634085138372831739968) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943823) (lf 1044949472692011028) (lf 16040943823) (lf 16040943823)) (lf 1116978478555529244))))))
set_option maxRecDepth 524288 in
private def p32924 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f7a833c0ed20cd3e7e0318f9e8dff1bfc12d50dd8be21a0286dc545005943662268680a1af06c4099c06102654356071809d810e0272869c27301b60d7c14b4fd98a3a3f62868c04101c207b2867c72b06710f8e03283e2a19b03c424c472b8ede1caa37ac6f50f621c9a865c6af0d9b1f0436650c980fe034c01c8090a18f085c7d84fb781163eda862c05f008a01da861c4790b3d43060228fd4a17f03cc85ec46f019542ee2608c2aa147003485186b28de31bc404a50b98196008409750b785060a8235fc0e703391aa63a186a88d3b015c042869d0d7d42d63d3873b0e720d9a824c275209142ce045827d019510860468420a16303bc0f24425811a1092857c06304fe032a856c0b701920a722bac5751f7542ae3278fbaa14b429421250a9805e0252853c0b705411afe22d805707160fac1eb40ad8d7e02b2852c01f01951afe35f86ad00e1428e3d88698a14302cc062829c8d771aec056504ba09608ca3d5c7c90f5618b284fc04f023d1ca63cc8728a13b03141505055801a02b482a86968e071dbc38150598116416284dc0fd213104c60308130a13301840df812e8667069c0408332a12b018407e9094a12f03f40965095836204ba199c33302961cac3b786d48de31bc4056509383fe087a35ec6bd0159415e18380ad20ae052a848d08706cd09661838258a11f13b425184fb09a9414e0629052a11b020c12c508b81fe0672390c7c90e410f6e032846d07220f6a35bc7030ede1ada844c0e50531418e04380e520c5421e3db8732a10b1c0c006876f0d35198633090838cfa1ed43e487c6a1030f042b7507f8e261bee3d186fa80e702cc05f8072a0fb018407e8130a0f7127c28a47658f921d9283cc29306c11ede3dc87b68d831b0405650778c8204dc16047058c820aa416046ff8dfe1c1414b507583be0e02839c2a9057d418607190608e3f18f4154830b0e3e1f4c3d98660a0e311c406546c381c21b0a823c0b30172411a836c64120d904b603081bd05b604b2836c2a920d941be3d886f48d5b1ec4356506580b202b4832812aa0db0afc810830aa0d71f4c38f4075808601d2358c7c30d613eee316867d1f761ea2831c04b01391c0637987c30e011d360ef83848def02b404986f18d761f0435746c3810e010404e469f8082010c0cd469d8e9a02b434f86c28d2b1bc437b86950d3a1aa43a59062a0d31afc0565063a0c601c23a3c0ad07ae1afc3d88746a0cf01147e9470781220a5c35887c30e0d01ce02180728d8f1ec436350658d8e1ec435f470b8d3a1c2a831c00707ad4186043818d208d417e145806305b208f2369c7990da541761fe84b2a0a34144378505b8f821bc2367c7c30d9d41660ff826a8e871f043a150578d9e41563e186bc82cb02240b2505381660a62828c7c10d5108a604582289fbb02347ee504f8d3a1bda3c9c7c90f25413614080e50539412e37b80ad0d3a1b02114c28704cd08861108015045141260fb8230a08f012404e407980be01e2822c063051607f411f47a18c1e1a8e35187a0a08701941c883dea083005c015821e87f7011c1fd47c58f8a19f281fc0eb053940f61de84b28e3b11fc22841678112059a353c6a70e394086810871ea077081c104863aa01b0cac80650398252335281bc5a50cd140d627a81cb0a2940ce04c8458a06305240bc470f8f921c3a817c4a7205b0ee425946a18f6e1a843998360a057129c25a50238cfa145c81187c6a053195417b866c8d4b1de4352873706c5409e7f0802ca04b07441b1472f8e5e1c663e98718a0471f243b950218fa61c327f1c2c10e2319f47f18710a03f04a416747ad8f5a18b280ec6510d191b2e35286caa03701bc66a5019809e088a3b1c7d30ec5405e0ef85268eb71f4c3ad5015863e0c8415b82648db31b64809c7b90e21152601380290a91404604c81dd0331403e106828904c940360ed80990331402e3278129098d0a561438262839f0a540e78366a0130a1413250078be20f0422850058bde105c22850038cbe4006289849f8f6e1ee43ba4497892e02dc24f4fff840207fc1914ffd863e0c8c04581ff050e09927fdc1ff04c53fe61a0831e9fef040408f4fc387323f0a7fac08d08e60e642124ff3823e009c11247058f821c127f8c0b31fdf02dc2864fed837e14327f5c0b7018e07927f4c06507b501d602f80e900e916362c1858d0c753f9e05e80c300593f9633e87851fc71ee43e54fe18402080c31d4fdf80ca11cc1ed4fdd88ea10927edc0650cd2194c1f14fd988de3f5e0da850c8cdf194c3374fd581d207b602f807283d302c405f81e883cf07b405981e69fa7017c1ff80769fa319443364fcf8a3a11bc24e4fcd80be0ff403b4fcb81de0a7a7e4c0ef1f8f0dec1504fc58ca2195c2d44fc3811a11cc20e443d811a0e4c21e43fb80be03b41fd8074887b10f4235841c9f8319f41b087c70f921cc27dfc32b0d013ef62778673081a1794269867d0ec63eee3e987c49f73171c7dbc28904cd3ed610282629f6719cc2f2840d0b7d3ec631e86610aa23ebe3da87838f921e0a7d6c67309de103426c4fab891a125406546638c7a191c3314fa9821a058a7d3c63d1f4b19243314fa3895212ac0164fa18cea0abc19883089f3f081414282449f3b13b433984fb0946134a7cdc5e909e610d232fc63d0cbd3e6624184871881) (ReplayFast.packedGroup 6 0x477e30791dd8d461eea8edc5dd0bde1072169c2f90cd90b2e165862105a547662168092a11b0fb472046b781221adc84641f384ea16dc0f951d7834a03ec0a551d58ef21f1a8e9c08b050e032a8e8cff51f86473e2f785d6a39b0a2c11e51cb889a46928e4c0530aca08928e3c541238b196c31d51c3836e041409a51c183720c64143835a85470394050429b854602d414d51bfa0261cca8dec33b05620c728ddc38505d2149a8dcc52b0aa146de07f8160a36b0ee425d51b38c6a15a28d8c4a7096546be1448ffaa35b039c24d51ab8ef61e528d4c6410f51469e3d486a30c29469607380a0a34713b428a51a18bc645628cfc6290a9d467625384b8a337129c1e084b8a3330ef425d47238e46404c38251978a7217528cac1df06fd464e20b84e4a3231b743e3518f8ee6144a8c6c3a50965462e0ad84e6a313074428d5187a3020b028c2c11d0971460e29e853b0059457e27a915ea303188432f517f882e45f625384e4a2f7056c8bcc4a709cd45de31884e4a2eb021404185e10b7d45ce8438362a2e307740eb80caa2df128c26d516d8f1e1ea2186c7c5055241ac186516b864e1a028b4c7550ed1459e154830ca2cb07fc1325161810a01fc8b05159810a020c8ac51638f6e1e528b0c485086d457e040807f039a05ea8aed08f0ece456e3db865ea2b314b42e046db8eaa1b6a8abc08701c6032a8aac2bb22a7004c10f5151a01a0cac06580870331453e33f84508d530f5c3548070a17b06d407890bca29b14fc2ea514b81a610c401d86f0a2933cd4798c3e91e61451e14184710c0d45160db810502c1450e26f8fa89f9b011c7e6514181fe06bc0c08160a27f09d40fb87d2a20317b4880513d82c2059408684e4a2770a740648498a27306f4097513781e60a7286dc54721b544d6266850ca267129c27551318e520cda84ec0ef21390e761ce839b0c75415e041827720ad44be140836f22510de61bc8680a25b11b41ee512b86d61a02894c0f3054144260779108a24f14740f55125809e448e3cb9121804e047a88fc3750d0144762f785da8e5f1cbc1b0511b8bfe1a2a88cc0eb0f99445e140829ca22b14e42b4511389da1dfa888c2830539443e06281e2a21b03cc24c510b86e60a047e5510986e60a82883c1c106b50cfe19f80ca85d30a040e090be85cf0ba4173863aa20b11e41f1510388f20f82880c5390bb543fe1c890fd88f23fa266ec13b19b90c261548308a1f741cc8108308a1f30b1c1ad4fd381da3f4a87bc46d1fd143d615f870f0e620d82879c58907c50bce07182f2a1e30e447f450ef8ace089c876c02b07913ffe7ff821ea1d7070428650dfa1be0d6a874c39107c5439e00e821ea1cb012404e50e39fc2089a870c04503d9437e147868aa1b308c4867c2c705f142a61c483d6a0db11b41f1504b8bce1d423afc5ef0d0118b63af862c9fef0b6c7f9c1bd02650b763d68ff7023e156c081863b05ba199c17f4f9b8aca0882225c0e7089602820f9c03903e61f4e04886b704b51bfe04181f30dfd1f4633e873906c50e561cb83950c751f3e07487cd808607b23e5c7c70ef2144a3e4c271048e1c1a3e1c0fd00e604ba383c0d300721c1a3e0c7570f8d1ee607e812e85e7436424c42eb85d618cc17947b1a19e1b5237fc26f0dfd1c1e03f87068de301fc37847af80b6412a38fc6490e3d1a7622f869c8d2b017434a4259810609623d6c04f1fe51e8e03f90a88f3319d48364797809e087a038c05700e116fe33885be8b8319c42e045bd8ce216f22ddc6710b75136e33984da89af19cc26b44d38ce6134a2a9c63f0aa5155631f8554829702040a5423180b608c204ac07f0129096e041825a829b02040a6414f8102053a1ebc05d07ad024603f8090846b016c11a423380b608ca095c0590255024e03f80928f2312147cd42c38c820b0a160c64105810b1632082c4857f190415f43098cea0c2226cc67309b1135633984d4861b19d4186430b8cea0c2a332c63d0cc9155e31f85568a9f18fc2a745518c7e15423c6c7b90f591e163dc878c8ebb1ee43ae477b8f721e123a8c7c90f5d1cee3e487508daf1f2436b46998f621a62376c7b10dd91aee3e086ba8e731cec39c47178e761c5a37ec73b0df91b7e39d86de8ef31dec3bc476b8ef61daa3afc77b0ebd1d5e3bd87568dbb1dec36e478f8f461e5a3c5c7a30f1d1d563d187548e9f1e8c3a747878f461e1a34dc7d30d351dbe3e987908e831f4c3c5472d8e5a1d02377c76f0ddd1b963cc86e48a6b1f0c29a46978f861a5a375c7c30dd519f63e8867c8f8f1f3c33e47af8f8e19f23d4c7cd0cf91dfe3e5867c8c5b1ebc316469b8f5218b229ac77f0a69003634d800c8d331a6400646978d2e0032824c05b209141ce3209072a11f19cc84750378ca640da807c08b201d40260459008852b022c14a4ff7809e3fda7fdc08b1ff53f3e0788fce883b023420e40a5810e0292050c087014108f6031823c883f023420f4423811a108a122c063048909060318240847f018c11f424380c6090a135c08b04d5098e045826284cb022c13242678116099a7dac08b1f6909a604582689f73022c7dc43dd80ca0f7209ac061026901ee02f807a813f021c04f40a3810e028a097c061025d01de02f80769f5302247d441638112058a0b0c08902c10f7e03283de87c301941f04fdf8732)) (q (ReplayFast.packedGroup 6 0x220c15f529987120eaa944c06500be34dc2bc8d289e2302fc78880b103d64a6494d929d1d7a4a24761529d80c204ec72492891c994a6e02f8d31251234d294ccf111fa20be405f80b103d61944060805f001e00741129291252a4a646988ce92502091c8948d12a533018c0308249104a204440392810a32385c3b9877d02721c3c39c82c106c60a9494bc32f05e94a56030805f2527387c67a813b1d254a46031806100be3404947ce2502763a6a788c6511fa2018c030805f001e007417b86691e2234047868e2525120894766813b1d360dec77e824d24dd4a2606180b12511228e451822d123d3c467e882f7018602c4030805f001e00747888cd51a6249bc32892610cd2344c1238cf5044a4a262d3849c9e233f4478880611c920bdc937824b1e720dec09d8ebc9e233c4406180bf0a1a194433484a709660fe49314f119fa2018c030800f003a4a2c7258f11251e0bdc93782491f2a3bcc11285a725114a3e0308e4b251602fc05881eb02763b02946c5ef0c0d4a2e02f8d32a513030c058849d1f1d4a1e484889d045a20726e8cdb71ba23324030805f250b04dc6684dd180c236dc02f8ce69b6f374409d813d1b6d37466e881391c254a0e0f5832b03c94a0641281d1102134561238d14a4ff1c3c1605265a4ca402a46fc8df03a2231a759c2c91d6549f68098774a4f704a446e5279818202c4150527786820c9c1c05275905a49ce10b885ea4e3018c030835105620bd2937c81d0252202a936c24b04923b5a935c81511cf225c11688e6a4d314dc2cd5267801e007411252658eb61dc2931c0c301621272930c0c101620a7292fc2710f5d1a5634a8232a4bb18d431c820ea4b706dc097524b8082492a92cc017003e009401592579f4612da92ac53f0bb91c0e06380b703d51b561c9841c8da7196434646b789be059a004d03b0479000e18386d30296000c00486b68da71b5436987030d6a09640028090a4a70ca434046b784de1ada928c05903561b02927c3a10c7549362708fc2a497038403b5249878e013c2b7524783a249168b98664a48706248db524183c2124c292523f8332067407f8166a47b11dc2e683a1083d48ee8b88524a4731e3c3b451bd864e46f285cc061217148de031823f0046032a91ac7b50f06153a919c6570d1541b6202906d081148c60218078a45f19542d68668a45b18a4161522b8a5a153a914c659068e1a3a83ac67f20e9489e0d991d2a44b19fc0cc8197009202828d7d1af0ba9488e20b84569c0f14dc703443b8f521d5421d519fa0261dec8cf82c0a44313cc3e08790a02317dc29885ba9f4b124c04c90110cfe115270dc04d0149382e32087109b631dec3cf485182220b0a41ec83d10a236c44364e078b4615a26dcc32f0d1936d6241860c9b67023404484e89b631f6c7e84daf871641526d6c0230479355e15d863a9a8b475428a4d3d8c9234ee31e86750cc1333624785269983480438248578a1a1a42428c8370fb604d490f8857011233043f081491c1604a44284cc18c7a021c044832b033604447d28831120b1ed438787049173480416048a18bbe1a02449c5f50d19222e2f087f891071e1c3894881854e045c1604875854e0b02438c0870112066a3f5c32b010e02243f5485d9b9605b469e480f9a8a35441648d568e231c4483948098f6a1c3c83947fb8c921fe631e86608fb71f6c17f47f5811a022428184e88fd7077c0cc47db8fb620c4195921d03be021c0448641243e1a040cd85df022220f442b885d0cea1c1427687108fcf14b42a847e3881a134a3edc0bb004608f409a87eb0fb61f8c08b88708fc7004405781ed243e045c43a8809110605243f1812911011f8e0448e07199a08b4037888b206e21ea3edc0210022047c05d8023047a02bc0f687e70fc61f6c3fa812920361fb48cc90370ff208943fd8217045a386a3f5c0210022047c09a808b0112203c3f387eb0fc60abc160870d0e321fd41578dac901f224c0108011023e02ec011823d015e07b409a80870112228440788b9025236c46608d3b04960dec6da48a191260084008811f20562412449c0210022047c05781ed026a021c0458089112621c46d782a905821c5436e8db309e222826d9cdb30276332a450d02b114136ce8158179029222826d7cdb31a760dc46dc4dad8c9e04a46d982ce9a7736b469d816d1b5d241609a80bb004608f4157808b0112488c160870d244236cc09482c9120a05246df4db39b660c1c6d652238112220c4408149025236b2910c2af0e3241ac1858149120a407e327901ea43f02340449132a43b021c0448198a4370044011821e826b02e40108134a43313e426a52178b0218ea90ac7a90d461832909c7a10f5148463d487870a9d483e00880230449483633a8750a417192490552018e2e4802905c2cf2413197c35387bea40f127422a520585523f8a6afc17302d6357a308c2910c21480e05d80af053948063df865ea3ff05c46b951fd850a081411f51fb809a02828fcc20b041a18ea8fbc63b041a0c8a8fac1fd047d47ce079849a9f173ddc2888eb49d773e2c2888ebaa3e303bc8f7c1b3019547b62218680a3d703bc8f4c1b50195419623d83e087ab09f414e423581f6069402c86bd20d2419434b906f07aa08d28f3c5e7237147967d7865e8aab14b42aa51e3a1063e9a8f0d1630b79) (ReplayFast.packedGroup 6 0x1841f58dff1d793e0e1f2926300ca35bc9558f7e9adf019402f8d2892430fac7c844c3818202c47e343d1a4c20f4222dc13b1c990f466b784c307a2116c490806300c23e0c7178d9d1c493e0e6b783d124023e0c09d8ea49f0735bc90092911b3a0f427b9c8830aad36761258800924324841f483e5018602c4031806100aa1a0448e8f771c823c1c798851d0a32035c1388eb509323dcc0d08427089a117c7c18d9c92430fa41f583e500c6018402a801f001e00747c88f0d1eea392479c86812002035c12585611dda0f240198427089e369c938906e88b735bc26183d11242378c0328f8507ca03040308055003e003c00e8f531c8a3dfc1f680d91ee240042938ee9240200cc34085611f920f2479a842723da113c1388f7d1b42116c951492187a201840328e450986248428e92a8923b030c058891c9f0700bc378492180ca3e0a1e8c4c31ade019402f892107a234a2951d2710de10f4667d805f07ca0304031806100aa007c007801d19aa34046988d3507ce34948008cf503e2149c90086810ac23f241e48d13084e113c06f8271048e32f401c83d124e3049c42652018036003c0c7811e99f7017c68f492180be347c1f280c3016212642618d6f2516248467d506f84e207c41e8c6f1012a0f443598df9a0de08ca67dcdf9084e14741f280c101620194030805f00aa00746948cd519d233d469281a1007e480434085190bde1134697829d04ca32f422f8d1319f60344378520180be33d40318d01018248046898247100148061ba91289cb7091c92f4df9803a1e5a67dc06300be09c41378cfa924335bc224801b001e1a044908329023d248e900887492430e9423f8839105a1c14389874f07dd247e2fc868c923b112424c48258cb249c228cc0c3016210fc24c44c3904a1464451892300ca018c26183eb25464ae448f8df9120e191c32f87b50f761e0c35192af0cae167c2fa85f9124223e62f0860c8987130c473c05f1a69130e41285191146248c31e8d6f00c2017c6998cd518de396c25892b9123e241c25f84c311ce197c1d2806500c61ed43dd87830e9e4abc1f7859f0c7617e415289210f56120c29688f90782247295cc3d3120d4a8e1f483eb07ca030c058849d1ee9209641280c3017e01947c192a30965209628c8d6f00ca017c00e88251bc54ade05f80b100ca07940f58169031a0d743e48da09bef1ed43878874904b34a47c29001104a3ba26f1c06500c63c226b7c0651ade37ea6efc3e524c535be70192b50a320f9495b926307d20fac6fb8de31ade377a6f1c0631bc620961248824a56f4ad41f58e011bfa018428e8dbb0276376295ac05f199507e60fd81f90d354ace32f869b0f654abe1d285290ab214fc48e89210bc6153a28cc50f0a314a9e116882aa5131c4c37d82508a33121c28c83e5018602c402f849d1a6149ee29685e30aa1345629b856a9a07345468147ff8ffe073446d4e5b818602fc02f84b3094e143469948198b6616c429b856e824709c402a86c1209e048c1184519890e0f9440c86650f7a1de472d8518a4cf14ac2a74e5b818602c4030849d1bff04ec72448199cb60fa46ff8819090e0f9445180c30162018c00e849d1e1a3dd48008eed049220aa800c5652031396e24383e5018602c4032849d1efd37fe2438df987ca030c058849d1f21206624383e5018602c440c849d1bfd167638782c48b33167431785989033121c1f280c30162019440c849d1bf1206624383e507d2498c6fb8819114616ca40cc0631bc6228c1e085651bbe092441588190cca13cc8004dd187d23d2a6b7c56524cd346e68d8e5b02e235ba68dc17302d6356a66cc4170ba933161b881ea91cf018c02f8d0100c2335432c86830cae1a1c94488e71a45330e3da8cb98e1e0afa65bc21720e524164828664996b32dc6628cb502da330a65bccb7197205c466c4cb782e605ac65b4125817e02c40f581248d533d1c68d400580160014354466b8ca219aa092c06100be3742091c125024641527a3c3eb07da3d1a788c5e71a89239e16488a891bf195417b866a9147228c468c6510cd1228e95388df20522344788806300c24abc44b88e7114649ec71252af8b4e239e95388df11ce018c007801d1fa2089494a92911d9a0dec1268efca52b0924125929506f63b6a953c8d1254e3c4246fc8df25030be47e848df91ce23447888655254e19a405f80b103d60304007801d252209241259295044a169c46f82a11d49239e46880c1017e02c4031805f001e00746808fd10ca219a447381eb19d2237c2d382a11a26089467a82472501239e030805f19aa40a4937902900c6017c680806119aa003c00e88e7044a33d41238d1306de348c164886f042e2292468c05f1e2202c40318061001e00747e886510cd2234481492af19aa340493788a3044a33d41238d1325630dbc888901ca55f40a4032806300c20fac9558e451e120dc47b5806f255b0b2440548d1817e02c40f592ab017e02c40f5805f19d20304940848711a20a841498d12a557019403083eb1c8a4aa609d8eb6a54f11fc032805f104a205420083b9090a206287ac2a721e94a9638787311df30a4c1b348a38b42239c24388a29d9321dc10b88d299ff0194031805f19fe3b241268ef8a547129c28652a1842e4a72473c5a10b4e239a94fc2470492344a94ed1e72537))) (q (q (ReplayFast.packedGroup 6 0x172c6404177905e05dc0bd8d8122b2177c042807f0db61d4e3aa92cc8db7458421b8d8910b505ee8ac85df010a01fc36d8e8502f619042ef808501061d4c3aa87b70f524afc34585c50b8e325a36dc17b22b2109c2ef885b090a45843a987b7259505ee2df91590bbe1ff446c817b10b6458436d915e82f745642ef8081010a01fc28f852308fe070c21b86db02f536068bd9159084e4b4442d8d810b7e4b4442d91590c82177c042807f123219cc3d487551d0b10dc6c4c47f0a3d3606040808500fe020c6c4847f0a4a36042e285c71b0e060c7394d819b1211fc29281dd0cfe01fc041868b0d2218cc3178353053e3a1419192d31b1618246c04e858102021418c85cb1d16182473e4d898102021403f8f1f0d1648cc34886330c5e196443183531b120c642e58f9f1aba39a47438e8b0af246940738e85001e489423692269b13218c33f807f0106177419191d125a636246c58d8508d615e48ed8d7b00560912969c5dd0306149423591a5002e476a78fc07d0102021403f80830b8a171c30085ff1e3e361c73991a501ce054c00780caa5a316fc8ac84270bbe143c24291610ea61d543db92d125974afc34585c725954b4632089190ce61ea2965c08500fe020c2e285ff1e3e46b46c34177905e05dc42d85df22b245843aa92caa59f190433a87a8a59b19042ef87a90cea20ea965c5bf0c8219fc2ef87a90cea219441d83410d221a3c2e392c98c660c72308c691070217d43084177905e147c29181c301e207640ef8176a58f05ec3fe4177810a01fc2ef915908fe10dc3ac86df084e020405192c7022205dc3ef52c78102021403f84b5097640ac7d4843d1ab94b1632f87b70ea54b0e08882c48eaf13e404080850eae1dac8b084d710b64b062818854a57f190c328865f10d545b60ef85248b7f177c8ac8641010a020c8b685bf202217042fa88630c4e48cc27c86710bbe1ea47de875510aa4af68b092bb8a06216a95cc5a10cd14ade0fe823ca2db177c338864122d945668ac85f11091456643085df109217bc43291590a5a1e543bd92af10054ad615882eca55f085c2a852ab89664aa63188668a5470d04346528d868e1b4a938c32f0da5497e13f8242a4a3009c0098224a46b403c19251ff85ae09028eac1fd0481458e20e9100a253179c2a750f9a2c6197a873c5390bda15aa851d1db0bad415630a9031a3ba1992804c0d70009398631c82f08d2b11dc14485d10c0d0016002869498873d6c7b485b71e2d24862f085e90bce310a093c12723fe398235bcd3512423e12086c10d0d6d08c60f8827904613f1e0dd91b69f0713c48184f7d8c760e54798c54300593c7610290088447014c11144e3821a138c0b34e5b83023ea2096c105025915162f78545082a17526f6c92d1292085c4ad43358cea0cd26f1c08101f6069482a4d9d8c8a14ac91a865e9adf030c060928c8247048c6b7806100c638949308d9d1c5d35be030805f19a91bb635986ed043935860f88e5a923b140c29248e7a3aa146a37bc30f1ff5049e0b9816b1ac1048e0918139024d08d61b3851b0ef21cda093c123024e06ae08884ba832318c431c82f4824f048c0888ded00be04dc67480631a02018409383711a460b2425a86310c720bd4419412787ca35bc02f8123022237b409b8ce9035634c422e88e700c6340406080bf0162015400f800f03c605a40c886811f92158468983c904e2037c213844f109a32f4093807f006e1bda0c8c16908ba018c02f8d0101f2030405f8055003a06440c28329197a337c131807f006e03540d28d0704ea07dc82b823521f2348a0d5c05f017e02c46f1891d1a5e498c28e86811a6644a426081e3030a06ac66f4ded8246017c6f681391a3d37b60308e369bbf0e2c85146ef8dde08726b7c1231ade04e46ef4de3a05610f26efc06500c2391267dc1910d01241e13d82751e3920761d2919c8fab18c425a45198ad2119631a84b888c3003c87343d18f7619921bcc1f104610bce1948162835713a4267890282470f4427c806300c2017c00e837905e633ec7e381231ade11944738d131a62335468080df04e20f9c2608d250faa40049288cf5209e07c412382310592348c28f80bf016233144834123824601947c28de309f2018400e8f7f1e6a39141f68f7120023ba428f92b72551048e0318061003a119449083e907d63dd47868e491e7240040d584c101ae092c77687d500d607c492f83cd02450bce1e884f907ca01849388ddf05e60fa428c8dbb08c2390228cc3d105e613041f2837924e2377c1f485191bda20746f74ded89820f9427c92011f062074798451989f2018c6f284611e0d0bce03280631e1201940308e4507a20de49388ddf09f20f9403282f31bda4524230d2011f050bce1e881ab24e2377c27c83e50186019402a8271027637ec75b92010d0224747b882f30a3236847be846122952076125881ca4e30f44032806100be34a49388cd4a4034804291527189822132894c68106ee148a7e3c065256a130e6fd83eb1bf90de61e884c306f233ec1ba927886f319fc27c83e501860304058849d0a460de489444c380be130c68f80651ea633ec1f283e91e9a3e0e48e868099f7019467d8f531bff0fac7ae48e79242239a261c3d109f2130c29183e524c63e0c6ff890780c2017c6748d3119aa144426089069bff) (ReplayFast.packedGroup 6 0x2e6e5cd84ef17114eae7f0821ea73b1954158832927394ea60a293a785620d4418f53a585620d4418e53a38c924c5a9d0c7510e620d9a9cfc5f50c1d4e7618f831d02a6055c777cf1d26953b9e32b8f7c9c3b3bbc70e84c11dcd4e6e27a84f3136d1d9e3b3875d20154e662f48ac8a72f1d743b3534388ee4cca78fc3271e3e4d0a9cac5e715d94e4e32092e715d94e463239316a71f4b0430d862511714e367d887b50c5232e29c5c62125354abe9578664a71313d427689c6a70f220454553858c4a0b029c1c88323714e0625184d2a6ff085c4f44c3b987613bc2768c40987731642798c3aa6fb0bfc1bf537b8cb6150c31d5379842e27c24e8d37918b213c44e8537989da13d44e45377966613bc5a3537580de050a9b9cf1d06394da631a863126d14dc6191831f050e09929b7cb4909da2d3a9b6d36d12da13c45a3536d89da13d44b552c18c7a4b029b5cba309da2e725f3c4ed09e62f9a4cac4ed1279264e4c984ed13294da611c859ea4ff197c25c87b5022249fa9b3c3a523c94d9625384b320560e4c9b1c05107914d860888874939b13cc4e6535f8a624cf22aad3370aa9320e1d28c82a6bb0ac41a6831ca6b74d6c4dc84f313a14d6e27b84f51881358606d8d60a6af4d5c27984f513652fa6088902a931f263c5f484f71329263e27984f5131d4d6627b893ea6af30f427b89caa6ab1e142be5353a6a62ccc27b896ca6a713cc27a8966a6a3129c9a7c053009e12e29a6c2b10caa18ea8cbd19704c94d2e09782f49f7713b47dd46a18d42197a9a4c2b1064947962f191e524554d1e10b89dea6274c4c32f4fe59fca48aa8cbc53d232d4ace15392b2a68b009c132534386824b2299ec3d3267905760ae835509ce4d06318868ea67b4cf432f533f8e821eca99ec7bb0f1615ea99dc52b0c8a3ec299cc2a70c9a1a6a99bc88305894cd60e888e69987330c7d353338ca21a2a998c6450cbd029602580a4a65f0a9c15f524f873e493a995c5e326554cb619382b106760c7a995c5e5158d4ca60e687d0a64f11ac28f5325895e057c2735323842e46e2990c6330ff94c7e235841ea63b17ac6ce531b86a24c6632c868ea62f190433052c9a5921a3a7ddc2a709463eea98acfe50aa1330e1538cc2a6271ed43b28f9ca623194c2cf530f816e1092986c70505820a9c5b2530ba55e197a984c08d1f4612cc25a8393260f046c016530589f63512981c12924154c06212846b08b14bfe0e58996893f145424f865ea5fb045c8cf52fb8052109297cc3c323094bde07f811ea5eb18f431f8b58a5e74504291506f81a641ba978c1cd090e146a977c331202123ae09188ea918f048c46352ed903215c2975c63d0c822232974c6470cc1463e3b2918ea5cf179c74252e5804e059a971c11105814b8615382c2a5bf12440655091a122197a96ec3a108494b6e1a886590d254b6632b85370b3d40868108308a5af19d43209204a5ab195c2cf52718bea49c287cc64521f22362969c3bb1c0d4b460db810502c54b36078849ca5971de428d52c79986199278fc3411e3d4b063a8877f0f6a404c8c352bf8a56179c90852bd8a5a325a95dc12920354abe2ce87b4a37f46fc1b347718ec61dc292dc017044948d60d78380a44f0074060826aa3ff03140f551f1893e19928edc7790e72146c3058366a3a30f4c2bd519783fe15ba8b0c59f0b2e16947f4515f818200b28acc48f0a3d450e1e98dfaa0af0eec2b74df79bee3e9a808d1731f4d1e363c68794a01f06bc0654ff984220b1243cc12310f13ed6102828504d53c7e348868f0cae1a52745c3f50b3e16aa743c6510d1d0c3633a830c9d0b420c33249258bc2179c4924e5b839a239a001c27300051f4e06987d29b13069c82b471f8cea1c7a6c0c0e900f51a7606c869c992f179c9574c858c6e48d2639c039012931c614091f084b309dc12c4207840e47fa48cc2831f9115562f1855491eb041492d48d98bc240423d1c0cf0f451ff61938ff88f8317b48cb410d8376043237bc2870ded1db60dd91428ed3173c8074759850a3ed236dc4ed09e623d20bec17d0db602823a9c421083e129c1c984b88db7005400b82650192107a002c579000916fe0ad84e889af45ec21044378102020c8b3417d816a02dc132802b083d05ee23e8289019505de417817702f61d4c3aa87590dbe16fc040808509f21b6c21b84d7123205f43fe92bb0eee13e48ac84270c82177c040807f090a145c3d481c311b231c491280e7190905f6040807f022e05f23abc4850a251d4e2df8081010a13e436d843709ae24648ac85df257910de2df91590bbe0204042807f0ed21db43aa86df22c210dc42d847f0a4e070c0ef92c682f71f043398855105e05dc3e0817b0db64564213867f010a01fc04184e111b2325c639875701461d4c07180e506320e0246cd1590bbe056c281875322c2216a3e0c82f0c82177c3e08757905e05dc042807f0bbe456421b847f08720e948b0885b0102020c29384bb096606d483084a71cb635742e58d528db7456432085df0db61d5c3e346db8bbe456441f86db11b2216c33992c09907044425c4c8182c603fc25c48d9a2c21d6436f915f0fbd1b6e2df886509f2456432085df0102021403f86db0f521f143aa87630872135c1d291b110a91b6e339867502f621540ad883a82f7020404280831906)) (q (ReplayFast.packedGroup 6 0xf041de832916da125c9cc83a507462ccc3408561165e3e42599cb47167a2ccc5a9937716aa2ca4206864709064b1421a4b2f890a121c5914afba3622d6c7f793c5275e0ca41d193731c8e2c0c57d8b4327952c0e328834123c6407423e850d01724f9a57dc78d1696125c9cc8b2f090a2cec57d8b4b160613ec8c78513081a1dd43ae8c6896872d6c1948fef0ca2328c1694b3b96762d0c58b840d195a4cd2581d30316312bee5818afb27d62be2597cb2f16462bdc58a8487260704a463b93349c8f125c5a38b3d16662d4c57e8b29081a04a42418e4726064f2e09893bd823612e29b9c421268711d49a15303895212ac21181311c8d2d6e8d88b5a9ddf2cf45aa930315f92d6e9e58eef07464dcc3c68b5b1dde0e8c7d693bc98d32d0c5818c69278f128c80553bd8f1a2d2c9cc87f8a6e72d2c9cc937297db05145f64b5b96b62d3459c93ef168916f629885f70b794dce9bb8b5527a61fe25a5c6730ce22d2a7d6c6490c8e2be2651c63106824f7c8f14c69969613ec5a14c5f818209925d2c32916de0c7c0d9819696e318f4742478d89e613b459843a387461e345b6c4a722f6056c28493c909d51e361d18329170a1e345b883a307820ca41de8fef16da31a4340856117492ec618f83210116311a5d2c1111fde125c5d28c3b02224e645d84bed89f24c825d8cc5f0c822ec47f14ba5a7324e3c9b98f9096db125c5b682fd17da12147ae478d96e20e8c1e0878d1551224e044808b06411e361948fef18d204445d28341273230ec62f878d09f2224a5d2d3d327322e9433893cd27c931a61a084b50c62478c3468c69180311f47eb4b7187460ca45b88b858d0215844684b7187460f1c1de83b7078230047f7835d05fa0ca49838423092e4e643208f591eba328c9b9867d0f8a1c5c3b18b8511d6311c7fe802702622dc408882c1176318ac1538bb096e338dc7f7835d065212d42508bb1277a3d0c7d6835516e14ef619782c9063a3c747814b85970a4c5a9b9c4f309da4ef25c2c6490c8e2e5c5c2840d171d30061d183b70782108c1de835d092e4e646008fef0ce22ba417e93d31eb23d7498b842b15894c1e05780b903d648727fec329188e00b40ab93709fdf0ca49d3815706524e9c9b98153025d31a6194819d032e47ec0a98fee988f0adc15c802c9803311c63443a3a3620e8a3abc4f30ead2dce2798fe282fb0ca480a8321016a05f43c7c1eb03310e8e5b984f906521e3c32888a318024f1c9f484b9023a046c05e847508f23f9c98383a298030ca43c78b730ca23bbc9ef834105a51e3e3c784b297f30c8418f808b0c664f8a3c7d3af16e613e4777878f065212849ef832f06823ff45b6864118022fe47de8bec9ffb4e6432084bb02222f9c1538ffc9fc719047f14be785821c3c5f35321a642478a9f8c34106fd4fb61a0937ca7cb190416088b9202630ec62f877e96e712cc777863123c60b4c5b94ffda7a22e7c3a88be78e6240925b9cffd09423bbc3c7864116e62ec461d86412732317c3bf9013054e06ac1604b739dde18c48f18ffd0f1e2db49a0832f27c92dc60a28b6f832e066c07181ea96db4e643208be716da19249f6866096db2f9c5b88b6d16de2dcc9f7c48527d54f969f281d120214f969cc93d1173e4f927d6caf315c23eb48478c3098bf19cc3388c5e97632e845cc8b8d176213ec7de53ed8ce619c45fb53eb881a463a9f2d3170c8e2a025cfc6730ce22e7a9ebc6650f6e4b1c312877ea7a313cc2768b86a6034c0422b53cf88ae039c24e4eef86520ac41a88659274e0c740a993cf04ca47e4777931aa79f0d44158831d01920a2428692da8f1f0ca49e893cf094e45ec0ad8509097213ac088840b275e107c0159371054a18cc16087130f1e2ba495c8ae711b22b929e7c329279e4f5c25c8111023642649b993af27c9316613e8264912731646348ba71882103415382c10e261c343c7876311b2134c63386270cae224c2dd53e99fae143490e93e783764ec29ebd3cf06524f7c1a08eef0c624f9a9e7c329279e4ebc9eb478d8c820d048f18e8725921a443218657189231646348ba71882095c2fa878d18cd4f5e25c811127ae4f969cc864115ce19c454282a705821c5c33e93e515b14f3e31891e3279e4f9e9e882d315d14f962778ac48f1b0a9c7d984a30a621e329f1c341202a0c849f0c2890d194f4e323864917214f469e884b2a6e70ac41a8865926e60bd29e8d3d31dde4f429efc6390c620c7c0dd93dd8a1a4f6e23e868ca7b303242864eef895618e4318832906a24e9c18e81bb1ddd4f4e9e984b2a7af0ac496d83510cb24f5618e87690c754f4e9e793d1897604446fb8a84a79f0d449a051e386821a3a5d2c641187e315c5d2867309de478a9e6c6410c420a9c5cd8660988f30fc62b8c4709de19cc9c853cb89663ff62f883290c6a18e48408ffd279a4f2c22b53cd8c720ca42f8863521023ff4254842508d611649e5c18709751f2e24284f30f954f261e08393083d4f1e15b853d0c754f162d392aaa31f13ec8c78f9ca78704449c753c18bc22b7a9dfc5e115e54ef62438c04a73317849cc53bb83b60e029dcc4a10c564b8a9a5c33b05624d2a983c6350a7a14ec98384b8a76f128425953b58b36165c9d9c47b1fd14ec606281c120294b4e2f892d2a75f17c492953ad822222e2971d2e30971) (q (ReplayFast.packedGroup 6 0x5f41948b33219600749b892e9030212ec1dc91d0a5d3149c24791d18246210a865c661214b147c293850522e13fbe29685ba9f7711dc8524eef89de1f42635c01d04c9316e0948e369897432c8eb4b9780de33d25c7c50323152d6e2fb91d096af0ca40a98b5a96074f943e24afd86520d540a9831e8f1f0d4c9f0831c8cc3124c24580ca874718e4a14417d82fa0e8c571817d0746198457e84ed0f1e316a57ec3a302fa198462583a3160605f43308c6b0c8e2d5c3c79421272a4c5a3c7c3a3160605f43308c6b16ae2e5ca1e46619fde0e8c9ca83a302fa1e3c57e86610ce22b6c54384ed27452dce31e92e8968f070c047819c95fb1984338817d07460ca4253815b287a462c90f93a709d60a943198509271604443c782c10e2e1efc57e8fe309e62d1c99e8fa717152d1e7d388a495fb487c0be83a32656217c99e478f82fa0e8c5394661874605f45818aee82fb1e3c5738afd02fa2dcc296878f0cc20ac431f8a8515b251445674afd8cc21e3c0be8b7305620a9457e8649168e14b4338863f0cbe1ed43d584a3167905f65b9878f0cc20ac415286390652056c8c584eb0a124f4c9c5811111721984158832902b62fe45818639231613ac5ad921f0f1e0a949fc8eef065e05f25b9cb0315d21e3e3c7866116e62e3c5cb8fbb09da2b7a7ddc6610f1e2dcc5c78b9705620e8c9ca942528952e5e15882a50c720ca40ad918b09d611d49c581111172191c3248b96971f1e3c5818af296e729dc3c7c6610c661e3ca1c8fba8f1f1e3c5b985e30cc20ac4a218b8f09da4e42a21c78f16e61984158944314dd1e3e33082b70c720ca40ad918b09d614249c5811d0d021e3c20f801f26111e3e194863902b6462c275850b243e18cc99e844701621e3aa20c2a51fc54fe690f8633105a4cf27ddc32906822fe48f193f90d192dce58194410a5a178c3388661056218fc5468ad70c9e2dcc7dd8ae096e72c0c43688690c660a9431c832922f6056c2758509267a4e2c565811116e54e2e25c819b088a1d4a863c5e32535198633090c715cd320e8f28c83117147de9c58550a18f513c8fb86610bc614b45678647218e27a2a28c4a30ce24aca798c5411e61513e3308b0315d151360ad831ea7830e949db539389f21a428fbc66114e145761d984b8a15704448fb4661a2ba19849e090ab07464e4aa25d3a315154e4e27686732725457633093c12156178c2768329272213b431f93a7028a45744f2821727ad4e46339939127462a02a22d42d211d198653b8fef27821984855544394da298c27d84a31f4e402e3d9875b201519867d685e309da19cc33043d187a215429e0cfef288642aca1e93c1171f511433c8b8f0c7e2b7c541852d28930a9c95988b909420444a23d367097151165c79425262d510ea1e8a6ea1573fbc85551f7874a12ea855cb0323ee51042768673287618fc579852d151a42ac56b5441960629e2a1fc1d10252384a8fbcb0323ee056c57051f7960647dc570543d82b647de194831f094e45ec34391f6971f191c3248b8ea877178c57943d18f0e0f423f3c7e70cc9504627c85f50d254ace32492b29f5f18fc97347e79f5e1f9a330c63f0cc145a60e88ce90272385a843c363210e198a21ad16908694cf60ad84a7282213ac97c933ca8730ca40ad8bf8a86f1e243c187390f3a0d849f9d3f30c1d50d652284ef14a950ce74394130a19429604690a4a8630be4335542f842e279aa16c145032d239e24288e6a85713b47f14883842e220a8fbd1f726e14e562f093949fcb19c47f2533d8826311a581c32916064cf2a14d2f90766311aa13d3b90f554ffe9ff861491074cbc44187e6a84b19cc3388adea5374a6c3f354238efe404c3bd82bf0c52154285ad0b50c2936c66d88614a73f1d44197879d273e4072a10c6730ce2316a965c1d12595507e074819ca83b0a2480e541b8a622baaa0cc70f0d91505e298864d0bee5056116857ca827407423e8e86a8230ca49b88323094e47e299ed33d25014c162769304a81f11d4286540d88ee493c21252df89124b7a91cd2390b7544ce0ad9132a817103421a5409872a0f22855c2a7094642aa3b3c4a309f61d9c8475407873a0f8aa02c28d0011500e2b48053043d2d4e3238b52a803169c46853ff8d461cd28aec64722b94ff6064828910ad4fee1499054a7f3054c23e850ca7ef042409853dfa7be144a932d2650a254fd632b868ca7e717d49f7c32f20394fae1498aa0a72f4e5c7ce471d88161c729f4d1dd0c294f9e23a8420a7cb1d8c26a53e38ce619c461c53df8ef21e929e6c4f9065e3a1a9e5c29313cd4f1665693b1809a066a9d7c4a309f6402a9cecf1d26e70b6418e4b0397f2056c581533d86a24e723cdc7410f354cd6554829313d12fe61a08bf8a60711d420f52c5851a08f2903c2a71fc547860ff8c58a38b14dc2b64ca38652328a7fec1d106cd2fb62698bed09b1391e53f85e51515328e9d3815302ae328a656c1970336038c0504ca3a37a3c7432c934a98d314dc8e24c5fa3c2197a5c2c5f1002e026c1e2930096db0a9c32482cc80330ca418f832100320adc59d4b5b81724ec25aac087011a02bc05e920696a714c42fb933c8033022400c8bb096973e4476185111f292d0e623831c9677317c7fe4b338112008c9b84afb825e0baa1d1c32907462e1457d43a395f6) (ReplayFast.packedGroup 6 0x1c6434882d1046212f400f423186ba08c413c875b0246030c06084c903f21a6c1c683d70e8a1d243a58729209e0cdc1199073042e14d42da8606846309e4030805f0cea31b415f8337049207c46fc8726845f216427d84ff10d213e425f863d06ba190c030805f0afe197c3d987bd0e321d6c3bc84c907a608c415382d1241615dc116822f256619d433c8c6d11720cdc01887270d5a01c409e80d90a3508c632186590cbe1ecc3ad84c90f6a1c3c31e835d00c6018444f88211c4a190c03085790aee08c434d868518fd08c6030805f0aee1a6c63a8c6d057e0cd412486f50461208632c86310c4a0aa4448832723161f9427a88a116e51bc606180c10b8a181a2bfc85909fa13ec27f84f9097a007c032806100c6388c32c889f006b08b4410401f80ca018402f8cd300c6388c32b86310186030405f8055003e006c27284e7296e3c7c0b081690afe181c20f9227084e110c21f8447120e38fc7218d49006a0364378457f80ca018402f8cd300c6388c06180b1001e16d420b85cb0936389c0508e431a920364017913e897f21fc25f886909f2190c32f87bb0f661e2c38c857f2982196443786571112190c16882cb0c520cbc34885f50af915fe32186571112196443784f9098252f432f87b30e321eec3c5857f065e0d0443982af059915fe34885f50afd12fe32c886f10fe01940318061298212fc0948e22897f21a4a60865910de21fc321865f0f661c64805862b097e0b42805c87f0c8621a432c886f2016197aa60c65910de195ca5fc889297b08b440354bb88fe1002434c65110d152e632c82fea96f02fc00d916b0d020cac0b054b58e1e19d415493b90d3552ce1578331059933fe1488211048e33faa58c4650add381e1de8e06a95f164c7b24fef8bc63fba915c5e3245542062f8908098e7034c63952238bde488a97ac64125e941be02e906e9e2318fc78854ad8ca64ae2a55cffb28c2089c14487c0a37f46fc38254a989de1dfa2a0c5411fd1529e328868b051e3a1aa52c1170e09528e0218076a94304ec722549f8cae181434653e9a7d2197aa4ec14909a9451e8a38690a937141429154999f061b6636c8704a92f1a34144878f0642042c0b1549583c25232a49c2a92923045c45c548f850647aaa46c34b0692032aa45c3490d1a0a0c83a53f1864e4fc2a44c1cd09ea1452a43cdf11a3e04e471b5485808e01e2a41c5d70eb2167aa40cf271dc236643e48f02a8ff519c14e547d810e023422b410f8c6218cc087537781c202823c6c78d26ed14ee29d83b70ad1000e0698002a2bf02ec8af45918b2218eaa3dc32b03be0672a3cc65b0b352e966238ba4a8ef13cc5b95475894e12ac0b34ba5974a00b28ffc0b523fd51ce0d78166a8e30ad40b34157805a055c5d852859dea34d41248f129b6f13cc4fd42e385c618ea664cdb719ce4a14664546f87821162a36d0731521463e276918e979f0edc92c4bc9a8da2f3c2778bc8a8db13b42798bc6a5cb4b94131545f811a517aa35c1c1063d4e460ac9390a8d309f4133546784fa0a0c2eb546584fa098aa25c5390ad6512ca31c0530ad151860ff8268a80718dc1009402a2a706e40b34f37804e454a785cf0b1a5e092c79b545f872600b2a2ed45b1bb2332c09d8dbaa8b7516c66a813d1c2d516e09b813919d151661cf841ca8af12e4318863909563e8c0fe913985e244e41764f339a3e3c9c1258f029e5f0a2c11f415182a2065c0d8810e9a23344479783e91e65514e257815928a6515698184eaa8a71394273841f02b23f9a9f6c15509cd2e9608d8157174949b60918cef10293b1e2608c0e9beb4fb46fa4cfd8cb63bdc31d4cef99fa33bc9368ec6a8a30bc4a27c1090c75512e29c85db212615aa77bc2b32895112e026844a99fb33f477b544b856a00b2696ccd7098234b27b2c28d047d3d0e7908f6f060e3a32633cc6716dd1a767ae8f591e063d0c7a98d1f1eca39fc13d8579034e1a72a21c15909d533f6126824719f950f66908f2904963c12a1ccfa3005a046c25a54298c720bb2186c64106194fb69f68e3ca7f304f468553ed8272348a77bcef724da342a9f2c2bb07294f8608081030c754f4e15a82ec98cf06d40cb4a5f94be08b46335391895e139a99ec5e9234d2bee1818afaa5d30a4c909433f96420a4c503433d867a0cfa2dfd18b0b7e432e256841e9ee70a0c3464c8388f2101a599c43f0d010e8e817939084bb21a4436825d0746219e31c84b284bb4ba412e48379ee60afa00cc32900321a042f9817d06521a040ef8527089212cc31c834104b920c60ef832927d9006600c8b330c7212cc418933d05620a9431c83b9106e47441d14837906e219c3248c8290632ccc31c84b31062432c99ec3292679432e1dc887907452dae5ee812916d52cce0be8329287a1a042f98b3327224742599c329166605f457e825d06a6432a9c8c3b9091e40b425d84a90a4e147c0c6938b9fba114a99ec5f30d014cae0ad84ea98d73c9c7ae86091ec92cee25483b3096516de2d98594803305f419486810be616dc12e8639096a12cc97c83b3089200640c0852684bb05f41948b3315fa0c74635825d05121a3431884b325f20ecc59d4c6b98d6432a2dbc17d06521a042f9835125d218e418a84b323da112428f868926560bf478a8af31eca16dc7ac532b8c660b4a974c35506a6))))) (q (q (q (ReplayFast.packedGroup 6 0x4c4059801300ed0e66239839907c51fce1c99302845f17b411747ef80b2016c16847e9882e13aa3a5c50309cd1d1614682428e53140499384e48e4f13c4a4e471f8e3e18748fb471fa71a197a38ac4fb23451c4632092b28deb18d427384eb07424c0a378c47508391ab67d184b28b7313c43a8457f80a6517a29ac441235913fe51d85f7147912fe2bc8f54897b09c4804433784be05f2056c05701590b3e81d8240859b03a4293420d84ce098c10685d484630db4340422f8a72175a0fcc34705fd007e00f884c81bb04ec70f401f803e03740fc8641054e08bc45188d11fa213e434782311146216425f851102520cbc451864f00ca018c030805f1c8a33547128c7b059e392425e871b24c644bc3d585a51c5e15dc1258828846302fc0588cc4845f037409480dd058e018417f8e3683f30374163806300c221e40948e251c6e0bfc46885a5297d037642c80c3017e02c40fc84f90a1a228c06e81eb00c2017ca2d91b1094e0b34412823110f22234439902d077a19d443e822f110908c611888db118a23ac0e88705205a1c54480877909e61452118c1230cc614d43de8779115e22c40e8902d04621452166c2fd112a074475640dd83f213e445180bf018614340918859059a225c45686630f7a1de4253902d01b90b36451882d104a007c0318061068e0bd431c8123059a13fc45842cda5d6216416688eb10560cdc8d844ff80c601844128347118a0bd440686630c8e0a943da94910f061c3c3f4832b0d02177c97183a5077a22f410b8556866f19d41dc83bd120224a427982170bd61c420fcc1f910b202fc05884ff066e21bc914887703d6074425f44ff803e13fc8f19229112113fe42c84fb017e02c4030805f0036003c0f5945d023e12fc0e888af22f6233a25fc06500c215fa19bc859066e007c05f80b100ca018402f84bf09fe07aca2d853511b607442bfce1709823ada29ac647198113fe030805f24521a3c45683710c8e516c66044bf8552048c4688e87065e12fc27f9029112e202ca0085a5114a4a8445444ff91a20aa446394010b4a20444698ec9253a235225fc2a910b202fc058806100be0d745f381eb22d10b363238be9198107e600f80bf016201847b0928b1c9604ec76081eb06e21a3a0f4c2c705fd04962f49220803f007c09282cd03d2228c25f8659115a216405f80b100c207e225fc12503d2228c48641e9824a07a4328890c83f307ac17e943e83d319440928659003e195c495863105f622b442c84fb123613e406080bf00ca018c03084bf1c663c0416481f906b6462c3ff81e91d5112fe031806109824a9c710433780ca01847a984c11c6d0b3632888da824b007c16688770cba190c32c889505fa0a9c9d68124859b196432188590cbe1efc39c865d003e02fc058806300c2017c0e8902503d60d9c17e8ce71d32384c12592ac83f301940308e3109823cfa02ac4f30ea100d60ad8329063d007e00f84bf10d2216406180bf006a14343438055059a52dc32186590cbe1ef43bc87b50e1e02c4007809d0fba13d428a883303f221d2166c67f006a1a1c42c864310d212fc32b86590cbe1ef43bc801f017e030c2868055059a0cdc27a84f30fdd0b3633f86430c6618c406080bf003600742f78265063a0584275840b08860b34153927e859b22a487c88aa81bb1d5c44d405586561a04321865f0f6a1c3c319863100aa4cac06e8838846313cc45a40dd8bbe1c3c31e86310cea1c143a8811109e6211c0918843077212e202ac32b0162003c27087fd10721c14088819b088e028201ac64310d2216425f86570cbe1ed4390801f0c6208c401a84e509ce52dc0a286f10d220cbc19a8838806b190c32c865f0f6a1d94058800f006a0cac04e8055113a227c44887e50292423a02ac6430cbe1ef43bc80dd0a2a02fc00d81670f661d6c15388b900aa0cbc0fc87f7278e1fca0fcc06300c205ac0b9880e81bb13b427a87f680ab0a9c321865f0f661c6416787b50e1e41da01ac6430cae196432f87bd0ef21ecc38c87b50c7a13fc19786850a6a144c28a80dd006a015433987650e42190c317889d1122128c7ce82a906121eac20585b904ae177445540558ce61d6c38c87650e421c3c31e8055054e0b34167857f121223042518f9d211e1c148398309098a07e41c5845f007a09d46f1457f8276019402f8d2b0af234e201ac89f122e0a9c01a82cc8a6b13b442944ff8cae1a4427f84ed09e61a046b788f289ff190c32f87bd0ef20cde28a81c324c20e02118c657064e0d049648691018603048b585c70c0d007e25f885910d2007c32c84f90c8608c419b84ff02521f94410949089ff22743f984fd854e524219bc6590c8618cc05f801b02c61ff419b82a909fa52443f944fd89f604a444f42318c86196432f87b50e4213e4195823109fa227427d889e89fb13e432186570cbe1ed4390832b04621e4c094890309da13f445b932106824b24a5b869104ae171c2fa8d6f12163ecc47844fd8c8619d445087f8866f22dc27d88ba8463196432b8631231613942738681028a1bc4348832f04620cd40948890866b0aa41854231913a1c7c45b422f89e617ac5b9401f897e21a432186570cb2007c44e82a7250e4824168401f8cb2195c27c84bf10b221a431e864309fe13ec27e822f1152245c153866324161ed43d9832f0e1e) (ReplayFast.packedGroup 6 0x164c01583e2a21b11ec1f1423589ea08d2759cee31e0a09246904e199c323acc74e50fba1f607440e58934a1f728b40e4893e8217042c0b050ef81da528a876c0eb00f5426e2e88454a107128c90c502589e6239a461c6750ce2230a805c4850a3523f6046808b01120c9431c84ea87af17c447e4127824e0f5a488c117271d23f61e0947c91ef244447e84ed11ed244627784f31221402632e8302a00713e49144e51881a179491c84d29b9f023404592548b2b18cc31b85949b9713d49944dbd864e20f26d7c1c9022e373a42ec85d1b79359e6b38e5102e2372a22fc45f1b5d35a627a8675039a4e8268dc1711ad1074e68d81d29cb713d472d4fe5817602e441e835a9f6702bc00881ec9f3b022c044835126913d8604580891e7f0c9c1904d038cae14fc68142c3a5120b0a15dc02b00520aea232c3c108ca4202780c6710bca13dc3a84eff8bc6220a76fc64723c93b4601484ad108f13ac42384e49d5319ec6784993932613d42788bf08a03103c28084e49d33022c04691009cf34e244e784f118ad3966338888a9c870ab408a82c09c7f060c2754e3388163fba718c4871649389e23b84e499731e0c65c86290aa5388e9bf8ae29c4318a415f4799842e1e62709c15b265938362f3871e9bf3420c9984de383be148a6eac27104651d0e0a48b268e7b1d0c39e4dd38bc63f926e6c65b05e9372629f85d69b871934a0a4dc19e0a38e41648f4498bf14c42fb8c5e9b7f06d40d7932086370c6c3b693d49b5b1d043864d6f8a7e35b62fc85d69ab319d47e04d49855243ea6a0c39f09ba109269fd3e1005934e617682f1037a51440974d2b8f76197a68bc34106f934262758fc709c9340e2fc859499f317d49464cf3802a43b2678c2170e3d33b62f883c10ad1339e1818cd78bf24a32669c0e903c933161e084b298ff11f4a474c758bf24cca5b7c47d08ea4532564c1bb28d528f632b85f90b2d28ee51d8d0319f128ee51d824b04923b7a51dced1049a3bfa483c057120d24ae15582c0920f016402e8cd291e319fc0cc48c18056008c00e801506522d0a174d33305d24072458c64709f6400a020c04126ed1f8e2188ac887532a64532821713b9024602884b28017128c3f1400781a6002c00386f30d621bac0488c73043a13dc2f3852f07524842452c5f10ae1223607f810309cd22260b9816b1aa121a63189428901b020c0408e78800b119c00247e18c0e11f43474709851209aa376c64d045a52ca373c46d07c11b967718f29048e3c12371d48d0d1d1b8628f80f10a451ad635a817102d635b235acd5902e639620e9c1d31a8105360a68d3e87b7005c03b43d79a8637240b68dd886d737040b68dd283a737540b68dc2829b36fc0b68dcc81bb2a1c10b8a6281a300e43768c72815736b4065400183860d7428780d1101a0f5c47884b10a4e241c07b800106561a040a680dd06d60dbc13690c90f9202ac35a824d0dca074c0d08cd7199e0fe42b085ad05b20a2c004865311490dae40688f1120e00040e1832b0d02148c04789031182149c22487eb01ee11bc0288381111a0ebc1de80f30be60a74060828304fa50e42a385dc829b159c110414b83a61b943844001901a241c000814b01b903de51d8d1e8003143c1ae83d70386149c2918907000200e406887dd0fc2024417486b50dca074c0d181a11c79000600089070386149c1eb880d06ba143c13680f7029603740558951049a0fe466b414b91e2014489140f781a22034478890700a20f5c1ae850f0342074c37186b12192448c06e40018386203447889070a4e148c1eb850f07ca053407b83db000103de1f2846f00a203441ae8869111a0dac193811f1f8e009c07b8889033e074c37186cf029628eca328d05060e345a0a6c1c301a2203447889070a46149c02883d706ba143c21e84cd09c222240cf81d3023e1b8c07b86cf0299000613683e50386148c29380d106ba143c00084491256037486480ab0d6a1b940e981a12035037606e8cf48157034486487070d6a02ac37281d280030f9402880d106ba45ac7e3811f1112009c014819f03a61b8c37386e10d621c2c8648b6f000222c451e426d9c5e04ec689400184c609a4a55826d051200043e08093084e0f2251eca3d18db04ec7154b6f80de3cdc67a4a3d99da47246844a3b827638da35dc243047e0b8481d400180fe000401786bb19e2117c679492b80a243ba494c0250791245e05a849892174f8408f49099fc24062483c1c311e2426c291490386560662479d1f904c523c640681c30a4622d645a945c918347b445ec47509c21b5245dc1b9063244f245bc4750da922d60df84b5095604ba458c26f052d22ae8fc8294915319742d9436b86d621a2452c2ff0b5e161616b82e10b0a18ea44fc1a31c19226e1e48029023d22361ba88698d02112488643d7838621a42918169101a0f5c0dd80ff0a06058a1ebc05107ad0fc61f883da87af05b40b4811f01fa22221c5c38b08be0f5a444ccdf02763842434c869096922162f38ab890fb19243238b7690e702cc063849890d3070c0b9816d02d2148c3b68dc890a70abc185484da16646f417f484783760582419c1bf026520ae04180811aa520862af8222901f00ac01493e4901b070c396c3fb0a4d1ae639686b8850b0814142823c8fff2dbc0d881968fef03a40f544738266)) (q (ReplayFast.packedGroup 6 0x4d86270940ea04f013c81352e5823e01448d85169863202cc05a92e49cc318c47304f51a2d24d847b846a98d523d42a87c11d02363cc2a86c5f1091e542e1dd8450aa130a2c121499b839607444cd51f1a3e240d211ac1cd0469402e279900aaa0f0cc4a7f53a185264e82a82c6390c62478c26f87fcaa0704a4a614bf9864e2fe2874c7b50e42214a83dd07b0cc5101e20490e9080d19be2d2866ea45b17a491655018472083aa7fc2af203d53f609780fd021212d28ddc32b23764652581c4f102922c0aa77c5f523bf477c32f542d822250b2a32c53721014fce1f393f2a86311c48f7542386ae1b4a9f9c52b0af54d86a328f7ea6ab129c9a890e298e71b8424c851e822b080c2ad901880b736741d293310f6a52d43d94007848e07c402d803900fe1bcc00386b10dd61a5c8648c7304360ab427b85e9022a3f8a99bc50b09d213940dc86310d25470627484e5227a18c431a91e325b61a4c8e085dca53743d4065850b0dc543d6284911a9e5717e43ac85dc8f0b196489c46238652056c656426b8a7e150c13545bd831e0ddc0f3445f81de07aa0e3c45f14d204440e38a7d0e0a1c3438c88d1054e2acc3278129203e0b44197901d13c208b455d85a129de17e4442821725362af222fca9108be27822a8c1291c61117e0e385512862154422f87130f161e1c0e38a7d14d216f455e8623282e2aea311c6530cd116f68738ab9042e479c3d38aba8aa3117c38986a30f0e29a40e38a7d0aa21684a778885042e325c93d85570c462af42de8aa1064e1e14a11484184c2083a3d3c3410bf240723c2c3a50ebe2ac427791b1156916f6534829327e643d22a8c45f0e1e1cc438687190e261e2c37d8a69038e29f41538abb0b5a08b4326941705a22af42f6916b15420a4c1b3813b04a5117e53481c726c229f20e3c1c70caa29a4334811108be1684a7789e1110a53ec10b852d0aa22af439885f90da64a34197878488bf2aec32a93e102222784918845f0e261c3c35187310b7a0cbc1a38785a0f22a822dec9e1203a17d48148aa105263be430981c303a211fc2938ab688bf278432a870505822a4431482a50c420d4498d901d0bea40a4550829b21320a4c13682f51df208ac9aa8732842b4cdc8f341c794d2071c55c81110a5253ec4f041c78222071c31b86350caa31a429c853d15762af42fb8215154253e407e9099245108561ae89e124620a6c1498cef1eca3caa0e3c6370a5218d4534884105ee2a844f0829329f62ae4634853915762af42fb85e10c1e1e743cf87a70e1e1e4c3c2873905820b1449588d90b7a073c77c83610c420ab410a81c704ee117c2bd54fb842e4cdc64b54f985de0bc4145928aa9ef0a2c12254f58ac216b2a79c2931e5153c608b9206a9b7536c34754ef8b42169455c54ed8bde494aa75c34129b6478a99ec48526794a5e0e690b4849f1be4398824f06c208ac94b50718bda41c268bc21728451ae61938d16875700ec1d586b90125508e3209422a9d34dfc31a87e880af016402b8140a9cf06740ca832928e9539609d8cbc906f0aa441b54e3894e105c68484b8a6ef14e49bf85f120e2488c0ff804b26ed53862c58744a9bf195c28286030d1553761dd88a4a9b70dfc1be8c7f0d1953661ce8fe8a9af0a2c883510f816a443aa6ac6570d1d437e86f868ea83306640248196a323013c025819a88bf021422f4f838efe188c2a74e97a3223e0a748c0ff02c53a3e071809f8092027a718c117027e506443a44d38a2a1dc42694ce581920a0c13e90a2967b38c459e4cd98bde3362671c54726fd33866708ce319ca092474b4ce3849a091c6714ce19d2233841258e8ea9a70c6408654d1808a01e2916c4850c1915463c1870f245a1542a67c6411f8153361a09412a9974cb48de833b020a47f417a54c9878612e2a63c6231f6153160e48117237d530e332813f0d961ef2183cf451e2e0c1c74054c18bce33c2a5fc45908aa0e4c21254bd9e3a3732179c2f3063952de3238acca96700a400b811ea95f2ba42428acaa3d3023423a91e8a95719fc1be54a3891e1162a07c1bb281d52760dd8166a8e30ac4a38548f8c6218e4177546b9eca175a8cac32b232951968b483ed1a51513e195832702c150fe29f85390b5150a647a82eea82b07346468e5a886b13bc2f2840d086a002a9f2c0f71d5916f62f085bca78f17dc306538d822233029c4c24d07dd4dfe20b911ca6ef027405a80e7200a09929b4c5ef02f94ca6073809ca64f026c1e1845685db18dc31782eca63f23d49a451ef851e47ba971c32b070142ee26790ba888311048d28017263d4ab6043832925594ace07283d4a55b026c0ab52a788224a762f7914ca51740ec11f5289808e07b293fc3ff247142a622e83e7215141c629c856e8b2303cc838458f8b1e1642931cf1d06494986159936926f5495614180cb054211f491442e3856a04241715071850641c291cc0ed00f5489e8fc826aa44314fc2e8859681b30e6c25c40ad81b202b26a0c4dd2146350290cc28d08f6181a90bc24d13c14826083944ea0a3414403840eb80be03ac06551f7820a04ba8f6c3fd290947260158fe8a35b11d46a050d381be09ec12583eb0009068e39183348297434c1af81a30295468e2c39216a2d345a469283eb1ee945a61f383e91a612f4e33886730cea2f4a89fc47b295e) (q (ReplayFast.packedGroup 6 0x521c0f18111031a06040b480f71bee316c43f40f780c2017ca43811101ee1e14182882510de557c71b8d991cfe42449858c4b21911e1603180610f0a21bc43f82eb0cc60cbc8b9478580c6006c40887050582224415287849023018c03087170e1e1efc398866306c6227419782ea8e8301947e892eb0e8202fc058806300c2017c9f2948701ee07ac0f1818f0302243434085df102222b41758e61104a0cbc816874b118a240448d86751ddd20460308c5a8e831d04030805f27c91d067e888eb024601940e18811112e21e47d387bf0e72330c1b3821105221d02408c06100c60bac1978123210e23723a0c06300be49b2032c8c700ca0304058806300be003c00e874111b619ac2d3881105420894677474190ee1d0446a8065018202c4031805f10220a849988cef0f6a08443879073115e228c412889491474cbc43b47418e82019406080b100c6017c40882a128791d0606080b1001e00742d1881105420894032806300be33ba032c06510210b2e2f093c6818713c4906406586062334463806511465004469903711aa030405882a10c96030c28188cf0ce6128c43b852b0c7e325c3c0869b26720aa416540c3918e5004031805f001e00741128ec91dba33dc1258ece80cb231c03288db0ca22044061900f11a5030e06188d50a56152c27c806511b64ccc2fa88771d92325c3c087890e821c5c6e190730597225441288ae8187231c032903711b5019627c80c311aa019446b82cb0bea48ca032c06500c6232e29f859b8bf24b52165c0c311aa231c16585a311a6204429688cd0bce018c030805f0c8e3ec48ef824d048e33fc2608cce8597030c46a865700ca018c030805f10421664934859b0bea234c4928529119a191c6968fb123be093440840c389f2191432f87b30e32030c2fa868b0cb22254348832f119a01940308129059615e4722485999b218d48c940c3919a15cc06080c32ac2181c322865f0f761a8c3c584f9118e232c42c917f098215ec29588d30bda1a049009198a2ff231c0308e4d0a46147c0e183f90356530a465c0c10186181c27c922d09f6232c8bf88ceaac3197427c868b0cb20c029d8c24d1a014d2e1308322a28b01449d841b7894e3ea2082d145020a470c0db934aa9d70c9c1a0889329d550fe32b943f0bf248cc87e859eaabf191c324889caabb5234a6d54058c8a192450a45958c6e18cc31c859b280a1652aadc5d50bb60a244795559850e545a8d5c487090a2ee2854c22b05a114662f883c10a31403e2d386689fdf505c3cd860e9b6b17a46da4dd7a7c212c48134d718a7a07f42b54d67a45646ac7f7485d9c4629c239ec73d10b905b66b3817102da375a6b3cd4302d635c2186c1490619353e044900e8e7b359c0b9816b1a9d034e0698d9701be3632069c0d301aa3c921d6cf791f0a0f9c7c8403b886600ec1f3838921521cf41d64d5d80fe02146ae55398c7650c626e847528b10bcea3882f302cd42ee1af8f289c7710a485d4d59852624b23a3c5e91ab1017602e84670e8d38d671a8e3b1c594d6631d92bf895e4afa71dc6091c754afe256802ca3b300dc0b891d89caf17a4a9c4e518a4e06d428f4e1589de14c42fb8e509c0b1a3c29194310a3d317e33984ef257d227e3228c5e84eb031c20e425b89e64d620fbc1f704ea096a0d3c1a7034a06840d48e56834f227c0cf81a71c29227e44f8e0485e70bcc192417b811605ea085c1b9062e042aaabc0cf0009127605980c709392026404865eaaab0d047adc3270639310e84c82f48fc73d6c6cd8f4f18861f8a69fc05f008634faaa9cf69097e3c12aa8c6350b9213aa2d7c5af1ec531fe3468c7f0d1d41a6041826f20d13616041807f1b09553e1a092e2a0ff41fc12a554d8c6618dc2cb543ba8762bba9c1c217270632daaa5c21120e5552610b8836aa8f17a43e255458cb2140c3474fbd89f23ef294ec4172539550e1ab949eaa8353642cf553f8956047aa9eccc50c6a42021ddd0e7077616c2a9dc6730cea2c22397c63f0bce4832376c3310e5e1bb26e9c63f1ba552fe33f94be97cf0cc45f35539890a1852a9bc4f1182d54d62fc914c925300444945533822e2632a98c117130954be1dd9070aa5b11dc20e479982921e62a95c5e114ed54a6010811e9a2f179c68b55278a4606c437055258bfa4532a91d48f05163982a90c1710005547e0d381a51c7901c61f280708db313c40a481170db205e2370c6e103c6148a8c3c3630e621ccc38787b7230d482e09b920a90a70cc4429551d8c6e53e2863c2a9042e431a704c5e7148d336e72a8e090276336a58ecb4f12de073458e551b8ade0fcc2b54bff93362ffc0e489ceaa3326340e889a2a47b48f427255178c6618e4913551589ea3f8aa89c40d231d54461d284b8a02b224c80a4f2b8a7e3caaa18c0f12861532ea76817ca8a70ad4a654ed188263b429ddc32b2775002e277800aa24f06d489353fd804e514a00cc54b0031486606293fc8007069c00150b78b26486251ec0f3216d208629f8a3c8a6b080c410446b88d614d2747c18d1d1d44562f69114905701fc4154e8b9d1616caa4bc353292d41be123906e85bb013c16e41578652055aa28c2b528a14f5e32093d6a2c3194c8b054538026514a9fec34927f91f4e13787d282bb142c0ae537b85664dea06cc39101b1503e31e86411699) (ReplayFast.packedGroup 6 0x31c0dc81b312363e8c22688f0871b3fcc17e838d24661a2c2d486311ece3da471c84b919e6410ca7b8f551e0a130425f8c12871b1a14147891b21bd07d65e08c2917c62cac1548c110c8e18f447188e10246198c3da87b30f7e22e4387875b0e72044c08c9073227a0cbc1988b7d0cb21a3c27c85031832128c3d584c5098e07d41c69077001a3be4377513d918e0d8288dc8070cb24cb491494530a0e058a86dc34127ba478a865c6332aa9245e6f190bd0a4e141448b50bf83c2149a15cc76d02c60ae49ea50bd9bc6324c2838d66900f140c4034dd781ca028a007c00f1bad42ce007925682f7003c0bd4d4f801e353a852c00f2ab9422600792bea10f003ca754e05801e3812813c00f204d31fe0078c7ea073003ca87500f801e46ea801c00f25353ec600794da9f57003c8f44fa3801e48ea798c00f1e613e2e00792ac8aff003c2bf4591801e16427bec00f24a93dde00791ee99fb003c67e4f71801e460a426c00f10991b8e00786e285d3003c17446ad801e1ab25a1c00f168502ae00780aa9def003ca464eef801e52520abc00f02ad2e960078ba49dcf003ca2f4edd801e515a19ec00f06793b3e00794388cc3003c3304ec9801e3bda73fc00f25bd311e0078c469763003c5d84e61801e3b9a72bc00f261138860078f7c9c1f003c8594ddd801e474a638c00f18e1376e00791569b87003c8b84d99801e45426b6c00f2179359e00790be8197003c0654d2d801e3eaa016c00f005933fe0078fa299ef026407a4ceb839a3be2667c2931cad331e0e4836699670d449d285c72039329e27d907a992b140c8c94c93801e429263ed4ed003113a6281874b219613a2639cfdf0b3d220e17b89e114fa220c53448d385ee234a625c29313f1233e0918965119e2bd2469c8d316f52d6e7208f751eee3dc47c58ec6933744f42744925801e45b42c8874c9237003c0638873247524365948cf1146d24060918b708feb0a4c51b47298a061fd463986310e5123ae007865729be1b8a46ed0031605236e29f948291af0cac3af48d58bde35b2469cb29146e3bfc61248cf8662372a466c6471821231e1498a38918b0a4c51f48bb881a359a457cd0310423f0c79548ad8c625164a18911a914714fc2fc85dc913b195c48f48978c8a1fe244ad46721110c4600785ed24a63a6429c875f06224dda42fc41726fe22ec2744311a6fe0f14130831126b120b628186350c5e13942e6881482bf171c34841238246057c8154827907218ea400c1cd20150b2632887f482bf048c25382c91002057c2818b8f02ba1b820afc00f02be048c90f84a7100212cc0288393188e20b4194815b22f6209c984482d801e048c90f84a709660144400815f0726311c164867103ce3234a8c882d082e4d9429c863b0cb241f463d81c916d5057e09184a710024cac275815f25c920e600790da905b266c6124827801e2ec4191868723f11fd600785030fea381440ac5030d150d4e1a9880b8c021a32167c29314690b26091880b10020d0419395050a12142c40a8829104e1e9c328901d05ee0b3c099882d0642138488085ad0442329c63e8c93192a0b2406e8a0a905b171c3404829801e0d047b094eb0d724fc431991eb04be5552413c8010682205465988270bda16a47e2891e904f45ac40048158ce22af2405c80106821a4419392c90ce219cc8b585c7183a201e78f917c900319d454846a5882e17bc8c984e91f7e12bc0b040ad890202b2230c3291521048e3398ab4817f1a9428d40658bf248ca030d4730339017e2d688d0803f06bc0c081e2803b197c8ee8db480374824097400f80ca007c007801b003a225405f811f03be227409182f708c2018402f9291114620042d28815112e4a5481c480180ca007444a82f70246007c007801b017e047c0ef92911146378c27c8527113a018445685a707f212cc2508801100e202c414926f104e1904153864f0a56131c63d862c9003227400f801d00ca003c00d8895017e047c0ef9291115a169c230805f252a49d467a40bf80ca2254030805f28ba0dc400f84b50c720ddc05f81df036e0c7c25d889d0d0215842ef83a5100220b442f9549107122b60918065003a0bdc93548a3803a237481b9286913b234400e48959fa20072448c53116b5210e13d955690230a9c9d6401d803a20023f2c3bd20e11f762f580f68e9b0cac3a6401d8246007442141e98bc22dc2060c757245a13e42fa868a803b007400f40b18be2542a00ec1e9003a0304058829d00ca1f740ef834725c507a60f4801d0fca01940ef806100be0bfc9f240638ce61fe200ec0c101620a740b4801b001e0074416821f023e204408b80629023003c416801b02d2047c8cc927280c7018c02f8ddb198e092c6ee41e983d20194007806100be521c00d93e503be047a14cc5ed0d010196032880100be0a6467a881124f2344a14cc2991002092c93c889085332004060806325223b347e588111df9019600e91d1001e089414c80650b4e0c0a448c80100c63b6c1248efc85330074007880100c6017c05880c10532087c51d487f8faa19a243cce9519d6092474e4877899a1072437c0850102383a40ac5a5102920960948e169023018c02f824d048e34023a0c6450e811e163c1870f1c42325a3a0c5e10bee477a07bc673295101963a08065017e02c4030805f27ca)))) (q (q (ReplayFast.packedGroup 6 0x46521c4c4b506561a0425384ab00c20a2e22784ba80c301840cd422380b20a2c19586810be607d424b8169044618c431c84a7095222b425889f9146e16a41ef8f911f0a3de47c68da908520e2406a83aa946f22bc795943e93f3047408d805906561a042f98497030e3a3c05080b3016e04bca6c850d00ca2d6c2d48f911c9a3e147c68e8d1c763e52111c28b00b20cac34085f303ea047424b84b319e6395c1118a3720fa0e347e28f911c9a3e344fc8e8f24963b0c09d8d34946f01641a3928d113a3d942d99231250a27820fac32b205612d425d84ab09520f240fa804d00c127e66d4842d180604a45ba491b9206454c086868e92031a3c600868c83f307e41c248e7a2fa454a145c05906561a0435f86310516046c08e872903be239c8b685070d0e059c83a890301ca4892473c873234a238e0b3890285170caca3d84b923f602d405980b705151afe19586810be6077c35f811b023a239c471850702ce240c8d2852691cf140c40a85c522f9238e0ef916d0d1e46948a989028d7f1fac195868129161afc28288e28d7f1a2c48d85ff0d7d238e283828a91670bfc3a6481786520ac41a88afd289a50ca183d365226501661838fd100b2494c1948ab918fa17cc65982f8893f1984649438789f6127a183caa100b20e1c0be83070d0a22144718abe8d0b105c8994307910a048c342863f102e302c1838c268d0b22140918c291842302431e8306870f0e1c63e8ab8870f20344428685157e19041c34685901a221434248b1874a1c469dc8710901b129c5c747e7838e12ea3f1cc23254228da1c6c4b50966047440783c880b3016455c822114d22a440e385e709760e94aa489e085431944702933280b3211402c41f5a28a0f2202ccab925ea0a8427c8059024607d4253838d17ca309c60f85e70fc50e362f384a711c507d602c84b5022207d45e28be5165a309c0e888c5237d07d60fa865900b22ae425a811d022212cc1c683c90bce0e54152880c83eb016425a811103ea2f145f28b2d184e2e0c1548be683eb016417e81f5157212d408e811b0222179c33289010f6a1e0c38784b30b5e0e944078e61245600b41e482a523f20b044598ce314ed1f8e0e884ed1a891f5627688b0860f074481242a18542196455c92f500b21f54183838d8bce0444091838d094e238c5e28b2d184e307c154942a871b047432c84b3074a0ecc764838d0c750c1e81584bb074a1a2c2f38123060e2f9460a8c27183e074498247d595724bd402c85e70faa04443f1936522f91f8e09186850fc61f9a3eac5e7205612ec3f383a50d160c1e3ea85f9060d238e0918b7111c32adc2768ab491672ca42768b26902f048c5b88ab109e62ada406c1230cca2dc43da870f05821ffe59484f316451f9e0918be51816309c61d81d111cd1f8e5b8890517911f560918b711b3a308c2768c1a898f1c7c3f38a7688d317e47db43878cca1edc55880f715690c1e091866516e21ed43c1922b184a13b460e42a185fa08362d98f6283eb3f147b1413591ea1ffa02ec2bb29b10166150811103ea017409a850702360164369820d051a2bea106c135054204440fa805d00b216cc28185070236059c097850506060bac7a28759041a0c1c5d94059854204440fa805d026a140c283811b02ce04bc08e850502d20bf42d98f451c723a0402c8b6b01f6083405a949f00ee440c6908f55070e3da423384691f3e09fc78b8f2901ae3622234cdc11e0a12fc5bf438785060a34144943d060e2872106cdc31d5e0d7c14d8f2883eb22cc477890510f501760fa81350a0e141428184c706ae032c6e186890542046c0b3811d0b66017431a84b119fe149c33080e728b223c410685db070e084492e82d90fc50e1e2f3846880bb141c2828357019603346e185030d121a1c0b3812f115620343ea82e505aa55347648eaf1e0a38e47b49103070e068413d84bf00ba3d523eac63b10724b747d2940909651a160918b2d16462c9c2778b70898f04d4150811d0222141c17e94d706b602d414080770b6650f450e89f9120a28fa150c8450b660a8426386d3026a14140fa830304420a6c7a28ee31e521a141af8eaf1b8612d414688688d0b4d1c58944c78faa0a8417e81350b661a14419868d098e0a346e08a7c8d0b022404583071165131e09a82fd0b6620cc2828dc31be638e409b8eae854304d428385050d0e0c0c26383570b660a840ee8d812172521a150ceaf096a18d4a73801b24960a8471c44c7860604d4283850529ae3fcc1ad80b5098e01ec71c8df302723482263c6890d0e16a425a84bd8c6a18e4aa04469957e1c7c534438d8a52153c3c387bb0cca2afa145c871096a370ca3a8196826b0a2ca6a868f0d2216a483286310cb20bf47a28f671eaa0e3471c8135026641f48e180c5018e075c25c819508963e8a1c6cb6b09822eec1988b7685170a2c1c6818f0a4a43bc2d9830304420a6c7948d21242e3b8a1c6c8450dde3f943ea84fe854304ec690428b8d02131c2d98303071a48c4145865906ae13fc05788c9102e0a84a79428b9a423d9c86f835b0cae1a14064828b05020f847b48f05287a3ca47aa8469097e12f21c6c871071a1bbe32c84ff9c0a1a2a1c6c871060616cc34084c721be0d6c1c686570d0a02d414582810bde3da403d943d09fd1afe7d18dc30d7e032a263c0b9018a) (ReplayFast.packedGroup 6 0x546444642cf805e093c0ae8501085200bc5e482ce8a0300bc4d58b57134905760ae85030dc110a627b84f1049e307c2808664859f26944638c28849f093c5f185e7176600bc4c68123162654cc15482cf0e0a1c343b184292a2a2f82214cbb311921b041508bdd17be13e42518726859f2c4ca9985e70c7e26340918be5059e245c96042cf8d822f7421487b50cc5093e12786ef11a2194401781230e5e48bc5bf863f171e179c2db82cf094e40ac8d892e5074a04049f091a30a524074894832f286e372c3fa42cf918a0b3a397d2810ddd16de0918bc112362efa127c02f0dde1b041278b7f0c7e179c2db82cf09e22c9c5ba8a34859f179c31f872f0e62072447782cf06cd23be09181c91d2e0d9c08b8c4a91db529457a48cfaa62481a127c651130a26943f689650bce0a8428394fd250224dc1498217196e552438783a510ce093a2dbc1230b6e28740e493a0918b13d4a9b484d99fe12d2377c02f0dde23b431f884d178a309c46289aa909b23b401786ef119e23bc42684f509e2303c60b8647205604446608b2891df18fc09192e691db00bc57e86ef8d8200bc47689510dde13c460f8b271d5228d2377c5e70c7e048c3bf87c50f6e41ac5968bc511de305460f814909462c0c42984f90dde2e0a596c5e70c7e048c3e2906b26621fe430f86210c8e52dc5dd8c1302922c0c18584f9065e5352476c6c1005e048c4d28c2918223064323888511d313c43fc488d8b663b0a395c11725811b06253902b0e96140c9794481a056140c19cc88d25c9073e27884f7180906b62f3863f060a048c973877f0f8e1d4447688e9184e404c3bc87310392396c81a8dcb039e0d9c24081ad04e61b04596872b11020ce2280c7bf0e722ac40e4802f06c62ad41978503094e14043a58c9526361a3ca6a86910c0e470c53e8fc5221e0a3470c4bc98c7e048c9738abe969700bc4a8499d89de26724d1c6571e6218ea48dc1cd09ea179c31f8f11279a1f42467cb4b0c7e048c4d587ed1346267c97385e70cca191c21684ed0f6a26843c184a71da2233c32c8965120a0444a6484b91d920e9431d85292251233e21689a30c7e25d448d81111982233a2d4c1230f8e1d442d487790f3a0cbc80e8e870bea13e430794890fe92e3e4c2898d2a32259449b92a5196d2dfe5e08be3134a2cac51c8b75852653125b5c9ab16af2594a608936918b179c4628d68969718fc0918bc5109a4b9a57ec12318522f8c4d28c210cca073427a87bd0f7e476c5b848c79822191c0e488c72121246e33287b50e420cc44299245028a05bc4d184ed1342129c3f484b926ce26a248bc4f517c1239e4ba84f516f521364c284f5177d0dce2fc83728d7f25d42788b788b6f26142788bbc885b10b427b84f5180d16a609187510e620d8c7e0829321f510ce2429214885b268c279899c8853048c4c685b917bd0dce2a28fe91a05024e2f7832d0d01016605b80c703c500be02c802f06823d84049954f06e6407402f82830f4e42f40be437380b200bc049954f27e20dcca6594ed1bc6149c5ab8505092621321b9c059005e024caa793f106823d841958307122e0dcc08e82a31206054ca5c90da86e712ec0ce804d0545024e0ef809329960c1a049c34103be076c0ea809303024c843fe8f3f0c6605ec3464093896a18c486d402f80b20cac340802f012608841b981c707110e360ed81d506e2504ca4f80ca871340ac25a84ab00c10dce110844f0fcd088e88b837e80eb043403a40cf86e631fa049c02f0ca20164049811b044640a41c684a70712033c481438980b200bc32886bf012640a41c684a700be0cac111811d0d020a8c971834b0712143405b80a0871331d42f943878a5653ea111c02f0ca201640ef81d520523f441c68371094e50ca0f9c1f303eb07d421684291b2507d67a484331b2907ce6cb8f5708623d2a067c10d22a63a1a049c1f500b100be02c832b0d02088c2f78389023616dc0178631094e12c448d863103b6024c8d68fcf08a5024e914868f0d1620f41b88ef70c0616ba017c05904460e2408d8afd06561a0401780930cb2195c7e2907d0966410c7c284491c9a033c343937c819f2d2c7638f94812701641118389023a438c2db802f12060cac90e811b0d0217bc0b484b30766110c016903b23f201d40dd81670a123fa4049868d06fe0e04141860726f60bfa049cef70d1203340498f3125a9024e2d48f8d1e263e5c6d48ef503e63c8203ac8e70d1d00be2db805904460e2408d811d084e0cac3408169228201d41c386590cae3f1441e907d0966410c7268e8d1a6a3e146d483b30886241c04080fb019e00bc0168f8d012607bc6ef4b5b868e3f9477b438780b2088c1c4811d21c645042db811b15fa0cac340835d02d212cc1d9844309d60e1c7eb80c91fce11f481d868d06e24424a404387838648a455f8ab3156a2adc43e84ed070d16de02c822307120cac04390610132492c5ad86310c6a2dd42db868d22220e022dbc059068e3fcc77b868908f216dc5b54b75a4521a2c371907d0c062dae2d4845b9d86116c69a4b5b86561a0422784b295fb0cac34085ef03be0eac481843f22a6059c57e850729a910fe281891d087e45f257ed15302ce03140638a918a0e28fe3038690946f454c0b389f98a0e1a3a1d5c7eb013211348b685050a0e032c77b948b2972)) (q (ReplayFast.packedGroup 6 0x30363028596980f0d04a6a4c0398064d5a505c5f1141530166028c071271302627689b0980f13bc49e4c0589ee13c45214c03980625bc27a8b4e980730048da81111bed30065d184f512fd2f9e5c584f712fd2f968a3838097c7123424a8ef711d6141ca4f8d2c97c311bc238868a97bb191c3248b9297b30ee422c4bc9877e2ea602784ba837b06fc0de868e911319243228ba8829b05344448d1b1ca5289e33a8671144d2e563228b94978b18d49de8f70978725f46619352971312ec8fd838892fb25f427a84f71711096e12d8a4509ea24e25e0c017013925f64bb84f312f9273e9cd89ce928b292c27b89449493250c27b8a48939b13dc4e64b958c8e19245ca4b6d8c5e2db25dfc91b20552eee55884ef1569042e281810a97670bfc8ca410b82161a3a15cc3270cae0d045fc880723c61a340dd82b8970f13dc2788b86971f270c27789b2970713c461a4b81a02e112ca3d4b7f8bc22af25bec1df02f92dee06293d896f319d43388a9c96ef23d4a3882f496db18d4281923d10292dae323864516812d7628280ca96af4434882868a969708bc88085ff08392cb632c8c4324512cae025804f03392ca60df82f4964b1964377868d051a0bd251cc3b714712c4e2b6863509650bb631786370c6a53e407e812f018a06f41764b0786fe03bc14e4afd816a032424d436986d21a0251cc537078e234a51ac4f109ee30da29ed1fd28d50bb629e823f05d928ce1e38f7093f318dc4fc4a1d9a3e37c409e8eac8ae35344a42857094170f048d98cc493f3500c2b549ab84fe1aea4d2c659274a3c7444249a18cb20d644fc499f875e3b3a02ac5eb00a92676015925a931b004c05047498cea1d224c2d17908ea246a4bac1d50656055449bd4190142240a48dc4a71a11245e195819c921b0ac419d817d11d923be158833b11db4cb48de92d12979239e11c8cfe91cb129c31d48dd812200b2469ccff19f90d3e1ab80ca869b0d341a780ca8b330ac4a1492628a8316642cb84790a81024604884b4919f23d4642446d88da5362466c1c1019523266968c92918f34b485f80ca918b48a423e928c913313b4653488d877e4612442c2b106a24c6c17a850711ea04bc9a28324910717a407b487d85620ca49d383510feb23d417a47ed8c0a180c06547e3823600b23d3c5e920491e6633984ed16e51d263388bd88e870d14065472f9d9218ea395c4f516511c9e072874c839f073c4ce89a08dc30bfc7b146df8e56254235fc71916d917f65df84f3177105be0b790108b6f077c97145a983be1fac8078de28aa348343da44d58bf617f406544cb9c7a348c09d8eb0890331cc8a64429a3f209a2164c63f242106b627a87f880b714ac322863d00b5051e0e892ee805f051c5a584f5005e06b42db82c9156d05760e58550828f00bc0d68429110a051c240815d0996135431f81230b520cbc74384f90d7e2ada2d4c1230f8a19f438c871729fe2204592415d82ba06b42148885028e1204265865123c613e409185a90d7f072c78845a98ca2421c59488d3054e1e9c3f144d58246233c58344cb824653c45954481805e26944b281231a2e24da0a3c147059305740d684291fa200bc164805f29be0e2c442848109961354197901d0bf2220c55e44d5855e135438d901f164a28cc3cc8c0c89ab0abc387872111021d0c185438b86823d841c544cb960e2eec50e82a711023bfc3868bc30e3217e49f7901e8903537c32882c90fda25944cf8937054e193c094821707162614aa490731dfe0e9438689a909661c642fc90a909790e2e15085070ca20c9c1a09497019607843708526828f06b40ae805f0ae60b24214835d005e23944d28b2b1822306415082a71102193c09484a309f21c343b187190eb64e0426a901f05a2132c1c58149028e09e48988748885305740d6802f08521204280c50112a1120616490290d7d10a6214815d035a00bc44284810c7e16a4814812316f62bd40e581170cfa1b7c0bc81450e4e2d74a2087fc8e4f045c09192048b5340a44ba448182ba06b48148b7c885305740d6802f0592017c8148b7914162df44ba889916ee2bd410b82a1022e128c27c94fb058a14b43868b810ec61e9c26a814916b906b62d481ad005e2dac28085a9005e06b42148b6b157e13c4240864909fa2c9a214c5a9035a179c0ae802f0852254427a890d184d10a621492290a061c9c395c4f115691c9e4d589651d5224da214c8e708521afa370c327070203cc6b38e0f2196525a2d4c1ad02ba22143708abf024618fc3d487870cfa1c5c3e287630ff2187430f86430c92191c89483a523621c9c3958bbb064e478c27c85a927521352395c12311ba23b2393c1230e562c9a377c7e10d191b8644281ad0c7e00bc09189ab0ea21ed4331899e835b057401789a5035a13d42788c21183210a640386c0849f195c84341ad98522214214415d805e093c0d6815d17c6048c5898d17145105764c684f509e22f840ae8bde8b6f269427a84f118420b2460c45a98bce048c43e87f88853048c46687f8835b10a401789510a0200bc0d684290b6e18fc44285a912a116de0f389a5184213d40e48885024628e41498cc70e621d4414d8c86885306b44688fd1049e194417c85ad05620d4498d86d30a0e0b3e2c594fd05e906b6017824f059e10a457e81ad0a0313d455b442983ce) (q (ReplayFast.packedGroup 6 0x4d7a40ec81d132125de5c3897709de25ea523d061013a124c29341e98ce207a2515c3a5087528a69e88b9a943b197c4c8c7b50f6e1e0c625498f82222072384c48327f50c563198709062a1a324b4c67f2961259662a84f1139524ee27989c0916319742d8488b92ce13bc4b54823894630ea395c72b12c9206e32b810b0c7520665e08452901b0e64200469b8ce214b42a793c10d351fbe4c9919b131d14be40c88a4894b129ca2a9178828f46d4817902d0772123c254851f0a4e41849c5414182822a2c0a086490cbe051c3da870f185229da0a3c6490cbe1ed438784a5028229dc99782110a5e21d408884650f7e1ce43db865d060218f48159399028e292c07b8a588a5f05042978aec8e23179c53044a582822ab2215c217265d06c608b842b058905060a085e114f6276c33287bf0e721eec35182930e82183c1b081b1151111ce162813d04a910ae1268142836317d43f74151842204442324141828206c432e8301053605441498f2682a3192432f87b50e1e054444089d882a3192432f863d1ab224bc3ec874102a224ea0aac1cb1551050632e830103620504149829b1e4d051e14988751df2044409b813d23320a6c71684731a1505064ec863d0c92197c0a081471cb21eec35187b50e1e1ecc997887504220444232842b094a13bc388815513d9129640d84a514811c46526882302a1051e0d886490cbe1efc39c814705260d841b3833103a205f454b414783621c440be81468e23050432e83010e2228744f2442ba1f20b2c21589e28e23192432f87b50ce218f41de8c111b6e168c29889ec8363050453386490cbe1ecc3da870f0f761e2c0d885e10e321a8c1538875265e0444108919908ca2a845528aa30252120c16882470c2906c6324881313ee21d40889199145228ac4488c08828305040d888b10bc2192432f87bf0e721eec351878b0f6a1c3c3888293282e331c3078d1b0bea195c6dc86a08e2325044408a02828306c4324865f0f6a1e0c91586710bc61c3c4068711074a49ec3df87390cba0c040a08293198e2f5c4b441418c92197c3db863d125e27f43bf84f102812036324865f0f6a1c3c32e830117ae26420d8c88b1b2e2b54324865f0f7e1ce43da870f0f6e1974180880d074616cc0d88e390252294414d94f2901b178431e880d148e0a4c9fd836706c211fc0e18331123a2f2c4418bd0948f289450182af06624bbc9058704901b1974180863d0652203452382a710ea3be408881c320ee04f40ce819721a2470c6684a4797ae2cfa406ca471106203452b4ad59b2e178c5f78cf115aa29b25f7c65d0602192432f87b50f0648ac38786710e222f5c4fe48b18cba0c045eb8bee9117197418088b103ce19243388df1186a3abc2d98c03111537c6324865f0f6a1e0c33885e31be249ea6b3c07b249648c4a0f48b19b2e192432f87b30e321ed43c1817d1ace22c493d95070751365e324865f0f6a1e0c6cb4df9823a046c7b84a0188ca420408e811b07ae3dc20a3c9f5028e28026b3c17d1ace2a620a0c6490cbe1efc39c81c906ce192432f87bd0d9604a4a818141022209348ce89fe9be337b442e8ddf89ea2dc26dbc70f054e509a6cbcaab24f6364e9a38a669b13121c5624d69890e0b2a6b3c331248e2b8a6aec8d908560b2a6a0c3e91a41316e8878dda836304cc7f981b1018a02cc7a28eaf053e42ea58bce4d026641f423981b11c0634d409e8ec2943b28742398c5a943b316c099907d036228724b6c1c912d9264658b8881132122c64588a6c95ab00644588ad4981318f46048cc282a31ed438787b3265e129443a4107826204cc0838150981312946fb49af981226ba68dc9711162274a388ccc3074a15343884c35986a072497f8bfa9a130f7c1cdc39b0965340e2fb93f305952d6e1a08b5a81ab03548ec44fd8c3613f213dc47504f5227e2f0889e821718cc0854ce38bce499a65bc67114ed32ce0789126994f00a49fe4c878102357218ac3152ab13216254915c98e71904a5a4c638c8237e218dc31906352c0e33a8b02989718fc7c144d389da134a61fc0c5292d00e601c906e89fb19dca63439f8c9213f213dc39f1a81052e06d814a800b09ec0024c3b8c824ce261cc6751c1530de2f6944a9687224c5a148918c962242297c6650f661c642978aac8fdf0cbc9fa44a5807a1c6415387ef0ce2129256ac6650f661c64a838a648a5f00645458ad52a0e2a721d3c3a70a5e153a61ac99703a2272a4b6c1d112d922c633287b50e1e1e0c338852d116248aa614d38712bd2cc62788b30983718c425e49b79fbe11424c2cc1b136d246e48d841f018e46dc4c2410b8c72042c3a54c25896218ea47bc8f716e11496330852496ab19fc5aa4c2389da13d44e145bf8b7e318a610c97f09e22e724a6c94d09e22a5260fc94b09ea2a1260ecc1b138e13bc4db4c1b89e213dc61c49cfa736273c27b8c3e9833077ca3d80ff1205305e17f85a897af303c62d4b67890a2cd2379c6750ce22d9a252c113094916fe27a89d48a67262c27a8bd6894b1c64094901f05a207c413c82330de61a5c29984a50d350556a6f86570a0616fc274815521bd30566db8a0092eb02cc4ba4c0d8cae3032609c9fb09de27fa608cdf71986044410884b90c6a15b2264c1290991303e098907d095612d25c7c649141d2e0e5c784f71705) (ReplayFast.packedGroup 6 0x17a45358953073e29fa637cc6f024532ae78a8ee10dfe3c9a637cc6f19560fac6585133824610b45b84fcf828244ec8738db71f9d166e29c91330b35449e15b9126a27b186c8ad513b82823b4687390710cba3b423c8c791245a44c62059130a26716247e187c0a26317d43e05127a1ce36dc4205117a3fa4dca85fc5b10ad92a2e2f08a8a952717a45494eafa17e01840258eaea1a7434c4f85101817202bc05d80bd246e07b488051119a1a2012134c53f11aa09a2388c5e10e2143ae868927f08a5438e875863a916f010c45b42698a7e438c31d426384c609a2884c8b72461440651d8804901b20348a750f98cb203141ac86eea1d7083c67f50e380ca50c445150dfa72a2dc2824c5f9045d1cb674c90ba8e030d641a741f7a0921c040fb4047808e3f5439650db88e211bc34844818a7e1202869c293155d163629f85f91042163496a50cb8822032a7e7c5390bda195c2fc8fcf09013ea64f1922d13d13c1e9b88f071f51097e12f80caa17f464465650bb8c0217fc06550b98cae17b42fc95351f9e3f7c46d50a9a4be4b8a316c64f0c5942363f581df22da2f8c24a848d0e7a2d6c2db86910c020a7283bc6570bf2019434683d921d541d62f48c3c947f28fca1a506f8a0a18bc34385b725660a8c00b90a2a06b0d24a4f4e098bd23822812c40b2201206e2538b6d103540462fc8fc71b6e4b625c7c647171d403e3238a209fcf18f49094fcf845e1f042d1828524410f662fc853f07b13f1e68d85b29f4b179c4f54fa38b46346a23ac92d09ea27a21ecc3d908ea3cac96a4fa19f4e4cfca0b4d2d85264a5a628cd2d0a4d0eee1dd90708c5b18b49d74baf98a22e643258bae98a319343278c5094474e645114a35a33628d279ec5ed048236dc6b84f13a1ce41c4768c3bd0b6114560e18371272614526efcddf0ff213cc4a94a919e263bd4942824722323cf2521c243147528fe27684f3148522de3e78ed103d90ec68db8fc7147d09d61d88b4b04ea22da063c0c5018e0d2c5484c238bd22b2a4b2cc2312c928fe06280c7069628fa7ccc3711fae1a3a511cc4f0ce619d45114f978bd2278a7cad2191ff534461499090809b018402693c498533d244104ae38bce2b8a1f6cd1107da30a27c8c66108a93e364b084f515d13e163b1938099070f142b744079906101a7c1d4a70c0d3de623b868a9edb46bc2ed46b58cb20bbc84c868e86d71ad41b58d4290173edc114868c84c7098c14a880a90bf171c42f4f6b877e4672143c165037206ec3474275852a0a1c1ad802b04e936ae28593ec9b434cdc8e04d91a6020124994809d08a202dc96e4d7d9b56364465e8da71b42434c6be4e618d061bc42ea48b7883a22dc7304f5f8c021f026ffcdff063d3d160e88f449eaf18f47ab4f17a43e3c5a740c61d1d013aa62948ea88e3b0b2c38e90f89eaf1edc72d877e8d9b1b340a74f4b901a11427a4c5f90cae0194a6b868c9e8f179c54c4f2d90a63cb47d04e5b8cea19cc54a4c95890a396a42fc8ab0d1901360268eae905b140c4168c9510be4d022cbc6570b2d057e0af831c9e8b07244ac4f3f874a538a05fc1d1017d3cb612b814529d13c5e41c88e49e0f03141328f069e2301440248e968b2f14fc8e787590b2d3c1e18e81b90645091606482449dff179c5774dd19ba232f277ec9bd07a6274a768c4950a4d3b361fc85269d8f39440f18526853f519c14f4eb18a7e54947fd85da9d5f018405080b302cd3ab60ad84ad083613aa754c5ef223a343c2ea4be59f322f9274bc48f0bde1162691cf6d1a460fac7b54e8f89e230ce27a8c329d0318fc98a4e618bfe1a42729c3e308012f56339867517a92f46339867517a138ee6908eaf027638e2716c5e90bce2b1a209c41309d537466e88da6996b149c29180f308de12620a6c14d196938669498249251d383e79e8e8d1e423dbc70195211b510fb61f683eb1e59382e243848314893816724908d19a935ce6898f3907d63cd269acd4d29ca35ca176c53705d9309e7bc8f9107da34d25f2cc0b090a309a002c2490009167e107817b0b3d1cf677b8be4829b1cf4124814c9bff23d41754df18bde115a6e8c3eb1b4136e67ef90650f8136de14294e1045d365e25983d719fd35667848f0707ce3c3268ecdff1a3d346e7ef85890f813466077947e9a1f0a241314d0d9a1a4a7c67a824b1db5343677e93b11d99342e67a8eed07d63ba2625cc4b1a0133466808f0907d63c32627cb950ff1312e78383e91e1130ae05a80c503c930a668683e71a1d2f1e2438bc697af03cc89d46a98d522f5c6e88d1c9823125c7a84c099a423d7c1f58f549807440c832933297372e6c7a64bef82522e9a5ebcf4707ce34625e3d3df0c292f16078849a97830a0c3034bad975a04a46274b9b9a3e0fa47a94b87878e04748ce4b3187ae0f045e24aada67e197a4d6cc2b09e226b251acaad08c901d62558074936b28d44da4ad589e613bc27b89c0955b0f042f88bcf2602012c04e80b701ce1094803488b911613dc5984989931213dc27789569313254c2788ac2930f261c27b84ef1311261e5e384f1130d2a2632394b709e213bc4d6499b979613dc4c544e99342196453d8503102a266c23b841f09d200a40b04a7b86a25512252c4a7094a0e4c27549b189e213bc4d84a61927e13c452a4a59a38e3cc467e4a4b8c8e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc0c471490384720bd247bc6351bf212e2471c6352a391bce91488c521f21432082c03b068e04141de84b30c6225a437988e3215a2f0434648e3820a0ef425986350ade19fc31c919912d21bcc01d8381212a2c92459cbbf205646c41c9891a829b12d404892f6820b1bcc01d814d020a0cac1a38659251a0a0c3f0829d240642844598537085203947d884bd05e628e48d848b3865626940be47f18026047403042f386560dbc1bd8903033a046c1794345a2a626343c842eb83be0cac49b410585d614dc0a682910de600ec082939928d212f41a3928d206a17d4901829d016628e48e2858b123a19945e987b50e1e196c00d8dcd0c720a9425c81110582222c7f342eb829a1bcc01d83470cb24a3414187e0829b1bcc0a6803b11c622cc0be832b0a6e0bac47b8429070a12f40ed87f102fa0d1247bc03b11c61bcc0a688b302fa1fc446142eb8de6053401d88e3116605f419585370fe2230c21484bd05d6076c1a2cb89023a1ab2175c32b0cb614dc1c082d5068a0b6417547f1a7321fc2461c537147210a425e48b38656196c29b874d03be1fac2db82d506760d1416c822905d7438c63494752831053601d88e30cb614dc1a3928d24520534a558d150b160baca289098829b053401d88e30a6e196c3798105101612f44628347273219743f88a3925da247433f88b28fe3487c46188f6829b00ec47185370cb61bcc082880b097a4a341a389a100361fc41e38a390042047c0a6948f0969053601d88e3068e4a3429b89a10cb6006c3f8903102991fc632d91c50b16219c17a414d807614dc32d86f3020a202c25e88c5251a386c1db83c7147252149d98021015e211408f8499029a158435b414d80761bcc082865b09d20a1c94685f51a2a1a042c58377100a36d40a687f0923b42e48ce44bd85665402214c65b1e3a099c7db8429019212f2082c65b05620cec8de932d1e3a04146e648e38de600ec32e85b1068e196494686ef0cca17d405a828d0f7601ec3518a3b13c236d44f148b39f320e02408d3d321320baa3c8c1df1832238a379ced10076439c32e9071077a14e41db8e99078e3f1c46985f924c109d61a386591f61030650884f3141900ee0608275007622cc0be86f31c8e2dc454284f314fd01d6318807484eb00ec060907104ea20441d288430f22298c33286750c7a1ed438787510e0a2fa451447918cca2d7c3c88b62902341c474c8a3114851ca6339867516c1030639480c1007624744088649273205f45e98a3f0ff125f64be84f309da2b0a408c0c10c9220444ec4a43878e0edc76748158cba0bfa394c6490cbe1ed4387803b04ea050439481df0656197443a811128f6065c02091c305fe3322394c64904ea1ca40608a7718263962394c03b04ea050432e874e84eb00ec32e85ed21ce41c439488150b6217b434083291f7e3a641fc82751ebe324a518c539224d1ca683890e70a061ca44c2c3f90a3d030606088b300762474324865f0f6e18f49cc817d16f225f44c28ac309da1fe24c2c4f30ff1030606086491023204481548b380762474459497d95b203dc562491da0e20ef4747474f86561d3c281908c8183030453543ef877a25a2060c64907de247453b8fa10cbe1ef43bc87bb0d4629c4060865714e9247601d88b38282197460b474f83be24745eb88b287df192432f9071077a19743a7849721ce36dc4a283ef14e11d3e8739071077a16c42f6881487df1eec3a79071074a1e441f78b228f231eec35187b50e761e42421c5e914fd2056a6f85f90cae54d440a86d4807700ec42183bd20e226144b491b1173e25f49cc8c4e930b210c1de91b120e219249cc8989284a1fe20f4c1e914ed25a62d191c487df121c1f79055049a092c765484380762614518803b12d2210a518c497148644cc2438cb114622dc2521c959150a2adc56284f72746120c6584a3192fa19246ef4a2396e20bfc6504985a732439c32e85b120224e624b4c665128a4d4c3dd874f092e44cc5b88a710ce229dc83883a50c362cbc9f49389191d25162f48a6a908700ec32e82ff1f2e125c12d8b712266382c65041f59dc2347c1268f268077197417f803b077a466483884b3162646c431886350c7212ac2d1856f023e2e5478a867f002a010c32f8f0704821eec35181f5052242b430a9407297507d67998989144500ee32e854b05fe25148568dd717ae3c5414890550cca1eec351860f0076290c7478fcf1ec6197417f86650f761a8c78a82910c1e17d482a90ad0f661c646eb881b05724fd45a98421065e44ac2b081f516e2261c4bb94ff135900ee2d8925f1b363c141f08f55097e00ec7a794851a423acc6048842928b290c78a8e8f0cba0bfc7e78969128a206c5a9898916e1251633287bb0d461ed43c9865d0b6232947718f291a4209346278945149235744c28a3094873c547478cb71e02290a4b4d48500f648c40748969070942e6a59891a9e03206c4458b7094873a3c53b8fad14860a443a08a74948719742d88e8f196e3c5400e850316da45f485f93c9290a032452189d89d1f19747e790e70bda16c48b590b896a719cc30d86250ce252444e3493b8f6e03dc3da86711e0224ec3a84a4ba7c63a3c3a849cd9aba27324c2c5f714962b0200ec65f0f6e1fe40e7801d130a26d45a989ac803b18f427b8883003a27142fb89c69e2b) (ReplayFast.packedGroup 6 0x25c2414c5e91669207625a8091113612ca134c65704d11f2e2a388408e9f2b544d745438782365a18ac20b062912f62a184bc8e4f14fc46a462589da26c213dc63504f515462f487ca871753341c544e98c7e317a25fc347165910a632c887c86731fac85e415f867240aa060c03b02be030421484e9251910a606084bf251a0a0c1a3815f24521964195829d240642840728fb1085215443c88ff08aa30d1c32c832b05624cb488b8b768853030432c83470076057c19584bf24063ec49468283053a03940ed8e2d118a2f049148e132a8a245c0cc811102b2043408e89ab104e0a942a884291172241480745518cba16ac54844bf818200ec0af928d097e13a62fc8432897f00ec0af80c1068e4eec94692e303aa19742d583ef217610ca1f7c01122010bae23b917c818300ec0af843309d203040af865d0bf2180425f82eb05fe0fba25fc0c10cba180425f815e89d300ec0af84330076057c4ba80c10bea19742fc860109d20d047f286890aa2189419ec2ff06791896a02865f0f761a8c7d4455185fe2492274c65d0c0212fe1958345053a076c9be40c18076057c21980c10076057c32e84bf06920d0417582ff07de22bc83b85b287df00ec716865d0b560cf46528a3f280a1fe219ed5090b560fbc81f86e485d70d047f2834b0f220bac8b6850505fe1c9c19e42eb81ce4694175801322a512fe1a2868d0d224284856850d106241bc3c840c18076057c06084338be63efa060c03b02be25d4195865d0e9e03041a483411fca0bfc7f984330d0e142480181db070a03ac0728199021a4d8425f85ab1c7512fea9a885f11450fbe2d583ee886703047f9865d05fe00ec032868b0b5654243188f051ed238e47b384e507323d5425f84c115a510a6214867513e9030632e803b02be1d3c71683450d1a1a4432b85ab24be0bfc4198ca51dc6370406e8a0f01822dca214cc150aa10ea62c787f482bf00ec0af8429251a17d42748e2d0c4a0ea4678825b1f52277435192ce875338b49a9842f10ba38b431e83a90c3610cc5354625863610a22a8c897140913a621483470076551471684e90aa226244f28e5b16e515460af8429068e55142748551007638b46784551807638b4445953b0a2b2dcc53644e9868e5514946911b0bf223b2214c15f007610a4716851519e2096c4ed86491246197c2748111103914562a8935306820c9c5318a7114d619247d384850f761ef49f486a30ef20a4491686b9070217d428a4429807610a471688c90c4a20a440d898913ba34f44ed48c9807638b42148625119227744f689e3125a19d427b8c6291931894414c03b1c5a33c40af4625807638b421485518c7a298c5328a6b12923e9c27b85508c3f0a9c1548a0887531fe42178675075113a63fc867313cd10a632e88c9068200ec471889d172a38b414894ef0682238c46490ad0d220bfc414415f82be10a4946831b007638b42fa93570c7a29cc274861b15321ea461c86a310ba48b456344e9807638b49ab8d3b12350c6e914928d0cb20c9c8de831b265910a601d815f17ba29cc71693570ff21894a48895a82bf00ec0af8a73085248a427484f911da2e0ca1089210c7a2a6430f87f891db0d1c15888ed223510a601d8a7302be248432e88e30e9210a449d891d0ff6284a48ec749124224dc48e493b90362e0a49bc7fb01ba30e248ec99b0ff62d9248dc03b1531238e1938341100e2fe446490a102c6009c009802918b22d0a464c2ff0d71057e0af803b14e638b431e88e3068e48a4aa284f917062a64464861f9872187ca5b8b031bd9238e01d8a7302be197441e8429206a537c032889d1036141c77788af18a216ca214c03b1112197c3da870f0851232669d8a9882bf0d0444e911b064e197434082ff0d72421c85686331052057a1e8c52d0bc60f42461c9210ff1212e10b8a1e8b33199427ec7bd0ef2402a217c4fd1d021fe2214c95b11022a1a1f7d5091d650d1619582ff06f90cf6175833d06890a3e1478380820b0aec927403b803a0fbc33287b7007614dc48d865b0cba0414181859908524e6446188e317a63d5c46494df084214dc25e8f591e9a12cc25d8989085e12a408e884b11a5238e00e88e30075230e00e83ef020a00ec29b865b123619741818599076e230ca4280af017a12647f48f531a3a21122ccc2b106a2166469c491b87de439c74c90710bf228e468d926091c7487c25391b126f628e2459c32927490bc614989dc803b22cc1de907127320bc400e817d0cca1edc8d888e2919f0edc1e3921f1d92233a471cbd31191233e6538f7111c9232631e897d16e10bc600e81050076197432c89a111660ef48cc84b30f720c0c31c952305e208fc01188c89167041432e89cc8feb0ac43fa831e900317a4551401d94623b440828665003a233c4598800919f00743328a311da2041401d865d119e2006400891a919f0ac432c88e311c920063dd86a30f6a1e4c31e8937100224741de8a77139e4f0c8ce48018f7a1de43db893b01ee315c5fb8801138d00765188ed10076268427488cf17a62dc4544801d1116261c9c69198919f196415883510da62c94467801a94633b449cc49cd8b6226361818f62926f247489981e7092e273c5ff8b710906322248dd3e30c7a19945b8891b0f69247633889cd16e1238e37a88f511c5246e52589ae91c7)) (q (ReplayFast.packedGroup 6 0x3f145d68b1681bf114c0c684b881a70cac3af8c7d0cca1ed43c9868f0d1a3ec42fa847d1f3240ac2538111030214b471984ea80ef024c01f81db076231f441e8ef706561d7c114910b06e20d247df85df06ba19943da8783032e195c26a8be10516037c06984530fe20e941dc8557245601dc10881f51955037e06f8092832f0ec401f83710cba152c2d783b9032e18c42594197812600fc0ea83b1069231f441e854b0cba0dc42d78e7f0772076c77b828b032e114a145cfab1ef1065e04983b1007e3efc06fc18d051500fe049803f0cba0cac9be403f8762024c195875f18fa3efc1a5803f0cca1ecc38c87b50e420d24197883d0bbe19742a582ff070a0a7404c900d033a0514a3a81110236047419a89a3054a037c10b80dd14ca53fc53640df971e0c2c45c89f4807f0d2432e854b007e088419e403f81260ec419586650f6a1e0c7df8c7d06960cbc2ef875f084e0d741989267237200fc088819728ea544201fc03f0a562e543dd86a30f1614b42fb8741113e340c165857b04de037c94c82970e161cfa198c7b30e321ed41988b01168253fc58743318e421c3c1988a9a8a5b29dc6608a9c881f03242078fab1f761a4226ac5090c0648ca217c545239e0984016433789aa17bc8e785d5066e432a1e8c7eb03be0cac8b6924111d6122c39e43b18a9606b219ac66507a21ed453b87830b3a155c08883a5233a0182198c705285a0cd20abc3b102ad0c3e1fc84b2835b0884060416f882e2efa049c42f035a0504296816f01260e7c15386490bde18fc32f87b50f761e0c35185e70662255c339875f12aa128c3d5852b12ba17e46b7830f27e90cc62f7841704be54d41d28ce312b9024e0d68141012610ba0b7c52d0c9206b432f842f028205bc4a483310bce17642788a6e8bb3192432f87b50c7e1d442cbc67314dd0cc63dd86a30f6a1e0c2f7882d082e54d42f3825f074a338c4c884f516a1097e20b85ef200a488ca3e847f01ce18342fa8859266e1764284825e82df06b42968141085e2524324865f0f6a1c842f385972a761fe42788b0916320cc40b788528b2f192432f87b50e4220b42cb84f516163cb458d45978bce3cfc30d452d94c6252c2f3852d150613c444b452d835a0504217882d183e23221d8c261168506de2fc8596835b0ae40d681b7108e178c44b91e510fa1cca0d6cfad108e178c0db8671129206b453842b98c8e192454041b7908e16d41d882b9100e2fe45ca80c71d2206dca2343b18e96211c29686710c7e0ec4324944887631d2c42385e3085e225c41e85b512962a042788edf15060e941d8474b9f5a211c2da91e5074a1d2c15c880717f2031c0db8c808e97211c7d685b5085e47942f183a50ce220f43fc894909e229bc1d8c4a70a0646743a5924111d60ec2423c54b118e2354423939512be2b9c27a8896908f10bc2f7916b0bce238c20b88472a6a1e1c5ca8d2a91c71ccc44b48d5918e10bc53b85ef22d6179c2178fad0cbe1ed43c1884726da2102423c4a7082e538c42383a5004e3aa42a748c78a962354463939519e227ba463c42f0bde45ac416875f1b7a396c4638b950bce1fe4471805b1299238e4ae84f115b923562178a770bde45ac4168fad2a76252453785e711d1231e03285f90cae40d4a9a94df0a0e236c4638fde90472b945428acf10462b62420c63f1cb61d4240dca6109ea2652399c73309da13c44ac473395b2166627a89568a2b17bc8b5442f8a9610ba27ec02902c510be217806304223832217c4fd26a6018c1088829085d13f603182110a2a20a427e842e8a2b179c03182112676210421744fd9036222a031c03b0856018c27e86591366145461e80c117d607349ab8c2f20f6491427c832f0d1d1456031803b0a2a2e0c48284fc8a2b00ec031842b166a26cc46a891089fb00ec031842b13662cd41cf8b8a885700ec03180c1085617a49ab8aab0b32191c3fc867312b613f428a8c5489fb00ec060806308564d5c2f484fd17d24e3a2ccc03b00c617a4060842b26ae2aac4de8733188a073477c8a508a2b07342cc44fd969e2c7427e8514885710ac031803b11c624145c148e38076018c21585e911c623b432387f90ce62b6c482c659021523b64888b3e91c726f432387f90ce619d44e18a7b13151f2e15b87ca8857238c47685e9022e10aa476c03b00c629ca471c0630076256a28ac663167d10ae031803b1bee2f9c9c7434f9342196485d868b0da614141a740638a2a10ac47188d512a62b1427a861b271e0e94088919d00c5238e28a8a6a8e6718f43988733227a1d4246ac03b1c59232630d898f271d10ae28a842b0bce196408580639582191c03145158a2a13cc27b842b0cb2256408589888a2b17ac30d83a50a2a06ac9c745158bd6186c43e8a6f0ce6145243ec3a52361187629f8cfc82172db408588e4885721f430e88c90c92197c3da870f085629aa464d4c115ed226e2668fc290fb18742f58cf110fa4d4c445881b094e21048c6931c90fb17ac30e861b074a10bc678889b0ff619cc43e489b8076037230ec9e30bd600ec30e871f113613dc6f6489b8c3a17ac44bc61b21564e3a30ec61d09ee24ba30ec5eb0c360e944f987fb0ce646c44ff461b8c7a287430e861b242121f68d88a6e80c726240318ac2904714ac411485f8a1210646d048298bce20a2420cb3709ee) (q (ReplayFast.packedGroup 6 0x3adc09e8dfa80530f941ed904307be1b9c01481311c09101e8ac848f080d11b60e584f50a35117600a912087cf05c40be431d844214540604171864e46f413082b119ae0c7419d83e70cb205c21f5cb2b043d0f9e19d8327056237fa1e5caef26f229e21e2d0a1246909a619590dc844b0f148388b8483af408438241b38b6e077c65a4171864e0352095c1170396526206ac2b1222e1fd2066d4ad005d022e1f38aaa806f089404584a70c6223442d2846d03ae079c88780591f96360433684bb006e43347ec86610786549c0d98cff05f218e43188902806f12ec318866d09563b1c28f802f21321db417c82c7006e130c09c8e4507d6392201bccbd1a62241c0668cdf010235cc66a8ccb1a5203ec0d2817108ba09a409583cb006e1af430482731a6e1a246914037806e05c404086b10d2e432406a81ef1a1615fc6974269834a241c36286c70d9e1ac483491d7219224941828ffb1a15075e25d829b11a216942368225011612a4318826919fe0f2411081d7118e238a0ebc8d1044a12a425584a70c7218d40eb87030b3e162c10291cf02fa52fc030459fa2c2083c14489a30bde426a0ebc5a508da18e431a863103ae077428f866d05f2088411c859e88db12a431c863108da3fa423c851f0e0509a611288d1141e014c1e183a50116129c31882688aaf162c80e426983861694134857325023f442ab8679136231bc6b98dd107ce18fc4e38cd10b160b6480e46799a1609a22abc8c7092d09a67168ab90c7e19e42ab87890ef61ce41348bdb11062f7a134cef913c1089631892b8811718c495c9037011618e413480bd017602e405780110046129c3188fd10cd23f2425d8a0f1252089494081e310e252fc7ec8e8705b24442509d4df1342550c06542fd85aa0bf20c7c48f0a4e051c8da875f031e0cb2281c503094e40ac360932523164b92507c0e91f99282617c86550605273e62383248b2b0a3435d858f0b160b5c2ca437984e2091c1bc49cd8ab649424e3c1f1000e091c6ea49b790ba07444d8cd931555245ea708916809b40ac25a84bb095601324d7ca6b19e2278a4d1c17d04cd19e633c89e0933f088425e4455810e023422a499b98ba2e841168a5a932b17c482b4991842230e202ec05d1fd1263ea0b8dad10e914869f28521037e006a4c5c0b501660d6a4bec58920c925d61088971a10200ea4afc1310266004c05981ec92bb06cc0da8e8692b33c241238ee892a70e745ab494d8802147c23c940692973a1c80e8507217524ee149894e926f4fdc25a49259bd6341c09c8e2a9247279448ec2931549246e6838f1b07d23c62240c5f90901245e80e94d72665241606490a691db3ad475b83e919d10b3603d927f0599117e84e845e91d7493c20e48e9942204a452740ed80f603b416648e38e064b3246ac2812039231e65984fe917354243a2901c87b70f841ef80b707b5229606c83de912f440c832868a90fb120c6c4401d803a21661e088a490a7119400e43ab8c620eaa423c4b10801210623e90c287cf0a4c4f5436b89f213fa0e9cf83266505b61b581d307ce05b472f816d1abe371a416cf2f1eca407218ed1fd1e5e0c7235ac6b506fd0fb64db83ec90470e64373904308a11fc62f68fbe8f5719cc27d85508f37197c3dd86a30e39137626e850c8707418c1c14771809643523a7c4a726a24eaa3a5ca3311ed1cfe2ac88f68a7b07f429e473d8c82280a393c5e113dd0ed61da83c51d91015631f80548e17423c3b887148d6b42c41be4679842e29a230dc5f911b5176653b821713dd1756a178a6e85df44e482291f505de031409745af8c720acc15a8091096a0a2c08f40d9a96603622a4c02705661ad209ac7b90269151608b89608a5b006c2a4812e887f52cc6424423a49e108a1c2c67f0709104e462850d2451103e08e914509710f468da8f1104190ec608e8f6a875718d431c8d3886ab2cec76783c3023a12ea19ecd690f362242165c65905950cde56a833682d705ac84743378e9e18946194335816e1244729426b84d63ed4a3c4331a4964314185c0ed08b10b2e1a892b48517267c356420da05a54fc8da40938772528a02dc05b007e05042f780930cba0c04106828b052f0ee48da818d2945083632e854b04190a2e32e803f0602016c2a58f63199a16ca0fac4150059016e01f81410126016c90f81f480b700fc32e85e70a96088417e805b0b660a2a02dc03f028217bc04983b928fa065c32e854b00b60ca414b85ab0a7e0cdca9a85f90e4e195c062815306aa105413086931f563e2c0cc4297807e19742f3854b04420bf4145cca51dc62dc442e84ed0515016e01f865d0cca179c2a582fd0282016c29f829b1e9217e432b8c291d1631aa145c29b285e2a9ca7989fe83eb17bc2538685082e4be43f4919302b220e466c86832ab5016e3d987b51082016c53784ed14e1016e33c882309da2b7402d8a94832f124481940df96763b3a069d2fb02cd01de2248fbe807f0ec4049832b0cba3efc3af8c7d007e077c1d583d1087e141c3c8403f80ee00fc04983b118fa20f415c80d30cae0ec40498c7d107a00fc03b82b901a618c497c862f0c660cac3af86650f6a1e0c0ed81d51f7e177c32e81970972046c0c0818d066a084406f834528d242bc5e0820f10ae104c01640dfa1b6103c06f41978a960e941dc92672456) (ReplayFast.packedGroup 6 0x4374559902900de125c540887d045a1e020d9c4b50dfa2acc8148a6d00de15cc088923115020a9c1168acf0586085c5688cc503662acc5608483092e2c3a3c4d5092151025e19590170d0251ec24c809723951e067868d312a122b9a37eca6d205223442d38a8104a22b42326c8930fb5094611682a70c9a14ac10b8c970f021e2438c86fd0e2e0b44128813925c12d3e09483d30052391483e8dfa87c33e1c7bd83e91a6d09161ef83e1005609125a0d50924be0df259fccd51a66130469440d981b23fa259bcc7118fd1cf631f873c82a7054c19c4a2b8e0a2a5a3b3c43f1b21023e81181c3033a12ec0478a2a8c5b19d43d344d18ece2994268862c965b49fc078945c932f0a4c4cb45cf8b9e181a58ec58921fa4cca46ac28311a92c6e9f589e08cd7169c33547a5890a13cc66792cb0f491fde4ae87f6962f3a9471781371bdd2c4e2428d2c929f3a5474e82471d4d05567a28155129d2c3e69892311bf92c2e8398a96950f2a1c01f8a8c916f452468941af8326439202cc1af03060162406c63f20951f861e08a350fc254f238ac14707721d7c25d848f116e20320b5c16b0e292c269a1841e8a4317842904103820612ea518d0130f6e460415f43538caa0ca498d835106a64d34084876d14612c0ea9e803a94c3056c5304b0180a252cc08f93630ab24f8257bc0b506ae0d3c5924a9b86ae0642203c5a7199a53748608406952314e46764a61953646c22fdd40113c10dce2fd8372835f06bc5484407a06e101a3bdd4e10ef5291e8f690ea8bcb13bc2f24a378a0628da34dcb95175d17ee2fd92a68bc7178c34d462d8ce618b2486c0671c3123be0248a46910b010c88448218c5e3982403c65911090e2e403838a8b37166c41045e58bca502a439c17111dd16a60b8890c862f148c293910310e634a475b94fd294101de6f19017205220cc2d481df0656199c93f945d02361a0403b84a7062e52744734317a02e077ca45913724ed01de1958681023a046c2d48667202e40a40ef84b300ee3b342b094f5196a239c5308e21062e4b8a573d0ed277601ea56ac293149d297e52f8ba6959f54246804ac7a17608ba30ec5f90cae4a8c30e4ac58bce41d255cc5390bda005c1e38b4b20e23fec7b680c9083921067d58f2b1081093e19383410cae1a342fc824f05621fd69ce87f48617492c03d948506151be683f907285db420418182ec84ab085c14982550f0a1be2556c2fb1e052a7680b91cb1f7d2a6e25384eb0886129254cc5f715e52a460c18c5a95132f340948b6894ff271c5f1852685d714241754a7b97de3122532d397275d10ae213842a859705c418182ca94a30ef45284a61901e4d8a360cfd106e23a1a19cc6c11bc6405c28391a50f21054e195834102fa2df45fc92e31126405c0a983390b2209f49ae901d182d296e19584bb009a2e040be4a0b941654f42f882690782156c25d9249020504269a683510562064408486e694a3168c88a4a4f8cfa469c39c847f06ce070c2934a4b91920d3a524d035138e0a8429385070cc123d61de91990fc3013c081434d8ca24c6c1a882b11f3a2c9428286d30fc223d405a828906990bbe318863909560bba521d22905fd15aea31856a947335e46bf8249197d28ce6058b231772191c4044a31848647f49a44a1da082424c8b1434d869a4d22507c0dd13b527761e58ee291bb2cec46e49c783c2076481a94df019507960da81e4935f41f49fb84b8820f41f49fb8106931b05f42f6916a91e733b41e083d711ed239e0cc9419239518762fc903500ca195c30e48dbaa5e00ea464c49320651f5632387d5262611fc20590068f33012407f8187023d1a161168f028cc709a451a90810c8b013c485461d8a6e17b482488db16de1d644798ffb2a36306a2afc6350abe12e21c2d0ad070915f63228aad0af915361a887f48a4317dc1498fee84bf0fcc821408b938e022c2f3825f0a42088414d83031dae0a4c38f8a668a431c7c4ec425f938e097c42e89b1141e0a4c402808b0bce4bd433187b50f06153402d8b3b0a420e941e183b91b3a48ac89485b313da1764294865b0c3a239c9da4521811646c429085d48a9b15344f146638cbe191c4f2454d8f6e03dc28185d48a43271c33287b704be217404585e725ea19cc07b8faf135e13c46f685210b662632290c48f077246d41d1902d06063a5c318863521a24184290425f9362283c149808b0bce271c97a89e504be1e642ea425f8cc61eec35187b50f66191c287829313b2179c12f89e309e6232212fc5e704be36748f28a3113da17e42ec425f93b20e942a6825f08ea31cc34289dc84bf179c50e920d04be2772518cd9d23ca27b494e85d8943b39642ec408b8116283e14d83031e4d271e14d822121a60f2c1818ed6934716ac8364385853a3bdc7b940098486195c00442238cfe088c1c249299e1e3e4c2bc8f809207133421248cd88fa032a463c6c308a5040e08f8103096521c635c8ffa8dab133436a477b9ae24b12378c6512666441c34646e78cb2310c74346cfa112510c01646858d0a05f20f5c95d03d50c46188832c8d8f1cb430346c58bd2325235ec4fb09da1f1c6a2876b03865112358c257204a136234bc641241919e67868f39049634c22cfc58b051a47d22bfc4e10de1146e23788cc89870b1c09480291c8a257c86b907d1a52)))) (q (q (ReplayFast.packedGroup 6 0x51a02fc05f0262000c08990291fa200f40cc800d01b202ac06480b70916526c03d837b1a1a08f422e81c501e603720e2cde11a16045c4a840ab8156000c91c805f0262071425981030c6200443348a490b5907168148fd10006044c006844922d6447c3ed8d0d149222e2055c003022640a47e8800d0a4e39441b8837b03c2360468680ab051a407206cc05f00063f7c06c851f0a4e11e487e81e121e2206206cc05f0006122c06c405f800604c40d981df1bc6405c195805f0ca61fac7df88e70376522c3304199a1ae20cc2914131800654f4089c2211e6e17c47df8fd1213e40a4098840729a2044c86e40f98ca2254a056c479220a16947ed4003815a03e422e80030a86013ca9e4003815a03e422e803d205241f40018893001a1eb40c0929301ba4aec0e34181801a3f44814811986f630ac11e8d0c82270ddca2e40f9896a12ec1e08221007a40a49fb80031126003407980dd1bc2387c09c8cf4815b02b4814803d0656041c86e800311260034079d2bb005d02b619590dd0006224c00690290442037467a806f005d000e0069029280240dc8da902d02220884056832b11ae532c06d8003042e0374576898f15d5036e86887cf00e651d40cc40039fa240a483e8e1f02d2003467a813b1d260dc41bd818d03023b946868edb1aee399414280031da902b6a00902d0c6246d41dc9037167608341e68011066a40a422e824104420034018c3851a1900a6094890d19a90036006803d205200a449b803113e6045c23694ad280228544f080f9228500c6814803d001a00a409489d9022e00c2014c00d005200f4814811120fa1174a598797015a187c32781291c3e03cc4f0923101b633542b9806d13b2200c4f582a702ba21d47188e2304261c340e1871905a23f444f0800d007a385ca4d81c51fd239141e787af1ac209e4717836f1c7903ce81b89ed20fa04a422e87971c3e31ec056811101e627644f5815d10ea38c4711852b0e1a070c61d8ecd276d02b608894ad2802278406d89da801b00a401e9029126204a4006811120fa11743cb8e1f1bda52b4a008943169e2782006cfd1005224bc320902912620a9c01e902b127a02b408c8113001a24fc60784b5097621fc31c84ab074a011ca2e837106ee076434081630bbe158418f8941126637b441b400d8252193c3ec87d7275e13445328761071e1a9c80f82d104f207ec006904f046615cc29585771282130c2fd40ad926204a4018cc0f1b7500a6195803d205200c405694ad2802041c6b389e11f7e17b452d8111005204a450a8a1707a60cf450881df062d00a666a80291c8a0fa407985611c8103ce726907d1c0502b601880ad13c5036e5a789ec815b40a460786c91fa203cc1b78e2f02d240a41ae82210e8a387c05680e71a9a1c1c3e4826f1c4a0a1471540ad8d921d14079832b015a487401880db15fa126c28d84712665036e3648fd10442387c0568e1706de38bc06d803106ba378ca4d8fbf038237742f98e2b0b6a1bfa079c6c9015a4b8c195921d0e8a00c485691f301e63efc4a585f28e8b088470f90171c92121442e46c9807a04a430fd02913b5178e3e684ba824304a40908a0f25263a4c3e6813708d902b67e88031007a40a41ae837106f6076c0ef90d7038605a411080ad1c3e38f471782730e0e35340c691fb097502b6110873d025223a45068a0f19221e9a018c32b1fa200f4814835d020e09a434085e306e20dec0ef80310252276a018c22102d2387c71e8e2f10ba09cc3838d4d21a206340c1844d089e111c66a846d1c223814724886f0062547c05645e384d21cf41959029007a041c46b921d0d921d144ed864f13b227ac4f7861f10ea1c4c38687870bc508a6114946925c51d16a65807711a11b26088945b21a20672236c2211b7637840948a0e807b00f44f24251890e11b201ec03d0ca619a42d28ab300de29b4128803d0ca619a42d285a10442085c4498cf484a300f432986690b422b4204bd05d11a100f65369029012e00f45698ad107b609444bc43db8a56045ca7d403da80200f21e6c04304190b0ea2e837b1a1909663a28f9f2145094e28e8bc4848b15942d642078ac616b207cc3df2086496201ecab315a6025c814806f04a60b0c116803d290a01ec1ed9239016a090c6ac403d82222acc7e89029159e34047cf82070482475412182451eb6009c0f780c502c204c46fa89071a5233544928cf519be0f3407c8083007a421412c42c395f2045c4bc4253956601bc56980971fa240a412982c312aa11741208d01045a2be44bc8b9103962b0467486c906f61c3c7fc8d0c92ab01bc66542c3a1da01ec91894d112be02d40748243162e37941238de084a729b404b89551566094ca4283db24720b341d64253a0522a04559806f15a608b4153888105861c4c10886fb04a60a4481488b91a192b060e593749127521443ed231097506ce0ef8ccc812f234404b81b30b4a2b4a04bc8d115660cac04b8d671f7e17c4110806f19ea1e06536821715a1025e7e8866706561e040ef901729361a0465a88e7012e4b8c07f8341146d1e0624b8ab30656359c0378781185a120c6984781890e34c237ec6fd290a0f6c1d646fd8d6e410c61341b38dfa15cc1959029036618c433485ad21ba1e040ef82cd0d0232d43c485631a191e060d9832b0dfa15cc31886690b5a) (ReplayFast.packedGroup 6 0x77467d81851aa6321c0bd87591aca06ce6a885790732356a0ccc15f0332066e2f781468333057c14b8ccc82bf20bc0cc868102ee057c34081b310c231f44248307033506ce86e85ed109229840cdc4ef10a90666194815f80fa0204042884f107610dc0af872502221dac81584b510aa18c41b5916e83030004435415f8e4610da0a6c58b1ec904c601f81278a96048632e808a8233103c623409f8c1a5044289409b8bde114422c809b013d044e2a5808a820f0044a9440f386861d0a06ec98d03be4fc2035c6b916d101a6035806913c103665158a70819b0e449b140ad968613f419040218046008402f40ab842e3bc204fc08d03e901862eb952d0bb5017e0169307023d00f6538896d0396258a018c43f084900a60ea92e2801b151453c4003836a2332000c00100c246c47e8800306e200c40ea94328007027c03084b30c6219a425480010006003481b84971126017a006c03100c212ec08e832b243a1ab404f84b3015640a401e8107001a1e2405687cb01b600a2056c031000205f4055803100c212cc25d811d0656487435690290f1208a492e409f800202ac03084b32802000c44984a9013e1f9a030c03111a201842b08fbe80c340a40568061206e22e2030d029015a000c6798060815b3f4446891ed015600c4814803d0656041c0068d0d1f7e0dec2b08028815700c41958221015612cc2b386808157088401886310cd2158c7df405f805e2c747a8403180be00c4a68804528021eb408184b523da4aa2018c05f00623e6c02f92a9224a12d2018d2ab00be3f4433380ad0ab619148148031096e4fdc05540ad80be1eb425d409fa95a0f7c608409790ba072c6f6405f806200347e8902911a23a1c999836f29c234348f68fd100623a1c1b79029001a234499994e11a1a011e25d8043020500c67e880010062129c7f892b1000200c42538b7b0c6219a48148047256e08f402f845d0975011e0008031094e18c43348ff10956011c006805f0bc6343203bc0ad21f9018645c90350479017e8148003001a47b468688b9295a40dc81a8cf30479011e110909f0aca12ea018cfd1008e40a4001800d0966024425a811f08ba00c42528f3700be0184449881d1a1a52b479e4061a06e090404b8d0c80bf13ac1b7911f0b8a4072018c091096a047c010845d096640a40008003001a19447f88669251240045809037048200c2023c76d0299005e74884b48003005c7e88001112640a4006804706f60ddc340805f295a22e46868f37213e081c43f405fa052000c0008fd1008e005c40e86310cd20dc41bb864d138e16b2023c5270002526c0018499016a40a44498017196a003402394ad0486343479b909f10fe091425d40478002526c0018fd12052224c00b8cb5001a20741108631094e51646868669117253841c58f2b203a17cc1b44017802e04740ef8001000632d4aa78338802f2e0425d4001a802088402f804720523f4481b800d0002199c76680171a1a0dd41b7864d00c1005e81480770975000602f8017008e149c24a9029206e000c006866920da18c425a83bf00ee000454e809e80ef1e2422e8240800321e40008a3880bf011c293888524fe21fa00bc3af002e011c293849503da017c0128405097601dca594061808e149c24a838480bf011c293805f07e20e6a023d4011fa20ddc1bd9029206e000c0068061019a011c06c86810486090406482090be640ac12c404780c2011a06ccfd1001a0dec1108d0c819b00ac00b899d04823f54686405fa06e017a030c1df1fa20dec8149037001a221422e87ad0482343202fc0ad07c6123428f400380be03640018047808e12ea001c0d920523f4402f819928ba0ddc86e80d9000640a401e805f0332003408991b5019a01845cb8af481b340a47e8803d00be06640898003001a221406c88ef2a7a037433f83770126033494940dd80be2214814803d0332000c006875f028e018453140d9a05200f402f81990226000c006832b0366077c94990dd019b0374030d2bb14d1017e030805f01b20caca65813080bf017c03080cd01e6434400188d1148e4d84093894881e706d466940cd80c2434402f832b03364d8452388d080c33f44814805f10660034030945d06e20ddc34085f104420b0c066837706e219341c688b8819b30ac121855711a1018601e8fd1000629c4814805f106600340308ff10ca2282c11080f329961f6c1c28d0d117240dc1c680cd0242406a079c22110660794079406180c217c4134916b02de1f82030c1192996018208cc221007a40a402f8833000629c4006845d030203ca030cfd1007a40a402f88330ca21f6c110800d1f7e46c440780510962110c27586cf228240ec014d2930052037202fcfd1001a40a4030805f04d2088446886511d0e1a2c1b794e11a19017e0af805e80c3017c0af90d10656532c09886c10339017e02f832b299604648688131033a01840098fd4826348c406d902c823300f402f8269044240a41958107001a1b0494980dd257600a43c49037005d017e01e8fd1000629c4006902900be41f422e87972a7a036408c80f3a52637b406e81cb104903661e6923080bf00f40018a712052017c868895f0d82036427d865123c625ac143812681b3380472581371d81017e7e8805f01571b04a2e405f9fee3a1a001cfd10006017c66683770ebe)) (q (ReplayFast.packedGroup 6 0x1c3c09a878300b201fc0ac862901060984026846521660e9402d8d43057a154c430405b80fa01640418261216602040428137088a371415e8e62809b01f402c81350106098401682a70102021408d80ff01fa013483086c300b6397466e886e80b7016400285d312e24f8432c805a809b01f402c8261005a03fc026835d000a1974040807f190e35542e885d30602359446993e110c60b840d94083854e18a4002805900fa05dc041809d105603fc41c802d12e2057c02d408380b201f40408085010639cc88e80ff1071027602c807d08221114838805b02be00b408d80ff013a411c19280b501a5016e02d800482ef0a9c314800500fa11940bb817b088a42cc0af805b80b6229a0bdc08501063b4c15e8de882ef01fc0418d75057a350a0afc00500b201f401387cb0a8e12f4217822b10c617d42be4159809a0014387835d0cba0b040888465011504de02c83130ebd04d631c82a50582044464294c9188d04b6040808511fe244c08cc4ef09b1016602c800510ca46843ca87b70cc9016602c8863000a020c44f886480b301043da87930eca1c84002804d06ba050432c8081010a020c02c892702320ac41a891750bc217d42e081350d26189c096891280b30014026835d028204dc02c82b118d203240ac813d05621964931826505ea009c84c94d482b30014026835d02820ac463484a10eca0204042815909f2137c26d885482b30014026835d2632050209ec2b111660c943b694d480b30014026835d0282197409e8c6906060014026835d028221a47da8058819314dc32c80c90c0a08ec60692d50b46536209ec005009a0d740a0865d056a04f47da9517018a2bea09ec005009a0d7432e830300b301341ae808100fe020c7368d8300b21e6474f8de721a204f468241378a6e0014026835d0282196432e808100fe020c1a88357026e31a491382e705fa360c73680590f3243446644137800a01341ae814106ae0d641a88537000a01341ae865d0102020c4b8947520b20c0c736413580821ed43c98005009a0d740a08659010a020c25388e518d214a449385e10b8104b627c84da809b001402686648233221c21b88be809b20fc0268005007e1ed409688610f26020c04285e10b8214a400289750e1e046441a412d90ca001401f8861106a14e44b887b50e1e084408cd32f105d038630e8ed0809b20fc3da804d105e1ed43908437107605c4432404d8f2633e48ba40418cca00160c0883f105e0014040807f0392045c0ba86dd0e6e3be440140058fbe21ac0c0800500820134a658119121e1b6c07041198082532c08c84ed01c1046647d84ef01c305dc92940a79e823aac1af8f22809b01040ad817d1d5a0ca403e86510d025544253811911c9010603e8081010619440209343009a029c7439333294e038473b812d13163ddc72a882b0102020c2358e750a22216a096c35901a503862e8880a81a701f40658081010620ac7368ddb01c20b6c66d40a7809a01040408083014e20ac069812d1caa038c8ff8faa825b020c0408e6f0102020c14d8e6b06be20fa069c0810106013402080a71056034c2208e750d1239ec0e093430ca201f4286812d0dea026406582810c1239aa096c27b0102020c31d812d05aa39b2096c083010239ec15d94d71cce458443183990af239c2069c041009a029c344827b0106020473d81c110564d0c328807d0a1a1fa420d80d30bae18ec33f840f01423b244c540d38102020c29f854710c60e6473885791e5e399a053d3430ca2202c2e8901d03821374455404d80821944026880b0ba24ccc80e94d3115501360538041009a01fc0418681031206146a18d6b26c23a1c09b8d83025a351a053c041009a4d849a1865100fa01fc0418e872666529c0dc85c506b6138c06981591b060b549278b0925f22964303404da686062c0c38681088e1d4c2e293612665010632880850106010402680a70316061c0c181b928ea04d44558e291bd204dc75040a7810a0204744404d808219440408085010640740268e731d061d644058d0f1f721da473481ff19f622547318e5d1cfa091c1af8812809b40747438041010a020c0c58187030606ec3408fb91bd23a8409a81371c510106328808500fe020c6c38c8710160104743901d021a3ee43b4955a8083194403f80850106361c4058c87052a22ac10594d31b4a31d46ca8953025a367c14d8d4b0982363c48e881e803f0b5480e40058302020403f808302be06640bd80050a4e147c0ee8041003e41846a98c872862172c3f984b28083149c0ee851f097619fc03e808500fe020c9e291fb117a361c33f93c5280201341df83af0632055c2f9400582f606640af9037092a1234002851d008212ec4c2887e8083020403f8083003e41846a98c8703ca172c26b4005892a40dc29192250082061c0fd83e5038a13842bf83a1005650c492680ff014e01fc041949d27ce17b42e585c520324d3465d8d751b0a362c12080051af50716042807f1b45010624a92250cfe067402091a50026148c0dd812f28b905ee0cc815f206e1a040bd81c50a4607d40c481bb23ee51740fdc3ff11a107d62918329206e07940c98041234a004c84c945c83cb218c040807f0106354c64387590d2a35446b285791ab60fd46b141c580fa1474150417b8d020ca4431808100fe020c293851f1ca2) (q (ReplayFast.packedGroup 6 0x4a342fa860f0522183423f88c5068e14dc4b885030b6e41040f48425200e222a018c0310cca1eec351820b14e229ac5338ccf13b1082e018865b03f654ac5358a6713b21c2453440318cb60f5c2f883c1041607ec4d0850329be550c86e8a130cc2453c4648030841714dc4b8865b14e229b43ea874f14dd081ea6894850add07ee44e94df0a7e140c82481fb21ba1bdc84041fb8bf21f042cd82e511d507d6110806283e7486c1e08a3506062e1476e41638be251ba03ec163268a01f20f2c2df17350016002869883a346ac54b41c58b463d8a0e0c22f0b6506ee7a78d411ea906e68af823e836709b4752418b94e2352454b416d89e241ac3b181490d62459a03dc07b0366062c00089150ca2414c4828b3702da149a0d9c18b000201ec5f98a57052603045a4865107ca01bc6898d81249648c403c8daf0026270c0ce8195065228da0b6c59105d101eea568add01820f94601800100f629341e9829b02ae3cd203dc0c11fa20f94601800125022b34060806f0ca20f941e98d291b02492c91c807b24625344a428079016a41c400a80130dde05b482f880682db19440608a3702da06544ab418b94de062c4f3419982ae04da0c5c0c10a9619441f2821700de062c33482cd044233d20c5c187018201bc12a85e70a960f940cc8bf103164c6c40b84f91326055c5e341998ca2237c17b9229068e4a342d6858b1021062e12a8217176e055c37c418780024a020c2c341030d060e1768464822717a4a3b40dd8c66555490c86570682181c3488ac910ad03060a98ae1018229bc55a8aa701ba2b6c0ab89e702264b4c56e93310e821ed43dd87bf15be1c3c37d873911b63be40bdc21108e5044e561803b0bd20844a5b8cc30d42477c9388a8281bb03040a98112818329bc0a98ab502f6503c570818301ba066406082690309030606082110316330c38b8a2910861ca433e4199a96e197c3da870f0316084401d88db028d062e8398cc316c1061e19387f10b6e077c8f088c107d503765708183030a0bfc06e418595060e7c4ab418383022b8454a9229068e23140c184131fae2dec05c81bf21420e04971867f1c0e43e429c88db1ff63cdc820909f0a7a12fc5a58191076a12e20c1d4b70cbe1ed43879073042200ec46d808325ba54320c0c07f07ce0c6a0bdcae115b6179c2ea871e82ef14e41a9415f8ca21a3c2a4882d1021054e55a8a6f02a650042f38ada82a700040ab815282b3045c96b4157a7962a9a0a9c001154e40dc56e94372802279c9918ada826f121c0e88ffd216a1cdc33d92ca826b00ec1128b3112e104b61f2905081a7513c01a40ad8a12389c348409d8cb2194417f40358ca2196417f8035013a140c32b865916820dfc1be80ef0ca218bc3188681053a42b42f8828315fa30ac05680c10ace12ca056caf1015a41042b183e32aa502b62f685f101a6107c71f80ac81a7034c1db856c81a7158425940ad95e217b42f883e3083e554c565856103e500d601a86570cb22d041bf86510b56435c6e04035813a195c32c86510c8618cc05680351f7e177c069803f15fe2d94507880881a72bc45d58a19160a4e0c5b440ad813a195c32c8b411e060df41bf8651015a2eac50c8b05042e16ac1108ee2815b140c07781c30cb2195c01f80ad1726300483d84f90d2245e417582831a9d027632b865916820dfc328809d03be435c06985ab1b8204b401f8aff184225fc4508910825b2bc45d58a19160a0f6c4c040d386fa027432b865906fe077c5a08f0301de070c328863301a62bc44cd808502322c144c08117053a526413e8f5b16d104663428129140e38c44a340d3813a43741be86570cb20dfc0ec81df01de2d0406083d5218201f407786570c5e0a7485690410506339421083e30d223f6434e40ad98c229741168ba2813b02741be84f90d220a0c58340a195e2266c52f84fb0109027632880ad13e2195c32c865116823c0c056837f03860274050822d151902b61bf81c30cae19645a0809d01423c0c01f80ad045a034c44c907b173a437451440d386fe070c32b86591682027405080ad1e0608b454240ad86fe195c32c81c3013a00fc4f4889920f6295c86e8a3e8143195c3288af115ca226456e409d96822b4c78189e5045a2a02042cb990d0a294a041c9950075020681a84d5019501fe32c832702e20ac43c789a480fb05940b180130159016e0ef832b0c6218e4a45842302a60054a0c82652aaa01d202cc4850bd241c41d2812522624852029cc2b1ad901369578041911607a2002c00500821ed40294041809a0102029c65f0c8e213a026c82f0e4210dc41d87650e1e0134029805904220b1415f81110c56467404080851092046442a405980a6013400287b70eca1c3c31e803b00c64ee402c812d10921f7442a40598652016403e919d02b63ab408e811b188e4d2c0164053809a00143db873b0c7a021403f83a500a600ec43088490bd603dc21c885509e6140c42d4053874a1c3c02c807d042214d402982c5022232e443085ed076e016c05080a50652188c9e2815722d2018202dc56500fe36a2026c04d00b60f04110405b8e1e013410881ab0589013602c870f00fa013400a83c32772020c20b83550eca0204042805a81071c3c1e193b900b217bc3b28081010a4c9c6f88049233a016e42a87df09e21362026cb3b00fa) (ReplayFast.packedGroup 6 0xcac85083851b320264845949c81074a341a38659002202047df808307ce3ee4043c901251a0d1c195921d25c642847be80e505e5020e00883470cb20cac040890106fd004604380df002207d407586650f6a1c3c3db80c301020f94060863d01f6082c0418f47025637b483940eb99ae1c5206fc0df018620f400881ad14fe1c5206fc087018600440409077007e02044b280c300220f94060867311121fe432f87b30eb6020c7a38ae3292625fc9d789bc810f037c07580df010e020437940fb90ba08ca06fc011028e06b2043c0c30102004406f8347007e03ec0a38b8317ba021a07dc0df068e03ae01f808112ca00441f280c10ce6437a06fc08100220f9406086730c7a535406f8507272a19943da87830ea24db440d8e79257a259206fc6570d1a535481a8081002206b406f87ed01d631447f840eb8cae1a3430194d50102271c7eb40df820e46d2061c01101020c745fc81ad01863a448da40c3863a2fe41a083270789021e5e888c280fb0a0c147401180fa004401f8889005e020431e865f0f761edc3c580870186274c4e189bd1122220c4ea85151365030e043807d002200fc444865f0f6a0c9c040863d035a145445094210ea213c456d40878cba0204008803f00fa222432f8a870f661d6c3da802f010e270c4de8efd09461322043c70f010e220404140878e1e220406140538106082a008c8a92452004404380df00a6088476180971de9037e0d6843f005e22a403e88c507ba037ca4283ac81bf00bc45488c500fa0f7435b40878022020405c8412802301f4454808700460044113920307dd021e03e865913424a3491488a9005e06b437e80ed0a3a1984300852d08b501f632b808100fa21cc1438cd710160d1c45480df010e480c0838e0e81bf03ec4e381ad01be149a03ec0fb206a02040b785f901d60c9c1a08c07202a141c03e40eb810200fc0b785f928424e54075865d0ff62a1a075c081007e4e5461086490cbe1ed438780eb018505be01f865711520204919868d065e0d042a08bdd033a08ac9ca816f1842197c3da87b30d7e030a0b7cbd117ba4e543fc40fb810203ec01f816f06822f444b288a921be06760db88ae82df195c07d803f0102259434685f92842437a07dc657115202041ae834724524a3466b84f902de093c143819d216e373418a80fa833b0204454824f02de48a466b8347206a0d7427c8657050e09ac07dc2c71ede39347468f431e4203ec54b827723e20cca0b7d229118a02047f640eba61a045c4ad40c38c7a2d244b780c31619037ea6f90350cae124c33085070dc502b6082842481030204136823b035a02b427c85030cca1ed4387816f272a40ac08880d923e237b416284c712dd0206195865d01be02040ed81f92775020606f823b23620e94110921f015a09e428585090cba3bdc065808125120d14a11828d0b5619949ca8a3b0f6a27ac3c1922b0bb2131a06fc32b243e037c8858035019d037e13c826d28d20cac90f80ad047606b48d882210a1203ac32c928d070a2f0407284bd033a014406f40eb8cba02b4195921f0a16142441982ff04c20d2407593e484f3235c13e40ad84da02b413c827b01661a9413ec23b035909ee13d8db31dee1b8c34886311b5642ea13dc41922ee43d213cc23b015a09b413c868f06961a949aa806284f302b411d8631232607d2056c23b015a10cc0568fbf094e139422191b0815b09b4914803f04761d242819395094e139c0a284e5081609e42fa80ad206a2e5432f87f90f6a16fc3c9941b0b7509e6914803f0476140c13687490d2248cc5ee832f189e197c60090e90a6502b625380ad04da0d2c27391b7205502b6a6a868f0c0e18c4056426f8772114a136c34111fa5414193865d006a098434682ff056203542c7854c84c300d47d84259928a41cc54942559b6e16c432b8480848f17a49eb4245aa56330c545423d8cba1b8211dcb0326a240ac8d885671f7e448a119cb0b14e108a632c835916521a3a112cb05045a281a053c40d014d05260e581490e15007600e873f12e1084e15386491986084401d93ad08c9082e339911283e713ec93241e98c420afc5b541c5809e4eaa09ec56b21250326641803a8107179c5394031806214dc32d82b10c7625c41a880c9027a247c8b24031806214dc32d86650f6a1c3c4b88211038a0afc16282a5022223940f48083146907a633287b50e1e08448398a93042507160e28083810614dc4b8865b0bda3ac47ef861a838b00c433287b50e1e14dc4b882110cba071496185f10cb61d3c7df81f2838b020c01886650f6a1c3c29b8971042241cc32d865d038a07a41ae92c7058a188417894d105360c0c9fc9090838b239446781c483d319943da870f006214dc4b8821120e62a4c3db81e925863cdc75741e98c7a0cac5da80f7176d071631c82a510a212e2041c0310a6e196c33287b50e1e197496980831c0e177c0f48225038a18e4159888d043d0716703867f0a6e0714969865b11ca31a42558eaf0606047410542258106084483982bf054a2394109c98727ad07a632d81c520120ac40b8833b064e1fd2018c537006225c40f48bc904173cdc820921b043e3b2411c84be83d340240e240318cca1eec3518031251a335c2fa8a772a5618340f48a71167a2cbc243864704d21cac72c41e999ae54ac33287bb0d46))))) (q (q (q (ReplayFast.packedGroup 6 0x46601d954b0bf9043e1eb83c111ee4204108907323622ef207dc0eb005e29c43ff84ed078246c459340eb957e0384072c63d02462dfc74240e1805e14e40708a69157e19943da870f0f6e18f432c897104220afc15288e500622ad444185b101c9038655f853912e208440708a7c81cb33b455840e1998629a206fc5b111e5016632085e91322016206ec88124fa0942067c0110241031e4ec8a6719d62522061ca7514c608b44ec40ad8bda14e432e8ed10b6204f2050c7510cee19c49eb8a76810f0adc9a5408594e20c2454b40818bda494a03fc03115b901ae33287b50e1e00ec108825927ad017631e875127ae54ea01accc310864f5a00bc0110281000e001927680134fc4001c3411ec20c9c004850303be078400b91e30d1a30fc00140178012077c6df86310c661ff42818016801300240be8dbf06820c9c35a8c2b1fd60024000805d2a0a00d434686ef05fe0ac41d4405d86820c9c06e8900807f382c4f04009807e195c81a853f00ca335c2fc868d06820dc403f80b700d619bc004805d262100267959431001101fe32b85f90d1a0dc41b683411b9e019429f903510824292035c03f0cae17e4346837106da0d046e780cf00ca40d46b689c709f2335c0e1801100d6076c9ad807f14e22ce458884850bd219d464f902280ff4d6c03f8081186101fe0e185e921ae021471a807f17dd02165e68159137d01ae32b85f90d1a0d046e78065002242941ec806a80ff190403f862d16d101fe320807f0f4d02065c68c4102ba26e203fc129090a31e2035c49717ca3d7201fc03f000201ac03f80110442277203fc001007e16aa035c001007e16ac000806b251a0bfa035c5ff00020bfc914825300020bfc91481b506f600fc11083ef00d6078485d406b800200fc00883cb295e3bc201fc001007e01ac24b85390bda00445788be50b62439c2b4853d208624a42ff85390bda15ac8738a1d043e3efc22e902a80d701ac05a80ef00fe4a34117808105fe21c43f24081a03a0dc4335407f80d6076c05b80b30a7217b403f83410d121f948208f371eda10740b0917880ff14e42f6807f0b4e3a1c32889f92a7230da03fc06b03b600fc03f8683007e01ac0ed807f1fe21d3c789407f80222bc49148f3d05fe01f60428f0314be08944b0815d151901ae01f8e990386004403585ff0c021cb477b8d4f000625740ea8dbf24521a3c578935b1e7a0bfc3188f0314be08942738c230c822f540508d4480d700fc2f6806b1f7e217c5ad86910532142c941406b8f8208bc90c8fab1e3e3e543f2403f9d3214e42f681c30022140c7df81e1069e3cf401f83e52802030457882ff010a3c0c08c82251302045c68c949900d500fe0ec81e10e5a3a641a785030bda08c434686911296208412a853a805311dc05640118102004401f8269005201f42f8946512e2214c1e0876680fb00a4008803f04d2013679b909f146900a6008803f0052197474c861d009a4a3430083bb1e6e47d425f8639076a071425c404d809a145401f404d80220134070405b8ce616e2026c011009a14e401f8029002a09a41e0890b0975013601f80111d3201341e08ba919fd013600885390052455431d403f80520044040803b007e01fc02685ed0a723db445681051fc2098c5a5404d807e01fc41e807d002200ec0148081010e0cac0ef86811656016c7f0804c810f00449cc8081007e2f4c03f803b0422021c15c87f8810f222c661897680ff00440188347118a00fc01d8029010201fc3778ab9143901fe9469229068e02ec14690411e6e310c31c934f1d9101f6040803f002200ec7ca904116962f4c03e833727322dc203ec081002200ec01f8f9500520cac90d807d068e021c13a407d802200ec7df8563047901367df8cff0ace157425c93e11aad00fe014908703022052014c04d0186004401f803b0052195c040832b0fe2061459580c7247e4694151916d0d0e16da026c011007e00ec8208011007e00ec01486590cae18cc31880810cba23d49a780df00fe2d2c06385b102ca04cc318803b11ea0844317804d0222043c25c85670ae201f203fc011007e00ec0408ffb28c207fc68783490bda01fa06fd0932aa9030e008803f007600a40ef80c30ace18c489284b881a752cc5e740c3805219640ec8133002200fc01d81df03c2195c3178f3721c223d403ec65d05fe16c42b58e391a42047c09c8df2807f004401486570c5e09a401f83c10be219742b4856f0ee2528c2d8403f8cb200a400890dd1b7a17c413486570c5e197401f807d0ad215bc2d894a305fe0e0a03ec3c1002100fe1a4834b0d0e1492014c0110cae00a40408ed1208200fc7ca8b4b0c62331201fc0110052195c319832706821ff47688f37078a034a014c6590c8618bc0088029007e1fe44ba8244805318bc0088081005225c40888211255e4db4134878c807f0204a1240298cae18c4008808110a612e41e085671f7e0cda008c1ad00fa00fc014801101860204a10832b1142039408880de81cb00a4008832b01863efc0be84bb089e0e2206fcb7126d637dc9b740c380220cac3af81ac81074f6c347407f90421a42014c0110fd602040d6802900fe0d241a086610f2245b404c8b5c80ff1974008807d176500a61a590a1005101f6008832b01021964462834724524a3404187eb03be16dc03f807d035a) (ReplayFast.packedGroup 6 0x46d4817863101a60f9c19580db068e0342069c4b30c62011c08380f301a308842099229002224040df83cb25250306a9e8bc9043e3cdc15981fd097d02c696983b909660bbca9e407fa05e03441dc807f25a617c47a5407f80fe02c406040d180fe02c4868816301834a34045407f80fe0ee48da902d0952030402190d103da4c3c22940c1a05a12a405883b9081210042d29105266502c603f83b9016240b432a8639281a09bc868903712a61002058c3b909760304058807f028e0ee437992d30cb616042c485a91f6e088425e8b3b08023ecc69f40c1a36a034402486590606022c0c192d305de4eaa058c0c100fe0ee406984031fea02c404540d3a1a203460b1808a818301fc0a380c101a201cc20940d187721022060c3b90972321431886390956503413790d1080644342c984be80ff17bc5ec90d101820ee42f78451082a46d48168635108e01fc8e740c1a36a40b42f78bd900920ee422885d30ba251f420a841121a233fc7a5820522c2339c1d5407f805e1022026cb3b0772268a022ce99241d00d603f94d1019e0114069807f006a0f1c5d44035819e01fc02680170a7217b401a80c101a23a640ff884c81bb07fc03040c1808a449403f4035809a011403f82111786125c03f82110cba00d44a280e114450136022807f019e1974026806d878244542d883c1222a3e8c0364045819e005c3f880cf002e030403f865d00160c04022849701ba445425d9231012a1aa206ec4970602002c1db856501ba07fca688c37045e302423b8fe881bb0f1c10f4045819e005c060807f008a0edc1e3821f019e01fc2f6853903fe03462818060808b033c00b85ed0a72030403f865d222a011400a8027005607fc10085b1038201842c38f16808b033c00b9115012a19741808e9900fe002c0688cff008a2e6a068c07f269e087a060c0cf0cba037c067801711e63e8c067805b119502567d18db880ff033c01d946511622162036c00b05fe2e6a02dc5ed0ef6016a002c005000201b4553407b876e0f1c764406d80da00141ae815303322b62036c07b000b042c04580050216055c570810b02822b7c3a0807e800b2b8404a806d000a04d41088a83198629ba04ac10b011501b657086650f7e1ce43dd86fb0f6a1c3c085815701162a9c53789e71df2025403689e708e629ba04acae10cca1efc39c810b154e3be43dd86fb0f6a1c3c0bd803a80db0844091400985fe002202bc4830015001606080dd15c203ec0948117296e001402b81c92616461c848865f073e524ca48821104e61ed43de82ab055a10ac36b870f0d9606c409f80d1035205d43d8814e80af52dc0878bf326160844031946512e20f042f88bf50a721e6c5fb4005a96e03ec0948117021e199466087b50f7a1e0c36b870f0b3a1b2c721892b04220864215800503922a9a002c057028604fc0368133000a0e9c33d817f02f202540d286cd0d5d04ce35986d10f4605d40d2814e825303745a680fb021e2c640e494b7021e2c6468889fe81f724f409980dd139252dc32f87b512d603ec0188129138504ce06e83e5021e271445289bb07a616c41818f5481f725ac07d813281bb01ec06e4133821e048206ec13901ba04cc06e80c1127a0a4c09b41338182121c9e5823481bb043c5f880dd152e27045388b7514a9037656c89570266030406e8a6e82672a0c56c8133027216644ab81cd15c203042438351021e3a1c27c85170efa1ce40ab83668273043c55341338e66030433287bd0ef2043c5538ad925e2255a094c2170f09048e01883ba8233044428c410f8002042e0088ae081f7084c4bd40ed8536434c17d8d8c81d716c4676405b850a3722017c47b21e5002e02d802f295a002c55d40e581ca3be206ac65106a20d340af817701a90396406873080170394550810b0f3a1cc4076805b005e03ec4f0829301ca03ac0058123053641e477c8c9d065e070c087901d108a2dfc2fa85390c2611fc1038cc71ffa254455b8cf7069d042e07680fb13c20a4c07280eb0ae6048c387829b193a1d445bf802f0a7229a402d800b0d0242041a9821128d903b607d89e10526039407580ed0215043e9cf8fc08217048c02d8ab114d217a49cf94ce81db016c01789e1052619442b9800b0c32190443d8b230f4a29c428186811342030407684ff29fa13e42828e1514ee14e41a78353016a0a6c1968dc3036503ee53e80e500b615cc4f088b9045a0be478140eb80b6000402d80eb0caa00bc42280fb11c22eec4d094fd198a1b7c4d08355093e08dc54d40fb805e016c281874f156e071c23284f3156103ae53e89e10016016c328802f0d022c6c55085210dda2af423080eb06221b7a005ca6901ca2a8401785f11562002c5dd84f30a062ada005c02f01ca016c58d85ed157a17c455886410bbe048c3e38fc1267a1dac1978ab71d0e140c27c8ab300160302075c05b0ca210b408581ce81cb000402d40e1965e29c202dcabf01c203940178abf01c203ac31e8a6900b6005c32c89a10a06199409a80c1156600c43da87b70422220c957870f057e0444152855f00362c941a880df1465016e55f80e101d619ec31e80170a0619940e780c100621ed43dd85f10782016c4d386a30e3a26a2075c0e1005e03ac55f86650f6a1edc38780fb0a0219ec31e817d02320f5c1e0810f11ee082c840954b152d)) (q (ReplayFast.packedGroup 6 0x14339898900fe299c539863f15a901fe06489b1151e20dc55540759fa2001c80e88d11232009403a801e80970094003901d1fa2234400f91ed1342012c01c891903ba343480e94130b16034201cc025000e40747e888d1003e47b402580010a4e28f4686945d09621652012c0071d0e13e480e8fd111a2007c8f689a1074a012c0008503000a1944287802528ba0144258859516ee0bd40d38637056a0acc158890b1dce05a42938ecd08fe112c51e800b11e201fcaad89e513de10d401c40258002001c80e941311a2007c4d08025295a03542b08681065a077436380bb00f62bda012c007203a2344743851d0386000400f91ed0096140c00286730e7a00940058d0b1362036405a81dd1bda13c42d68fa50b1617e452789d9100e1b641784025803e201401285f5074a140c0028093192618044f789eb1176278a049cfa50e7a00143398c050efe27644f592fd1259001e468801f00020cbc1ab80070b4e0fe4049852703863e9439e8503000a19cc40289df19261f440108c0481273f44468801f00020a6c16c8075a3da012c686400781264ccc1a88fd105aa0b641ab88d1003e3fdc02580010ca247b44d082c70a060a6c686809923da002c6858cd10a0a140c00286731ae644441bc8c93065a01d46ed86811afa158439e800680eb01d4a2e409985360e548f6844b087a3f64a2e8075096248fc31d867f0ab244447c89362812700047e882d911a2007c8f6804b0d12024c28f8a3d1a1a1a2428f847111a23f4416a8357003e3fdc4d08651016252b43638559013102c623885ad100a16043808099984a2cb2049c689003e2614468401f9fa2000417c88d10ca2024c04c801f112d0266049903710ce03e2049c09900020a6c7e882f91342024c02580c10162002c81b8495091a0344686401fa9be162400f94d881a320b411b923681633f4400082f911a20f9468681e505b20b5c05885ad20e22c9204cc0930132030428f839b00ed02660008fd105f20264249848f11a2034406cc5ad100a284a068c099009654f204cc0930096140c00280d9295a50046018f97018211fc4ec80990c82034206ccfd101b217d480e8ff7266638b4049804b0002140c00282f905360d4416a80db01823f640d9945d2526278c08889b109de0bc496b89d881b719441ce807681b312cc2548e2d0126140c002873d100a0a8403b80c108fe0342069c29301a5034633989e309de4852064c64125d10266a56907113da17dc4f7409381261f3c25d409391a2149c1ff90ef0975012e46882210aca012c06480c12182149a025c8d10442158c34088d120ce3f440008221053650040058565208252b489688b70096158c79b921b0a060a8428385051fb204bc4838099083a126405a91f5189609c406c91970c0e0f84a2e804f02060be4476891b1a6a0624163809301b6092c78580d12296349206dc1f70bee27b206cc8d11fa208842ad8563295a00047b680d505f10266281849326020264563404b91a208842b29401295a012c9258c030182469407390dd035e12ea069d3ff20f1034623184671a4d0326a569401180503067a88401001502c632882cf203902660658ddd2839024e0d0819f1c2100e626592930366052c74d80391a6901fe26581b302963ada03ec39526c501d60838b010cc2149a029c035009300c406f40298a060012010c021004b0004816863100fe0b4a010c021019e0094010c5f100420ee425991b5020618d4924402580fe009401080c100fa40bc4e880050092179c339800d005101265388973162205245a24029a40e2a32012c19b236a024c024820d004301f4010848f202e063a010c3b9097601fc1dc80250bde3efc18081970042008c08e811b10720a7c01490d31e4d00a603e8111205e001403f8131005200942f78fbf00fe0c04010802302224b4c00e8f3d0d36197c1088f030f6a167406140298c7a2f7432f87b50f6e1c3c06c930d00a50096010802b00fe0ee44d7902f004a17c4134930105f643440c693e4804b01fc817807d00420ee400b84b3004a063404c8111135e0014014807505fe088a03ad43b25ea0c0471b8a8914f613b410592d70eba2c149d78b4480533efc04540258c6200ac011807d205e01fc1dc9301004a09bc7ee80290d15009633f863100fa40bc248848900ea3f644808f770d1500861dc802128fa0d52010c11d00fa01fc33f8355004a20f4010409b89da1c3c06c407d809a532c026832907720e8c8da848f1d2e046c04d8799010d0136058804d00fe005c2f78011077212cc0818635024246d402780c8809b0134068807f01824b4c79e82ff00fa2bc2068c04d00fe1f84060404d809a02c61e88146809b02c41dc80470a960132058d02f13a218fc2a580050ce60ee405885ef2a6a102c77f87c709661dac2508bed011502c61dc854b096646d431c845d016103065ac8bab18ca31340ae89d68163022caaa903504c901fe81780b10182022c81b80d100fe02c4060808b205a12ac31c91b508ba041c2488489105a022c38086e68163030405840d181820344058d401060602c2068c07f0182123c2448491077246d4816811d03da12840458005299607ac03a867f032651f422b8701081650cc74384f9037e0884949885d136e134a03ac6811666113403a88f0818301fc247848909220ee481480c10966) (q (ReplayFast.packedGroup 6 0x4863728cef0b461a7c7e980571e49034e2f4831f06460cbc14286e501a6168c02b408f8562021c024810f00960184045864118d21284014808106a24c647de80388093012403a806a809315cc02e8087058e08b40248aac810f051c418804b82fa0284025925326d2021a025d4cb015e13b4025817d02e201ac0758063094607ca043c329029e005c2078329029e052c04387e31959012e0be9253011e22cc1a8804a811f02bc929936901aa13cc0be80eb00c219042ef832902ea19cc0908111011e13ec031414b8296055c0ac417586524c1c0a7801702b2021c2078157174905be0068011021e042c10a8060819f231c06040cb81a2045c067400d81960444006947b0e9a41348ca40cb800204440ba81e106e207640b7817708fa12d431886350c72006c17f82f5051a028406541778002290a0bac1110976149c29183fb116905be1b880010da60bfa006c0010019031674394130dde031489a416b875e0ecc24b4097812e30d401e855517fd059e00b84b482773b14727813b1a6d0596237913482c7005c04c4105820a21da005c3e9001501be037800a82c3121c005415f87a6002a0aec4cd0841056e2668166800b139c002415989d600120abc41b0009054e2858004829f056c002414b895a00120a4c4af0009051e0b88ca28287196c0fd41418b4a2c7209fc67f11cd04f614485ce8273001c3fb4137800e07aa02dc05b1e7904d633986bc82670fb400541318cae186a095c4ef09e600142818a708253121406840fb81f6140c00284f1018d049e42e89b11b9637b2091c941140629740958a2482430184903806a823329c40d18a968023004457740ed802203b2006c0110019044e0088a98821f0044578410b80220f2a07dc0111f1903de0088c2281e7004486940eb802252ba06fc011067d0376008888e81b700445a240d580222b2a068c0111671033e00889b8818f00444b040c380222c82058c011160902be0088ae8815b004455740a1802221b204fc011153d01ae0088a8c80c7004456b4061802229e202ec01113e1014e00889728077004412e403980222bca01ac011277d00c6008868f2106314a00ed3910009005e25380048023005c32e8011003a1964018808b0bda14e44b880dd2082424c3a780608063004432e808b003a00c401d801701ba2e1c55c401d802200c401d80170cba00d400e803907622ae40454039803a19740088035002e022c2f6853911b60ef4820909323620182018c031002e00ec008865d01163a642f688db015e00e2018c01700760044018865d006a022c05688b280930a141209509118100ee01880170cba004404585ed0a723b4429e804100a6084c01d867b10860b2c035403b8062005c32e801101163b44108804900a628c43cf8539008200ec9eb4053806229d432e80310022022c00b85390082251476880490c7a4cc43dd87bf0f6e1a8c39c803b018e1dfc53885030b2d010601080ea80772624253934f212608bc2fa860f12760a4c27b8aa2806300ec018865d035a022a01dc0210062005c32e85b306e500c6018803514a2005a00ec0210069005e0678053003a00ec10880170cb21d3c0208017006219943da870f03d200143dd878b058a04448cc800b00ba13bc4d68c1d112226d202ec0050ce64e6498b405381ba005a01dc65d01a2018a00ec01700a604d401d9465243e0072029c65900221974018830305de01369a793aa8093197431e80490a1e014c067805d02fa027c005804d0cca1c9c01d825b0f6a0844050409f80ba012433287bd0ef21eec351850f00a605f400b865906a21c9c2438475013d01760678053009218f429c80c3002200d433282b10cb201743db88e51f2e02c2061c0cf11b614e42f68053009218f452880211f2e14f40618665056219643db88e50161030e06780110cba0bec4ed8f030426030a057c15b01b1014e06780af0092014c06d800b0cca1ed43de870f0ef2035449984f500224bc450d40db815e014c0248021077a00ec33282110f6a1ef495791b10e1e1d943bc800520e624cc0b58a2080a702bc02480530076084433287b50e1e41cc50f84f3048d014e32e802100a502be05780db004200d406ec01100b9036e4fd89f50cea012408989fc815f02bc50140d18be200841e0852e8093034406780110092017601085f10cba0f049768331001600c441185b1060606ea024c0db0cca1edc31e804914e201744fd40498092018c10886650f6a1c3c08b82c481b7012433287b70c7a24fc06d805d1271036e024892f019e034432e85f100420f049768031042216c408c92ae809319740248011011501764418028809327a402480db007608447cb85030cca1ed438787b70c7a001402e80f7182641cc50f40db81a201d6194807481b30ca48c88ffe8093034432e802100910356839821116050346008812113b6084c4ec40bba33a0012058c20b000902be0088126813313940024093a2f2001203fc5ef149501d634093a506a210a478e804b8b8e1b4a01cc02117920a2c015854701b9009675d8f88803f19043e24007830e007c468800704be0e441f98b1c800f2684a7e803900960094003901d0bea3a1c7e888d1003e2684000865103c602bc03a82d70b163d942ca839523fa00543b689cf065a1a04a7a819b11a2007c000832d0d0215842ef83a50a06) (ReplayFast.packedGroup 6 0x409c0078847081216945ab407f80fe000ca00822080ff01fc1268eec80ff37f403680030b4a3d7433380671e1a01fc25980c109522d5a03fc00100a20ebc258928b010202d408d8ec700fd020681d81b880ff000487d81e71d7901b6468800280d75004001406180020182031c0011549018617c8f5c80bb3f44001401da1fe007202bd0431a11001e0008003000e29c402e81e700ae40dc27a865102c2462405f8777065e1a8c34685f50bf223e453b40578006001c53881c900c2008402b863f09ea323436280e513f50186001800714e207240b08235052627f40308a0480bb000c000800714e2079c0e58c8d00ba00040018b1f154a001c53881e700c2008464587a7162901860018c0302be3ada02ec0010006001c53881cb206e05844fb806f19d248e475e4059a06e000a02bc003004250044148b351626280a02ac0011a1a27da000c0010005014e9e78496809b05842769214809728b45fd838717f9012601089388017000c00582930002079c0aa9335191a322c02487a715450126010889300de33a2005c0030002079c0aa9335191a322c4ef892d0f4e278c0108b3b112605846748ebd282a43dc7d28eb70782002c75a40419a1a1cf201cc4fb1d8100d633982c910522b147048217004900c61f180c0804b009477984cf1cc9007e49f8d171395004624b80c0801b001c001c011015a0034001401981120122006c00d0032005c662400d801a177c07b8035003e00640108a91061601b40a185b0803f00640108a91012a0f04838801101e616c414d8255066204c42fc813325b612740b2400d800600c43398011003200842f883c1001a03ec03091a90d46007ca3280f305360cc430a847f0265007e00f8018806300c404f84ed01f6006400180611402084483987130e1a1e2c38c801900060f5c1e085f10042018c05788c92a0e01ac509807f021e00e4298864b02be044c2bd40318ce6027c0308003055200647f18151187100767ef81628033022c008c01d000600c401c804b0022010400c8bf9180e03ec6e9876d2319012e32b85370cc5010602e80310072004403090c7013d00c60018021003a0dcc30e85b2805b005c81380ba8053005c82e401d803a000c00fc5f1008200841e086350c5e0134976401d8b56042c110805d00c2043c008852b00060084a7d8111190a0f7c775815f00c5003601892528013052c0ac81490059000e0318061001a00740048641000604443d581668007000c00680fb01ee4b5a00ec0fb000603dc06880cb25ad003606a801f0f3a1c6c014800909e6007419580030cea03dc025864125ae044400683a509e612148058b470875012e004801d0a1e000c07b805720161d5c0e184f9245202c4157901f065e1842014c773003f03dc00484f300061a5c030401d8012000c07b80d509e600a400e800901aa007c32087ab00c5007e00e800901aa036c27d8756803b002406a8017003e102c04c84f9003a1dcc3ab401d802e007400480d5000619d402a903d0021007e00e800901aa007c00140298ee61df434b87390186037c7fe401f802e19d400f918d0249007e00b903d25e9007600480d5090a143c001867501ee125c00f80dd0186036c01480170096102c7ef80590ee6402c3ab81cd09f2014c049801d09660e940928ca909820e4c97a8c77078e470c3a5805a80b312142798caf0ea1012e00480030a1e035400f80db0052005c24b84850cea026427c8caf0aa100a624287ab2a2613ec251918f0c2e4bd401c8757081617b43ba95350eba043c0af84c4803f007c004800301aa13cc07b8675055206ac7f1401f8012000c06a84f301ee19d41548fe302220c1432092cf0eaa12141d281250816059c2f2803900b2004467984e9021e227414a88a2801b04d405d4009801202bc00180390cea00a403086410142035420684ef2a8e1d8c3b788d9021e195c031836b270100260048061015e000c00687050e1a007c0b787f10052000c063816d0946018a00fc00d00520c1432b85f929be227429f8cd7065e075c12b81050bb9002603080af011600a4001867501ee02b406a84ef0102032402e4003813e035400181810011000e00f8003014e017414d82fb193603dc07d8c990cfa1ce43d486a30116012c05180ed00c203ec0359207015a031c0b9836681471b0c0518e1b014a02d44b4824319dd029e1a8806100ba03ec07b80ad018e029c01486d30ce617d406440a7815e03ac69640038522000c0794083810644d2002c00502b1023e75f8eb9099e397a046c1e7186a3384091408782c21832040c02909de17d4043800d0102043c919861d09f200e420682a905821c347c28062810f00a427785f50c82021c01c85f7021e4fd419780f30e8e02b2043c42701ee00a427785f50552190418286750f8217b4117806311361d6404384a302621a6c08783010aea3c0a043c6590da61a2ca1888aa810317d42fb8039045e095c21380f700521fc406384ef0619016e32c872e80af04a45384005a6060012025c0570c2901260468158807711dc43b40318bde00ea00fc0870652007c06a90dd0115007e024810f084e017404380ad0096028414985e90536023c030808b05f6326c02d8145029e13bc00f94cf0ec60cbc04094df0cae00c4a4f8dc302ba029a02dc2930652036406982b70242016c78e91cd0641)))) (q (q (ReplayFast.packedGroup 6 0x9e0068625090a00d40138bcb013e53144d94055801a189401580350119013602e802b00da003405380b9037a0d6411480af032216bc2fc8057096500ae02e806d001a029c16c80c9015e0534146858b0b3e40ec377802b009a12c400b9071002a02c40598073108e008424d404d80ba029c03682d9015e053481d80bb009a01d4086858b051a1bbc1048205019200340b384bb0196005433f80db0bb6065422286d4809b017403682d9015e053422e84bb23da003404582df28b900f602e80a705b606f400a402d825240fa015c05d05b244fc0574015801a0052013c00712cd008e0af89588037030c23880dc802b020c05d40118022521443e801180da003406380a7002200ac0138023002a16b41e0953d005a005400885ad078202dc2f8802b07ba030402980e72a7a07fc25d8033004e00f405981ef226a240c2da805d0176427c84b81690366048c69a8b3f00d21f4c6368ea2802b031c00a8023004e02dc015801107ba125c0608cf31ee23b24053803d016630940304011814a01c400882b30101004603680890442006c00885ef016a0134133806d097a0152026c01b002200cc026867f0046009c00a8f31014a00f40158c47176218ec033849326d21db405d4067816e149c07a9369088e113c7f480ce809b019c008c06d011200ac00a83c9001a01340084067814a01c4040801b00da02242f78351016602d40498267133d006e0638239002a00ac0118ec90166009c00d812f1b99006e033800d092e006c0638239005602dc0118027002a3cc405f80670d120294764863b01ce02dc015801708ae0194481401b80ce008c01380151e62029401580c71d9201b431d80b30962006c5964067818e005401580231d92009c79880a5007a02dc0598fe9018218ec25880a500c3006ca2e4055811208840118027002a3cc407680eb08d2083a01ec0e301e203a401e804d018201549bd80c680ab12c401b404d816e472201ec06d00ba003407880e901de070c05b80b30056009c011801507ba16b40608f710aca1584063805b011612c4232816724a644d436a80c3017603742ed85f5065e0b6412b8029007a0d8c39a86a31a1a3e5c043403d8ce6036402a8641009900a604287210e62019c0628364801f37f47ae800f2462027401480810152043c01e84b126f6161403085f512fa468c65882a50202023c465892100de1cf490a860d0f3a1c3c160812b13f501be0078dfd246201bc698408f91ba480c33c880480c33d746fe800f0052020404e800d015200f4258858526f601440878061167602ac04b92d5011e022a055c58321e202f446940979eba37f4007809d00520204006810f007a018459d84b126f601441d28ebd25aa14fc04b808f823640e402f867f08a9018603e80cd0c6e0b5c96a403d9eba027401e80a88053003c6fe8061246200a2030cdfd1eba003c04e800d0152015e2d68003815212c404080510ac215641db86810c76242c0c482b31d920b5472b81591d32000a01ed2310079012e2b28908807b030425980570952044a014c0570181003e0078dfd0042012c3e787cd00e6434429380b7007a018400b84b1095244d443b80291eea3dfc6d38f8f1f1213042188a4080c3012c82e806c807b37f402587c31c9100a602583f700d9003e0078d3100d608840308f5d1bfa02043e18fb30f9a02dc3e78527008601cc88c802100d600f4145802b00da10a4014905d07ee51d489a8877011e04b40928e1c807b149c081803d07fa253a01ec103007a03541fe80aa825b048c3c08ed880c33d746fe804b0f9a02dc05a80730f9e149c03082d900b21aec00b91350175012e0078d308003000402540c580024cd2001c0c50005025e0008096824f0004093408d80020232094c8d50005049600089b6824700044914121800247fa03bc0770005017e000805e82270504001410fa95a000a085c0010272000a07cc0f9000500f6000803c821300044cb41059612000a07dc109000503de3738002806f000c000803681e7000c000813681db000c000891681d70004378800281cb000447140df8002117a06ec1d30005036e4ae800281b3000440040d780021fba06ac0011869034e00090fa81a3000438140cb8002319a064d4130005031e0c3800281874ccc00140bfa2c2000a05dce87000502c69178002815f407400140ad80020cb2054c6690005029e32a8002814b194c00140a380022662050c0011629027e0008bea813300044b14095800224d2049c00106b5022e00081e681131684001408180020be203fc5a7000501c6336800280cf000455440318002260a007c031001e3cec019c001053500c6001800f1bfa3d742d2803300e23ce40008067120a09fc4d5823f096200ac018407180020a6c77d4033801e00cc12480030b4e000414d82211db100ce00080030b4a169c007803300e21674398879d0c2a184c2f385f5145e4fbc1b04071940a280c2f38db123cd00ce0008f5d006607c403f86e90dd6416c35580710152436203fc1f1006608740f880330436000c2f3800f0c2a1e74387879f1eba00842d2866700ce467c160807f074a0a94259894d002e13bc2768a4480ff179c30a879d0e1e18fc9c291a6801f01fc00780011eba3bb4867824b01ae00cc0968378801f000c000940100ce37f47ae9019241e267492882031412) (ReplayFast.packedGroup 5 0x42640c884b48017017401580a7056a0b8c17a4009800600ac053863705ea00f40b34005805601b405382b106a203ec06480af05ea18d48d1813d263d000e015806d001a00240058075023a046c0018639095212c400b822900aa056c061802f000a016430180790182240c072813f00a5001606e801b0069000e02e8111005601b400680a7096647b40258005007a000c0098021061e003c00a86810b7a00cc9498d0d10ba12144f140158012004c00180210be5004e001800500da029c259804b0016046c08e800d0b5a004c9bd83b306aa2d5402f401380ba01b48f68111005600340538497001e00fc03e82d51a1a428400a400380ba12cc00680a7021e000a002c06d096647b4005811b023a01d40048111005600340128019000a02bc05d80f70bea054c15985af1d920d5472b85ad02d624840ac87ed001e45043cc80f501c2074414887050f421c4a002c05d0032009403680a70966012c8f683a50016046c08e807500120444006832f05aa0b6c31d839514b214a40588021061e04140028921001e058c0a291410d12046494980270522004c0d1848510962f2a009c0131ffa1cc43c1854f16cd004e24280a0801700ac03680a70016007400993e1139a040c8f680331a190076005810729660034015806d023e427c0288043012218e400b822900aa34340618591005e0302005c05d29660034045802b00da007408f80510086024431c8017045203dc01e8055018600bc060912f001606ca00ec00d01160024015806d014e004c15a93e101fa273408182f50ab247b419783510e7a1c449498a27024d0026015806d014e01343dc801f002e12cc0488019004a00741d785af00b60bd4413854706a2046c07f80090b9202b4340401d8b5a0074465402580da005c05384b30032156403d8c24803f0174026811100da00340538015065e0d4400f8635095212c4a3a8055018601942fa8025225e00e416e804f008a3b3c85d822100d6004201cc06d24fe11fc0159071008202c40108d0d0ce60034704860d242a026c3ce402580da030c017800d0182224c868810b005a011c035802111e200ec11085db04ae0094092885d0072048c7524025804a062a02ad13502ca01dc01ac0b70f9a030200fc05d014e013400a82d50f720444015806d001a18ec259858d0ab247b4058830f001e007c0619135215a0344013c1b30c1204ea00fc05d00da029c026801505aa00ac2c684b30c761564058830f23da0e9408a8547072e14a404883510222003434485c30b9a1a042de9243003e3b3c0199110803f02c40108055052202c4010800d0c4a003c339802714e22a5c00f94c50001)) (q (ReplayFast.packedGroup 3 0x3747cd85f51a1a002c01084650161002e006832f0ce6001401588771f2e176c4f18257052a13bc0148011090a01ac0209214800f000c0368167097600f48f6945c80030174001800d0116002416d945d005a2c5c0008007125e0a4c04c400180ba002416d800d0116000ca2e802d00da49fc002800b022e37640e48117001e2c5c305800103963762000ca970002035c96b400b80ba002416d800d0116000ca2e802d00da0b54002802b01f22c5c00582a90026025405180632542042403f94d10045004e036800d0116000ca2e927f0526034c49f8ebd090a01240b0400b92660a4c01840098012002c05d80030056) (q (ReplayFast.packedGroup 1 0x4aa18ddb000600dc25a400180020014001802b00da003400381c30216048406880df01e6036c6ed8167097612d42548009071244d431a867f0186) (ReplayFast.packedGroup 0 0x18e001c06d800d01a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32924 : (runProg 6 (evenMask 217) (s32924,get4 s32924 0) p32924).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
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
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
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
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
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
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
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
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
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
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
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
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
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
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h22 h28 h30 h44 h52 h56 h64 h76 h84 h86 h90 h106 h107 h108 h110 h120 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s32924 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4122 u22 22) u84 84) u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z845 65),(R (R Z5081 u84 84) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1866 u108 108),Z5648,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u127 Z2866 127),(R (R Z7167 u44 44) u108 108),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4280 u90 90) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z5213 u22 22) u86 86) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u56 Z2038 56),Z6247,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128),(R (R Z7360 u28 28) u52 52),(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z4546,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5322 u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2429,(R (R Z6814 u44 44) u108 108),Z2429,Z2429⟩,⟨Z3519,(R Z7590 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z679,Z4964,Z679,Z679⟩,⟨(R Z1656 u128 128),Z5450,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2640,Z6971,Z2640,Z2640⟩,⟨Z3775,(R Z7825 u52 52),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4158 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R (R Z5106 u84 84) u107 107),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨Z1921,Z5687,Z1921,Z1921⟩,⟨(R u57 Z2941 57),(R Z7217 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z296 u86 86),Z4340,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5235 u22 22) u86 86),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2083,(R Z6551 u28 28),Z2083,Z2083⟩,⟨Z3333,Z7428,Z3333,Z3333⟩⟩,⟨⟨Z493,Z4658,Z493,Z493⟩,⟨(R Z1497 u125 125),(R Z5350 u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2502 u108 108) u110 110),(R (R Z6846 u28 28) u52 52),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3591,(R (R (R Z7683 u44 44) u52 52) u108 108),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z710 7),Z4994,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1704 65),Z5486,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2694,(R (R Z7018 u44 44) u108 108),Z2694,Z2694⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4205 u22 22) u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z967 u84 84),(R (R Z5139 u84 84) u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1954,Z5736,Z1954,Z1954⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z7268 u44 44) u108 108),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z328 71),Z4402,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5259 u22 22) u86 86) u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2207,Z6731,Z2207,Z2207⟩,⟨Z3388,(R (R Z7483 u44 44) u108 108),Z3388,Z3388⟩⟩,⟨⟨(R (R (R u12 Z571 12) u28 28) u44 44),(R Z4915 u84 84),(R (R (R u12 Z571 12) u28 28) u44 44),(R (R (R u12 Z571 12) u28 28) u44 44)⟩,⟨(R u127 Z1583 127),(R (R Z5385 u90 90) u107 107),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u121 Z2547 121),Z6894,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3641,(R Z7735 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u71 Z751 71),Z5029,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u106 Z1755 106),Z5526,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2744,Z7060,Z2744,Z2744⟩,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4231 u22 22) u86 86),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1067,(R Z5179 u84 84),Z1067,Z1067⟩,⟨(R u7 Z1992 7),Z5838,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z7303 u44 44) u108 108),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4489,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1376,(R (R Z5290 u22 22) u86 86),Z1376,Z1376⟩,⟨Z2336,Z6779,Z2336,Z2336⟩,⟨Z3469,(R (R (R Z7527 u28 28) u44 44) u108 108),Z3469,Z3469⟩⟩,⟨⟨Z646,(R (R Z4935 u22 22) u86 86),Z646,Z646⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5423,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2598,(R (R Z6928 u44 44) u108 108),Z2598,Z2598⟩,⟨Z3724,(R (R (R Z7763 u28 28) u44 44) u108 108),Z3724,Z3724⟩⟩,⟨⟨Z804,(R (R (R Z5061 u22 22) u84 84) u86 86),Z804,Z804⟩,⟨(R Z1816 u107 107),Z5591,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u62 (R u56 Z2774 56) 62),(R (R Z7091 u44 44) u108 108),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,(R (R Z4056 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4128 u84 84) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z853 65),(R Z5088 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1870 u108 108),Z5657,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u56 Z2888 56),Z7176,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4294 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1171 71),(R (R Z5217 u22 22) u86 86),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2057,Z6331,Z2057,Z2057⟩,⟨(R u127 Z3257 127),(R (R Z7384 u44 44) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4602 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1469 u30 30),(R Z5332 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u127 Z2441 127),(R Z6827 u52 52),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3548,(R (R Z7614 u44 44) u108 108),Z3548,Z3548⟩⟩,⟨⟨Z684,Z4971,Z684,Z684⟩,⟨(R u1 Z1663 1),Z5457,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2645,Z6977,Z2645,Z2645⟩,⟨Z3783,(R (R Z7833 u44 44) u108 108),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4170 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R Z5115 u84 84),(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨Z1925,Z5696,Z1925,Z1925⟩,⟨(R u57 Z2946 57),Z7232,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4350,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1242 57),(R (R Z5240 u22 22) u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6633,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3351,(R Z7446 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u12 Z503 12),Z4686,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u126 Z1536 126),(R Z5356 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2507,(R (R Z6865 u44 44) u108 108),Z2507,Z2507⟩,⟨Z3610,(R (R Z7695 u28 28) u52 52),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z722 7),Z4998,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1718,Z5494,Z1718,Z1718⟩,⟨(R Z2713 u120 120),(R (R (R Z7032 u44 44) u52 52) u108 108),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4211 u22 22) u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z973,(R Z5143 u84 84),Z973,Z973⟩,⟨Z1962,(R Z5800 u107 107),Z1962,Z1962⟩,⟨(R u57 Z3022 57),(R (R Z7283 u44 44) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4424,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1358,(R (R Z5264 u22 22) u86 86),Z1358,Z1358⟩,⟨(R Z2213 u44 44),(R Z6738 u28 28),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3433,Z7494,Z3433,Z3433⟩⟩,⟨⟨Z609,(R (R (R Z4921 u22 22) u86 86) u90 90),Z609,Z609⟩,⟨(R u127 Z1588 127),(R Z5391 u90 90),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2556,Z6910,Z2556,Z2556⟩,⟨Z3647,(R Z7742 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u12 Z770 12),Z5034,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1761,Z5535,Z1761,Z1761⟩,⟨Z2751,(R (R Z7064 u44 44) u108 108),Z2751,Z2751⟩,Z3875⟩⟩,⟨⟨⟨(R u12 Z155 12),(R (R Z4246 u22 22) u86 86),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R Z1074 u86 86),(R (R (R Z5196 u22 22) u86 86) u90 90),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u7 Z1997 7),Z5848,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3118 u108 108) u122 122) u128 128),Z7326,(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R (R Z3118 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z365 71),Z4505,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1386,(R (R Z5296 u22 22) u86 86),Z1386,Z1386⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z6789 u44 44) u108 108),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3488,(R (R Z7548 u44 44) u108 108),Z3488,Z3488⟩⟩,⟨⟨Z652,(R (R Z4943 u90 90) u107 107),Z652,Z652⟩,⟨Z1633,Z5429,Z1633,Z1633⟩,⟨(R Z2607 u122 122),Z6933,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3738,(R (R Z7768 u28 28) u52 52),Z3738,Z3738⟩⟩,⟨⟨Z808,(R (R (R Z5066 u22 22) u84 84) u86 86),Z808,Z808⟩,⟨Z1822,Z5601,Z1822,Z1822⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7112,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4138 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z864,(R Z5095 u84 84),Z864,Z864⟩,⟨Z1900,(R Z5674 u107 107),Z1900,Z1900⟩,⟨(R (R u56 Z2902 56) u64 64),(R (R Z7184 u44 44) u108 108),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R Z268 u22 22),Z4314,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1182,(R (R Z5223 u22 22) u86 86),Z1182,Z1182⟩,⟨Z2069,(R (R Z6387 u44 44) u108 108),Z2069,Z2069⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7400,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z440,Z4624,Z440,Z440⟩,⟨Z1478,(R Z5338 u90 90),Z1478,Z1478⟩,⟨Z2463,Z6834,Z2463,Z2463⟩,⟨Z3566,(R (R Z7627 u44 44) u108 108),Z3566,Z3566⟩⟩,⟨⟨Z692,(R Z4982 u107 107),Z692,Z692⟩,⟨(R u65 Z1689 65),(R Z5474 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2657,(R (R Z6988 u44 44) u108 108),Z2657,Z2657⟩,⟨Z3801,(R (R (R Z7844 u44 44) u52 52) u108 108),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4192 u22 22) u86 86) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z938,(R Z5127 u84 84),Z938,Z938⟩,⟨Z1931,(R Z5723 u107 107),Z1931,Z1931⟩,⟨(R u121 Z2956 121),(R Z7248 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4374,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1274 121),(R (R Z5247 u22 22) u86 86),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u106 Z2171 106),(R (R Z6675 u44 44) u108 108),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3373,(R (R Z7457 u44 44) u108 108),Z3373,Z3373⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4906 u84 84),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1554,(R Z5365 u90 90),Z1554,Z1554⟩,⟨(R u57 Z2518 57),(R (R Z6874 u44 44) u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3615,(R (R Z7708 u44 44) u108 108),Z3615,Z3615⟩⟩,⟨⟨(R u71 Z736 71),Z5005,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1741,Z5504,Z1741,Z1741⟩,⟨(R (R Z2717 u84 84) u120 120),Z7040,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4220 u22 22) u86 86) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5159 u84 84) u107 107),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R Z1971 u110 110),(R Z5809 u107 107),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7293,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u7 Z336 7),Z4442,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1365 u28 28),(R (R (R Z5279 u22 22) u86 86) u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2313,(R Z6754 u28 28),Z2313,Z2313⟩,⟨Z3445,(R Z7499 u52 52),Z3445,Z3445⟩⟩,⟨⟨Z626,(R (R Z4925 u22 22) u86 86),Z626,Z626⟩,⟨(R u127 Z1592 127),(R Z5398 u90 90),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R Z2582 u52 52),Z6919,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3672,(R Z7749 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R u12 Z777 12),Z5040,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1771,Z5560,Z1771,Z1771⟩,⟨Z2761,(R Z7072 u28 28),Z2761,Z2761⟩,Z3879⟩⟩,⟨⟨⟨Z164,(R Z4256 u90 90),Z164,Z164⟩,⟨(R u7 Z1135 7),(R (R (R Z5201 u22 22) u86 86) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2013 71),Z6039,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7336,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4518 u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1391,(R (R Z5305 u22 22) u86 86),Z1391,Z1391⟩,⟨(R u62 Z2358 62),Z6799,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3498,(R Z7559 u52 52),Z3498,Z3498⟩⟩,⟨⟨Z657,(R Z4947 u90 90),Z657,Z657⟩,⟨Z1638,Z5435,Z1638,Z1638⟩,⟨(R Z2612 u122 122),Z6941,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3758,(R (R Z7799 u44 44) u108 108),Z3758,Z3758⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5071 u22 22) u84 84) u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1845,Z5625,Z1845,Z1845⟩,⟨(R u126 Z2815 126),(R (R (R Z7133 u28 28) u44 44) u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4146 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z884,(R Z5100 u84 84),Z884,Z884⟩,⟨Z1911,Z5681,Z1911,Z1911⟩,⟨(R u57 Z2936 57),(R Z7200 u52 52),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z288,Z4324,Z288,Z288⟩,⟨(R (R Z1229 u84 84) u86 86),(R (R Z5229 u22 22) u86 86),(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨(R Z2079 u120 120),(R Z6493 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3321,(R Z7413 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u12 Z454 12),Z4635,(R u12 Z454 12),(R u12 Z454 12)⟩,⟨Z1487,(R Z5344 u90 90),Z1487,Z1487⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6840 u28 28),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3572,(R (R Z7663 u44 44) u108 108),Z3572,Z3572⟩⟩,⟨⟨(R Z702 u110 110),Z4986,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u65 Z1698 65),(R Z5479 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2662,(R (R (R Z6997 u28 28) u44 44) u108 108),Z2662,Z2662⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4198 u22 22) u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z958,(R Z5132 u84 84),Z958,Z958⟩,⟨Z1949,Z5728,Z1949,Z1949⟩,⟨(R u121 Z2963 121),(R (R Z7255 u28 28) u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4388 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1280 121),(R (R Z5252 u22 22) u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6716,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3380,Z7474,Z3380,Z3380⟩⟩,⟨⟨(R u12 Z548 12),(R Z4910 u84 84),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R Z1579 u63 63),(R Z5371 u90 90),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2538 121),Z6882,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3619,(R (R Z7723 u44 44) u108 108),Z3619,Z3619⟩⟩,⟨⟨(R u71 Z745 71),Z5010,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u106 Z1749 106),Z5521,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2738,Z7044,Z2738,Z2738⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4226 u22 22) u86 86),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1044 u22 22),(R Z5168 u84 84),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z1976 u110 110),Z5821,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7299,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u7 Z341 7),Z4455,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1372,(R (R Z5285 u22 22) u86 86),Z1372,Z1372⟩,⟨Z2320,Z6764,Z2320,Z2320⟩,⟨Z3454,Z7517,Z3454,Z3454⟩⟩,⟨⟨Z632,(R (R Z4930 u22 22) u86 86),Z632,Z632⟩,⟨(R u127 Z1598 127),(R Z5406 u90 90),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2589,Z6924,Z2589,Z2589⟩,⟨Z3679,(R (R (R Z7755 u28 28) u44 44) u108 108),Z3679,Z3679⟩⟩,⟨⟨Z794,(R (R (R (R Z5057 u22 22) u84 84) u86 86) u90 90),Z794,Z794⟩,⟨Z1797,Z5573,Z1797,Z1797⟩,⟨(R Z2769 u125 125),(R (R Z7078 u44 44) u108 108),(R Z2769 u125 125),(R Z2769 u125 125)⟩,(R Z4051 u84 84)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4266 u90 90),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1146 7),(R (R (R Z5206 u22 22) u86 86) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2021 71),Z6215,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z3182 62),(R Z7341 u52 52),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4526,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5318 u90 90) u107 107),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2401,(R Z6804 u52 52),Z2401,Z2401⟩,⟨Z3509,Z7581,Z3509,Z3509⟩⟩,⟨⟨(R Z675 u30 30),(R Z4957 u107 107),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1646,Z5446,Z1646,Z1646⟩,⟨Z2632,(R Z6957 u52 52),Z2632,Z2632⟩,⟨Z3762,(R (R (R Z7813 u44 44) u52 52) u108 108),Z3762,Z3762⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5076 u84 84) u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1856,Z5630,Z1856,Z1856⟩,⟨(R u127 Z2862 127),Z7153,(R u127 Z2862 127),(R u127 Z2862 127)⟩,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4123 u22 22) u84 84) u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z847 65),(R (R Z5082 u84 84) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1867,(R Z5654 u107 107),Z1867,Z1867⟩,⟨(R u127 Z2868 127),(R (R (R Z7168 u44 44) u52 52) u108 108),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4284 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z5214 u22 22) u86 86),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u56 Z2042 56),Z6271,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u127 Z3254 127),Z7364,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4590 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5323 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u127 Z2430 127),(R Z6816 u52 52),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3524,(R (R (R Z7593 u28 28) u44 44) u108 108),Z3524,Z3524⟩⟩,⟨⟨Z680,Z4966,Z680,Z680⟩,⟨(R Z1657 u128 128),Z5452,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2642,(R Z6972 u28 28),Z2642,Z2642⟩,⟨Z3776,(R (R Z7827 u44 44) u108 108),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4159 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z5107 u84 84),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1922,Z5688,Z1922,Z1922⟩,⟨(R u57 Z2942 57),Z7220,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z297 u86 86),Z4342,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u120 120),(R (R Z5236 u22 22) u86 86),(R (R (R Z1234 u84 84) u86 86) u120 120),(R (R (R Z1234 u84 84) u86 86) u120 120)⟩,⟨(R u57 Z2095 57),(R (R (R Z6555 u28 28) u44 44) u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3335,(R (R Z7430 u44 44) u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u12 Z496 12),Z4666,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R Z1498 u125 125),(R Z5352 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R Z6852 u44 44) u108 108),(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,⟨Z3593,(R Z7691 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z713 7),Z4995,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1706,Z5488,Z1706,Z1706⟩,⟨Z2695,(R (R Z7023 u44 44) u108 108),Z2695,Z2695⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4206 u22 22) u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z968 u84 84),(R Z5140 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1956,Z5739,Z1956,Z1956⟩,⟨Z3018,Z7273,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z329 71),Z4408,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1312 u28 28),(R (R Z5260 u22 22) u86 86),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2209,Z6732,Z2209,Z2209⟩,⟨Z3390,(R (R (R Z7484 u44 44) u52 52) u108 108),Z3390,Z3390⟩⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),(R Z4916 u84 84),(R (R (R u12 Z572 12) u28 28) u44 44),(R (R (R u12 Z572 12) u28 28) u44 44)⟩,⟨Z1584,(R (R Z5386 u90 90) u107 107),Z1584,Z1584⟩,⟨(R u121 Z2548 121),(R (R Z6897 u44 44) u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3642,(R (R (R Z7737 u28 28) u44 44) u108 108),Z3642,Z3642⟩⟩,⟨⟨Z758,Z5030,Z758,Z758⟩,⟨(R u106 Z1756 106),Z5528,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2746,Z7061,Z2746,Z2746⟩,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4235 u22 22) u86 86),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1070 u86 86),(R (R (R Z5193 u22 22) u86 86) u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u7 Z1993 7),Z5839,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7314,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),Z4491,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1377,(R (R Z5292 u22 22) u86 86),Z1377,Z1377⟩,⟨Z2339,Z6780,Z2339,Z2339⟩,⟨Z3470,(R (R Z7529 u28 28) u52 52),Z3470,Z3470⟩⟩,⟨⟨Z647,(R Z4939 u90 90),Z647,Z647⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5424,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2599,(R Z6930 u52 52),Z2599,Z2599⟩,⟨Z3733,(R (R (R (R Z7764 u28 28) u44 44) u52 52) u108 108),Z3733,Z3733⟩⟩,⟨⟨(R Z805 u76 76),(R (R (R Z5062 u22 22) u84 84) u86 86),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1817 u107 107),Z5592,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u62 Z2777 62),Z7102,(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4130 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z854 65),(R Z5090 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,Z5661,Z1871,Z1871⟩,⟨(R u56 Z2894 56),(R Z7178 u28 28),(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4296 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5218 u22 22) u86 86),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2058,(R (R Z6333 u44 44) u108 108),Z2058,Z2058⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7387,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4606 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1470 u30 30),(R Z5333 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u127 Z2443 127),(R Z6829 u28 28),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3550,(R (R Z7619 u44 44) u108 108),Z3550,Z3550⟩⟩,⟨⟨Z686,Z4973,Z686,Z686⟩,⟨(R u1 Z1672 1),Z5458,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2646,Z6981,Z2646,Z2646⟩,⟨Z3784,(R (R Z7837 u44 44) u108 108),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4182 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z917,(R (R Z5118 u84 84) u107 107),Z917,Z917⟩,⟨Z1926,(R Z5717 u107 107),Z1926,Z1926⟩,⟨(R u57 Z2947 57),(R (R Z7234 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4354,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 Z1244 57),(R (R Z5241 u22 22) u86 86),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z6639 u44 44) u108 108),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3352,(R Z7447 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z519,Z4702,Z519,Z519⟩,⟨(R u126 Z1542 126),(R Z5357 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2509 57),Z6866,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3611,(R Z7696 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u7 Z723 7),Z5000,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1734 u42 42),Z5497,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z7033 u44 44) u108 108),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4212 u22 22) u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z976,(R Z5144 u84 84),Z976,Z976⟩,⟨Z1963,(R Z5803 u107 107),Z1963,Z1963⟩,⟨(R u57 Z3032 57),(R (R Z7287 u44 44) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4426,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1362 u28 28),(R (R Z5266 u22 22) u86 86),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2215,(R (R Z6744 u44 44) u108 108),Z2215,Z2215⟩,⟨Z3437,Z7496,Z3437,Z3437⟩⟩,⟨⟨Z620,(R (R Z4922 u22 22) u86 86),Z620,Z620⟩,⟨(R u127 Z1589 127),(R Z5393 u90 90),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2560,Z6911,Z2560,Z2560⟩,⟨Z3649,(R Z7743 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u12 Z771 12),Z5036,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1767,Z5536,Z1767,Z1767⟩,⟨Z2755,Z7068,Z2755,Z2755⟩,Z3876⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R Z4247 u22 22) u86 86),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1075,(R (R (R Z5197 u22 22) u86 86) u90 90),Z1075,Z1075⟩,⟨(R u71 Z2007 71),Z5858,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3119 u122 122) u128 128),Z7332,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z366 71),Z4506,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1388,(R (R Z5298 u22 22) u86 86),Z1388,Z1388⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6791 u52 52),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3489,(R Z7550 u52 52),Z3489,Z3489⟩⟩,⟨⟨Z653,(R Z4944 u90 90),Z653,Z653⟩,⟨Z1634,Z5431,Z1634,Z1634⟩,⟨(R Z2608 u122 122),Z6934,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3739,(R (R Z7778 u44 44) u108 108),Z3739,Z3739⟩⟩,⟨⟨(R Z809 u76 76),(R (R (R Z5067 u22 22) u84 84) u86 86),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1825,Z5602,Z1825,Z1825⟩,⟨(R u62 Z2789 62),(R (R Z7114 u44 44) u108 108),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4139 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z873,(R Z5096 u84 84),Z873,Z873⟩,⟨Z1902,(R Z5675 u107 107),Z1902,Z1902⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),(R Z7192 u28 28),(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨Z269,Z4316,Z269,Z269⟩,⟨(R u56 Z1200 56),(R (R Z5224 u22 22) u86 86),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2071,(R Z6395 u52 52),Z2071,Z2071⟩,⟨(R u127 (R Z3263 u125 125) 127),(R (R Z7407 u44 44) u108 108),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u12 Z443 12),Z4627,(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1481,(R Z5340 u90 90),Z1481,Z1481⟩,⟨(R (R Z2475 u44 44) u64 64),(R (R Z6835 u44 44) u108 108),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3568,(R (R (R Z7628 u44 44) u52 52) u108 108),Z3568,Z3568⟩⟩,⟨⟨Z695,Z4983,Z695,Z695⟩,⟨(R u65 Z1692 65),(R Z5475 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2658,(R Z6993 u28 28),Z2658,Z2658⟩,⟨Z3803,(R Z7848 u52 52),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4194 u22 22) u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z940,(R (R Z5129 u84 84) u107 107),Z940,Z940⟩,⟨Z1937,Z5725,Z1937,Z1937⟩,⟨(R u121 Z2957 121),(R Z7250 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4376,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1276 121),(R (R (R Z5249 u22 22) u86 86) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R Z6695 u44 44) u52 52) u108 108),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3375,(R Z7459 u52 52),Z3375,Z3375⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4907 u84 84),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1574,(R Z5366 u90 90),Z1574,Z1574⟩,⟨(R u57 Z2524 57),(R (R Z6878 u44 44) u108 108),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3616,Z7713,Z3616,Z3616⟩⟩,⟨⟨(R u71 Z739 71),Z5006,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u106 Z1743 106),Z5509,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R (R Z2718 u84 84) u120 120),Z7041,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4222 u22 22) u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5163 u84 84) u107 107),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R Z1972 u110 110),(R Z5812 u107 107),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z3046 121),Z7294,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4446,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1366 u28 28),(R (R (R Z5280 u22 22) u86 86) u107 107),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2316,Z6757,Z2316,Z2316⟩,⟨Z3446,Z7506,Z3446,Z3446⟩⟩,⟨⟨Z628,(R (R Z4926 u22 22) u86 86),Z628,Z628⟩,⟨(R u127 Z1594 127),(R Z5399 u90 90),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2584 u52 52),Z6920,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3674,(R (R (R Z7750 u28 28) u44 44) u108 108),Z3674,Z3674⟩⟩,⟨⟨Z782,Z5042,Z782,Z782⟩,⟨Z1773,Z5562,Z1773,Z1773⟩,⟨Z2764,Z7074,Z2764,Z2764⟩,Z3881⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4258 u90 90),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1137 7),(R (R (R Z5202 u22 22) u86 86) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2016 71),Z6079,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7337,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z370 71),Z4522,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1392,(R (R Z5308 u22 22) u86 86),Z1392,Z1392⟩,⟨(R u62 Z2362 62),Z6800,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3500,(R (R Z7561 u44 44) u108 108),Z3500,Z3500⟩⟩,⟨⟨Z663,(R Z4950 u90 90),Z663,Z663⟩,⟨Z1640,Z5439,Z1640,Z1640⟩,⟨Z2613,(R (R Z6942 u44 44) u108 108),Z2613,Z2613⟩,⟨Z3759,(R (R Z7804 u44 44) u108 108),Z3759,Z3759⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5073 u84 84) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1847,Z5626,Z1847,Z1847⟩,⟨(R (R Z2821 u86 86) u120 120),(R (R Z7135 u28 28) u52 52),(R (R Z2821 u86 86) u120 120),(R (R Z2821 u86 86) u120 120)⟩,(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4147 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z885 u22 22),(R Z5102 u84 84),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1914,Z5682,Z1914,Z1914⟩,⟨(R u57 Z2938 57),Z7202,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z291,Z4326,Z291,Z291⟩,⟨(R (R (R Z1230 u84 84) u86 86) u120 120),(R (R Z5230 u22 22) u86 86),(R (R (R Z1230 u84 84) u86 86) u120 120),(R (R (R Z1230 u84 84) u86 86) u120 120)⟩,⟨(R Z2080 u120 120),(R Z6495 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3325,(R (R Z7419 u44 44) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u106 Z473 106),Z4642,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1490,(R Z5345 u90 90),Z1490,Z1490⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z6841 u28 28),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3574,(R (R Z7669 u44 44) u108 108),Z3574,Z3574⟩⟩,⟨⟨(R Z703 u110 110),Z4987,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1700 65),Z5481,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2663,(R (R Z6999 u28 28) u52 52),Z2663,Z2663⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4199 u22 22) u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z961,(R Z5133 u84 84),Z961,Z961⟩,⟨Z1950,Z5730,Z1950,Z1950⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7256 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),Z4390,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1282 u90 90),(R (R Z5253 u22 22) u86 86),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z6719,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3382,(R (R Z7475 u44 44) u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u12 Z551 12),(R (R Z4912 u84 84) u107 107),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1580,(R (R Z5382 u90 90) u107 107),Z1580,Z1580⟩,⟨(R u121 Z2541 121),Z6884,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3620,(R Z7725 u52 52),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z746 71),(R Z5021 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1750,(R Z5523 u107 107),Z1750,Z1750⟩,⟨Z2740,(R (R Z7049 u44 44) u108 108),Z2740,Z2740⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4227 u22 22) u86 86),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1046 u22 22),(R Z5170 u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u7 Z1981 7),Z5824,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3059 121),Z7300,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4462,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1373,(R (R Z5286 u22 22) u86 86),Z1373,Z1373⟩,⟨Z2321,Z6767,Z2321,Z2321⟩,⟨Z3455,(R (R Z7518 u44 44) u108 108),Z3455,Z3455⟩⟩,⟨⟨Z635,(R (R Z4931 u22 22) u86 86),Z635,Z635⟩,⟨Z1600,(R Z5413 u90 90),Z1600,Z1600⟩,⟨Z2590,Z6925,Z2590,Z2590⟩,⟨Z3716,(R (R Z7757 u28 28) u52 52),Z3716,Z3716⟩⟩,⟨⟨Z798,(R (R (R Z5058 u22 22) u84 84) u86 86),Z798,Z798⟩,⟨(R Z1813 u107 107),Z5587,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2770 u125 125),Z7082,(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R Z4052 u84 84)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4268 u90 90),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1148 7),(R (R Z5209 u22 22) u86 86),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2022 71),(R (R Z6219 u44 44) u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z3191 62),Z7342,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4527,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5319 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2402,Z6806,Z2402,Z2402⟩,⟨Z3512,Z7583,Z3512,Z3512⟩⟩,⟨⟨(R Z676 u30 30),Z4958,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1649,Z5447,Z1649,Z1649⟩,⟨(R Z2634 u52 52),Z6959,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3763,(R (R Z7814 u44 44) u108 108),Z3763,Z3763⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5077 u84 84) u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1857,Z5632,Z1857,Z1857⟩,⟨Z2863,(R (R Z7154 u44 44) u108 108),Z2863,Z2863⟩,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4124 u22 22) u84 84) u86 86),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z849 65),(R (R Z5083 u84 84) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1868 u108 108),Z5655,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u127 Z2869 127),Z7173,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4290 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5215 u22 22) u86 86),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u56 Z2044 56),Z6275,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u127 Z3255 127),Z7377,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4592 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1447,(R Z5325 u90 90),Z1447,Z1447⟩,⟨(R u127 Z2435 127),(R Z6819 u28 28),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3545,(R (R Z7595 u28 28) u52 52),Z3545,Z3545⟩⟩,⟨⟨Z681,Z4967,Z681,Z681⟩,⟨(R Z1658 u128 128),(R Z5455 u107 107),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2643,Z6975,Z2643,Z2643⟩,⟨Z3778,(R (R (R Z7828 u44 44) u52 52) u108 108),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4162 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5109 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1923,Z5689,Z1923,Z1923⟩,⟨(R u57 Z2944 57),(R (R Z7223 u44 44) u108 108),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R Z298 u86 86),Z4346,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1235,(R (R (R Z5238 u22 22) u86 86) u107 107),Z1235,Z1235⟩,⟨(R u57 Z2097 57),(R (R Z6563 u28 28) u52 52),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3337,(R (R Z7440 u44 44) u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u12 Z499 12),Z4678,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R Z1499 u125 125),(R (R Z5354 u90 90) u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2504 u110 110) u128 128),(R (R Z6859 u44 44) u108 108),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3595,(R Z7692 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u7 Z716 7),Z4996,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1712,Z5490,Z1712,Z1712⟩,⟨Z2700,Z7024,Z2700,Z2700⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4208 u22 22) u86 86),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z969,(R Z5141 u84 84),Z969,Z969⟩,⟨Z1957,(R Z5796 u107 107),Z1957,Z1957⟩,⟨(R u57 Z3020 57),(R (R Z7274 u44 44) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4414,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5261 u22 22) u86 86),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2210 u44 44),Z6733,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3424,(R (R Z7485 u44 44) u108 108),Z3424,Z3424⟩⟩,⟨⟨Z599,(R Z4917 u84 84),Z599,Z599⟩,⟨Z1585,(R (R Z5388 u90 90) u107 107),Z1585,Z1585⟩,⟨(R u121 Z2550 121),Z6901,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3644,(R (R Z7739 u28 28) u52 52),Z3644,Z3644⟩⟩,⟨⟨(R u12 Z759 12),Z5031,(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1757,Z5530,Z1757,Z1757⟩,⟨Z2748,Z7062,Z2748,Z2748⟩,Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4239 u22 22) u86 86),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1072 u86 86),(R (R (R Z5194 u22 22) u86 86) u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u7 Z1995 7),Z5841,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R Z7316 u44 44) u108 108),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4492,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1378,(R (R Z5293 u22 22) u86 86),Z1378,Z1378⟩,⟨(R (R Z2342 u110 110) u125 125),Z6782,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3472,(R (R Z7535 u44 44) u108 108),Z3472,Z3472⟩⟩,⟨⟨Z649,(R Z4940 u90 90),Z649,Z649⟩,⟨(R (R Z1631 u28 28) u64 64),Z5425,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2602,Z6931,Z2602,Z2602⟩,⟨Z3735,(R (R (R Z7765 u28 28) u44 44) u108 108),Z3735,Z3735⟩⟩,⟨⟨(R Z806 u76 76),(R (R (R (R Z5064 u22 22) u84 84) u86 86) u107 107),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1818,Z5596,Z1818,Z1818⟩,⟨(R u62 Z2780 62),(R (R Z7103 u44 44) u108 108),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4134 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z856 65),(R Z5091 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1879,(R Z5672 u107 107),Z1879,Z1879⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),Z7179,(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4306 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1174 71),(R (R Z5220 u22 22) u86 86),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2061,(R (R Z6335 u44 44) u108 108),Z2061,Z2061⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R (R Z7393 u44 44) u52 52) u108 108),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4614 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1472 u30 30),(R Z5334 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2449 u107 107),Z6831,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3563,(R (R Z7623 u44 44) u108 108),Z3563,Z3563⟩⟩,⟨⟨Z689,Z4979,Z689,Z689⟩,⟨(R u1 Z1675 1),Z5462,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2647,(R Z6982 u28 28),Z2647,Z2647⟩,⟨Z3787,(R (R (R Z7838 u44 44) u52 52) u108 108),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4190 u22 22) u86 86) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z926,(R Z5120 u84 84),Z926,Z926⟩,⟨Z1928,(R Z5718 u107 107),Z1928,Z1928⟩,⟨(R u57 Z2948 57),(R Z7238 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4362,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1245 57),(R (R Z5243 u22 22) u86 86),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2126 121),Z6653,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3353,(R (R (R Z7449 u28 28) u44 44) u108 108),Z3353,Z3353⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4904 u22 22) u84 84) u86 86),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5361 u90 90),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u57 Z2512 57),(R Z6867 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3613,Z7705,Z3613,Z3613⟩⟩,⟨⟨(R u7 Z725 7),(R Z5003 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1735,Z5499,Z1735,Z1735⟩,⟨(R (R Z2715 u84 84) u120 120),Z7037,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4218 u22 22) u86 86) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z982,(R (R Z5157 u84 84) u107 107),Z982,Z982⟩,⟨Z1966,(R Z5805 u107 107),Z1966,Z1966⟩,⟨(R u57 Z3033 57),(R (R (R Z7288 u44 44) u52 52) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z334,(R Z4434 u107 107),Z334,Z334⟩,⟨(R Z1363 u28 28),(R (R (R Z5277 u22 22) u86 86) u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2295,Z6748,Z2295,Z2295⟩,⟨Z3441,(R (R Z7497 u44 44) u108 108),Z3441,Z3441⟩⟩,⟨⟨Z621,(R (R Z4923 u22 22) u86 86),Z621,Z621⟩,⟨Z1590,(R Z5395 u90 90),Z1590,Z1590⟩,⟨Z2570,(R (R Z6913 u44 44) u108 108),Z2570,Z2570⟩,⟨Z3651,(R (R (R Z7744 u28 28) u44 44) u108 108),Z3651,Z3651⟩⟩,⟨⟨Z774,Z5037,Z774,Z774⟩,⟨Z1768,(R Z5557 u107 107),Z1768,Z1768⟩,⟨Z2757,Z7069,Z2757,Z2757⟩,Z3877⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z4248 u22 22) u86 86),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1129,(R (R (R (R Z5199 u22 22) u86 86) u90 90) u107 107),Z1129,Z1129⟩,⟨(R u71 Z2010 71),Z5963,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),(R Z7333 u28 28),(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z367 71),Z4507,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1389,(R (R Z5299 u22 22) u86 86),Z1389,Z1389⟩,⟨(R u62 Z2351 62),Z6794,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3491,(R (R Z7557 u44 44) u108 108),Z3491,Z3491⟩⟩,⟨⟨Z654,(R Z4945 u90 90),Z654,Z654⟩,⟨Z1635,Z5432,Z1635,Z1635⟩,⟨(R Z2610 u122 122),Z6938,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3741,(R (R Z7787 u44 44) u108 108),Z3741,Z3741⟩⟩,⟨⟨(R Z810 u76 76),(R (R (R Z5068 u22 22) u84 84) u86 86),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1831,Z5606,Z1831,Z1831⟩,⟨(R u126 Z2803 126),Z7121,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4142 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z878,(R Z5097 u84 84),Z878,Z878⟩,⟨Z1903,(R Z5678 u107 107),Z1903,Z1903⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),Z7193,(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩⟩,⟨⟨(R Z270 u22 22),Z4318,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u56 Z1202 56),(R (R Z5227 u22 22) u86 86),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2074,(R Z6443 u52 52),Z2074,Z2074⟩,⟨Z3318,(R Z7409 u52 52),Z3318,Z3318⟩⟩,⟨⟨Z446,Z4628,Z446,Z446⟩,⟨Z1484,(R Z5341 u90 90),Z1484,Z1484⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z6837 u52 52),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3569,(R (R (R Z7648 u28 28) u44 44) u108 108),Z3569,Z3569⟩⟩,⟨⟨(R Z700 u110 110),Z4984,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1694 65),(R Z5476 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2660,(R Z6995 u28 28),Z2660,Z2660⟩,⟨Z3805,(R (R (R Z7849 u44 44) u52 52) u108 108),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4195 u22 22) u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z943,(R Z5130 u84 84),Z943,Z943⟩,⟨Z1945,Z5726,Z1945,Z1945⟩,⟨(R u121 Z2961 121),(R Z7252 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4378,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1277 121),(R (R Z5250 u22 22) u86 86),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),Z6713,(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3376,(R (R Z7464 u44 44) u108 108),Z3376,Z3376⟩⟩,⟨⟨(R Z545 u107 107),(R Z4908 u84 84),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1576 u63 63),(R Z5367 u90 90),(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨Z2530,(R (R (R Z6879 u44 44) u52 52) u108 108),Z2530,Z2530⟩,⟨Z3617,(R (R Z7714 u44 44) u108 108),Z3617,Z3617⟩⟩,⟨⟨(R u71 Z740 71),Z5007,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1744,Z5510,Z1744,Z1744⟩,⟨Z2719,Z7042,Z2719,Z2719⟩,Z3859⟩⟩,⟨⟨⟨Z88,(R (R Z4223 u22 22) u86 86),Z88,Z88⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5165 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z1974 u110 110),Z5817,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z3048 121),Z7295,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4450,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1368,(R (R (R Z5281 u22 22) u86 86) u107 107),Z1368,Z1368⟩,⟨Z2318,(R (R Z6760 u44 44) u108 108),Z2318,Z2318⟩,⟨Z3447,(R (R Z7508 u44 44) u108 108),Z3447,Z3447⟩⟩,⟨⟨Z629,(R (R (R Z4928 u22 22) u86 86) u107 107),Z629,Z629⟩,⟨(R u127 Z1595 127),(R Z5401 u90 90),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2585,(R Z6922 u28 28),Z2585,Z2585⟩,⟨Z3675,(R (R Z7752 u28 28) u52 52),Z3675,Z3675⟩⟩,⟨⟨Z787,Z5043,Z787,Z787⟩,⟨Z1779,Z5564,Z1779,Z1779⟩,⟨(R Z2766 u125 125),Z7075,(R Z2766 u125 125),(R Z2766 u125 125)⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4260 u90 90),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1141 7),(R (R (R Z5203 u22 22) u86 86) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2018 71),Z6199,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7338,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z386,Z4523,Z386,Z386⟩,⟨Z1393,(R Z5315 u90 90),Z1393,Z1393⟩,⟨(R u62 Z2364 62),(R (R Z6802 u44 44) u108 108),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3501,(R (R (R Z7562 u44 44) u52 52) u108 108),Z3501,Z3501⟩⟩,⟨⟨(R Z673 u30 30),Z4954,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1643,Z5443,Z1643,Z1643⟩,⟨Z2626,Z6947,Z2626,Z2626⟩,⟨Z3760,(R (R Z7808 u44 44) u108 108),Z3760,Z3760⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z5074 u84 84) u90 90),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1850,Z5627,Z1850,Z1850⟩,⟨Z2825,(R (R Z7141 u44 44) u108 108),Z2825,Z2825⟩,(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4154 u84 84) u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z887 u22 22),(R Z5103 u84 84),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1919,Z5683,Z1919,Z1919⟩,⟨(R u57 Z2939 57),Z7210,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4334 u107 107),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R Z5231 u22 22) u86 86),(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R (R Z1231 u84 84) u86 86) u120 120)⟩,⟨(R Z2081 u120 120),(R (R Z6517 u44 44) u108 108),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3326,(R Z7421 u52 52),Z3326,Z3326⟩⟩,⟨⟨(R u106 Z484 106),Z4650,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R Z1495 u125 125),(R Z5346 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2489,(R Z6843 u28 28),Z2489,Z2489⟩,⟨Z3579,Z7672,Z3579,Z3579⟩⟩,⟨⟨(R Z704 u110 110),Z4991,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u65 Z1701 65),Z5482,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2664,(R (R Z7012 u44 44) u108 108),Z2664,Z2664⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4200 u22 22) u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z964 u84 84),(R Z5134 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1951,Z5732,Z1951,Z1951⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7261 u44 44) u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z326 71),Z4398,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1296,(R (R Z5254 u22 22) u86 86),Z1296,Z1296⟩,⟨Z2200,(R (R Z6727 u44 44) u108 108),Z2200,Z2200⟩,⟨Z3384,(R (R Z7479 u44 44) u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u12 Z557 12),(R Z4913 u84 84),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1581,(R (R Z5383 u90 90) u107 107),Z1581,Z1581⟩,⟨(R u121 Z2542 121),Z6887,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3632,(R (R (R Z7728 u44 44) u52 52) u108 108),Z3632,Z3632⟩⟩,⟨⟨(R u71 Z748 71),(R Z5023 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u106 Z1752 106),Z5524,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2741,Z7054,Z2741,Z2741⟩,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4228 u22 22) u86 86),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1060,(R Z5172 u84 84),Z1060,Z1060⟩,⟨(R u7 Z1984 7),Z5830,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3071,Z7301,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z343 7),(R Z4478 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1374,(R (R Z5287 u22 22) u86 86),Z1374,Z1374⟩,⟨Z2332,Z6773,Z2332,Z2332⟩,⟨Z3456,Z7519,Z3456,Z3456⟩⟩,⟨⟨Z641,(R (R Z4932 u22 22) u86 86),Z641,Z641⟩,⟨Z1606,Z5419,Z1606,Z1606⟩,⟨Z2593,Z6926,Z2593,Z2593⟩,⟨Z3719,(R (R (R Z7759 u28 28) u44 44) u108 108),Z3719,Z3719⟩⟩,⟨⟨Z799,(R (R (R Z5059 u22 22) u84 84) u86 86),Z799,Z799⟩,⟨Z1814,(R Z5589 u107 107),Z1814,Z1814⟩,⟨(R Z2771 u125 125),Z7084,(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R (R Z4054 u22 22) u86 86)⟩⟩,⟨⟨⟨Z194,(R Z4270 u90 90),Z194,Z194⟩,⟨(R u71 Z1158 71),(R (R Z5210 u22 22) u86 86),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2023 71),(R Z6227 u52 52),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7347,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4528,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5320 u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2406,(R Z6808 u28 28),Z2406,Z2406⟩,⟨Z3515,(R (R Z7584 u44 44) u108 108),Z3515,Z3515⟩⟩,⟨⟨(R Z677 u30 30),Z4959,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1654 u128 128),Z5448,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2635 u52 52),(R (R Z6967 u44 44) u108 108),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3764,(R (R Z7819 u44 44) u108 108),Z3764,Z3764⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1860,Z5633,Z1860,Z1860⟩,⟨Z2864,(R (R Z7163 u44 44) u108 108),Z2864,Z2864⟩,Z4107⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4126 u84 84) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z851 65),(R (R Z5086 u84 84) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1869 u108 108),Z5656,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2874 u120 120),Z7175,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4291 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z5216 u22 22) u86 86),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u56 Z2047 56),Z6305,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u127 Z3256 127),Z7383,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4594 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1461,(R Z5328 u90 90),Z1461,Z1461⟩,⟨(R u127 Z2437 127),(R (R Z6825 u44 44) u108 108),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3546,(R (R Z7608 u44 44) u108 108),Z3546,Z3546⟩⟩,⟨⟨Z683,Z4968,Z683,Z683⟩,⟨Z1659,Z5456,Z1659,Z1659⟩,⟨Z2644,Z6976,Z2644,Z2644⟩,⟨Z3780,(R (R Z7829 u44 44) u108 108),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4166 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z5111 u84 84),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1924,Z5691,Z1924,Z1924⟩,⟨(R u57 Z2945 57),Z7231,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z302 7),Z4347,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u57 Z1239 57),(R (R Z5239 u22 22) u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6595 u52 52),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3339,(R Z7442 u52 52),Z3339,Z3339⟩⟩,⟨⟨(R u12 Z500 12),Z4679,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u126 Z1530 126),(R Z5355 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),Z6863,(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,⟨Z3609,(R (R (R Z7693 u28 28) u44 44) u108 108),Z3609,Z3609⟩⟩,⟨⟨(R u7 Z719 7),Z4997,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1715,Z5492,Z1715,Z1715⟩,⟨Z2706,(R (R Z7027 u44 44) u108 108),Z2706,Z2706⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4210 u22 22) u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z971,(R Z5142 u84 84),Z971,Z971⟩,⟨Z1960,(R Z5798 u107 107),Z1960,Z1960⟩,⟨(R u57 Z3021 57),Z7278,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4422,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1341,(R (R Z5262 u22 22) u86 86),Z1341,Z1341⟩,⟨(R Z2212 u44 44),Z6734,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3425,(R Z7491 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z603,(R Z4919 u84 84),Z603,Z603⟩,⟨(R u127 Z1586 127),(R Z5390 u90 90),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u121 Z2551 121),Z6905,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3645,(R Z7741 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u12 Z764 12),Z5032,(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R u106 Z1758 106),Z5534,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2749,Z7063,Z2749,Z2749⟩,Z3874⟩⟩,⟨⟨⟨Z141,(R (R Z4240 u22 22) u86 86),Z141,Z141⟩,⟨(R Z1073 u86 86),(R (R (R Z5195 u22 22) u86 86) u90 90),(R Z1073 u86 86),(R Z1073 u86 86)⟩,⟨(R u7 Z1996 7),Z5845,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3106,Z7320,Z3106,Z3106⟩⟩,⟨⟨(R u71 Z364 71),Z4494,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1379,(R (R Z5294 u22 22) u86 86),Z1379,Z1379⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6783 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3473,Z7547,Z3473,Z3473⟩⟩,⟨⟨Z651,(R Z4941 u90 90),Z651,Z651⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5427,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2605,Z6932,Z2605,Z2605⟩,⟨Z3737,(R (R Z7766 u28 28) u52 52),Z3737,Z3737⟩⟩,⟨⟨(R Z807 u76 76),(R (R (R Z5065 u22 22) u84 84) u86 86),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1819,Z5600,Z1819,Z1819⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z7108 u28 28),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4136 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z859,(R (R Z5093 u84 84) u107 107),Z859,Z859⟩,⟨Z1899,(R Z5673 u107 107),Z1899,Z1899⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),Z7182,(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩⟩,⟨⟨Z247,(R Z4308 u90 90),Z247,Z247⟩,⟨(R u71 Z1175 71),(R (R Z5222 u22 22) u86 86),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2067,Z6383,Z2067,Z2067⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7398,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z436,Z4623,Z436,Z436⟩,⟨Z1475,(R Z5335 u90 90),Z1475,Z1475⟩,⟨Z2454,Z6832,Z2454,Z2454⟩,⟨Z3564,(R Z7625 u52 52),Z3564,Z3564⟩⟩,⟨⟨Z690,Z4980,Z690,Z690⟩,⟨(R u1 Z1678 1),(R Z5473 u107 107),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2652,Z6986,Z2652,Z2652⟩,⟨Z3789,(R (R Z7843 u44 44) u108 108),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4191 u22 22) u86 86) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z935,(R Z5121 u84 84),Z935,Z935⟩,⟨Z1929,(R Z5719 u107 107),Z1929,Z1929⟩,⟨(R u121 Z2955 121),(R (R Z7244 u44 44) u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4370,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1248 57),(R (R Z5245 u22 22) u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2128 121),(R (R Z6673 u44 44) u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3372,(R (R Z7451 u28 28) u52 52),Z3372,Z3372⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4905 u84 84) u90 90),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1553,(R (R Z5364 u90 90) u107 107),Z1553,Z1553⟩,⟨(R u57 Z2515 57),(R (R Z6870 u44 44) u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3614,Z7707,Z3614,Z3614⟩⟩,⟨⟨(R u71 Z733 71),Z5004,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u106 Z1740 106),Z5501,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R Z2716 u84 84),Z7038,(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4219 u22 22) u86 86) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5158 u84 84) u107 107),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1969,(R Z5807 u107 107),Z1969,Z1969⟩,⟨(R u57 Z3034 57),(R (R Z7289 u44 44) u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4438,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1364 u28 28),(R (R (R Z5278 u22 22) u86 86) u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2310,Z6751,Z2310,Z2310⟩,⟨Z3443,Z7498,Z3443,Z3443⟩⟩,⟨⟨Z625,(R (R Z4924 u22 22) u86 86),Z625,Z625⟩,⟨Z1591,(R Z5397 u90 90),Z1591,Z1591⟩,⟨(R Z2581 u52 52),Z6918,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3656,(R (R Z7746 u28 28) u52 52),Z3656,Z3656⟩⟩,⟨⟨(R u12 Z775 12),Z5038,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1770,Z5559,Z1770,Z1770⟩,⟨Z2758,Z7071,Z2758,Z2758⟩,Z3878⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4254 u90 90),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u7 Z1132 7),(R (R (R Z5200 u22 22) u86 86) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2012 71),(R (R Z6015 u44 44) u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z3121 u108 108) u122 122),Z7334,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z368 71),Z4508,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1390,(R (R Z5301 u22 22) u86 86),Z1390,Z1390⟩,⟨(R u62 Z2356 62),(R Z6796 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3495,Z7558,Z3495,Z3495⟩⟩,⟨⟨Z656,(R Z4946 u90 90),Z656,Z656⟩,⟨Z1637,(R Z5434 u107 107),Z1637,Z1637⟩,⟨(R Z2611 u122 122),Z6939,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3756,(R (R (R Z7792 u44 44) u52 52) u108 108),Z3756,Z3756⟩⟩,⟨⟨Z811,(R (R (R Z5069 u22 22) u84 84) u86 86),Z811,Z811⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5619 u107 107),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u126 Z2806 126),(R (R Z7124 u44 44) u108 108),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4144 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z879,(R Z5098 u84 84),Z879,Z879⟩,⟨Z1905,Z5680,Z1905,Z1905⟩,⟨(R u57 Z2933 57),(R (R Z7198 u44 44) u108 108),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z284,Z4322,Z284,Z284⟩,⟨(R Z1203 u22 22),(R (R Z5228 u22 22) u86 86),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R Z2077 u120 120),Z6471,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3319,Z7412,Z3319,Z3319⟩⟩,⟨⟨(R u12 Z452 12),Z4630,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1485,(R (R Z5343 u90 90) u107 107),Z1485,Z1485⟩,⟨(R Z2478 u64 64),(R Z6839 u28 28),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3570,(R (R Z7650 u28 28) u52 52),Z3570,Z3570⟩⟩,⟨⟨(R Z701 u110 110),Z4985,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u65 Z1695 65),(R Z5477 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2661,(R Z6996 u28 28),Z2661,Z2661⟩,⟨Z3806,(R (R (R Z7851 u44 44) u52 52) u108 108),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4196 u22 22) u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z954,(R Z5131 u84 84),Z954,Z954⟩,⟨Z1948,Z5727,Z1948,Z1948⟩,⟨(R u121 Z2962 121),(R (R (R Z7253 u28 28) u44 44) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4386 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1279 121),(R (R Z5251 u22 22) u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),Z6715,(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨Z3378,(R (R Z7470 u44 44) u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u12 Z547 12),(R Z4909 u84 84),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1577 u63 63),(R Z5368 u90 90),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u121 Z2535 121),(R (R Z6880 u44 44) u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3618,(R (R Z7719 u44 44) u108 108),Z3618,Z3618⟩⟩,⟨⟨(R u71 Z742 71),Z5008,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u106 Z1746 106),Z5513,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2735,(R Z7043 u28 28),Z2735,Z2735⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4224 u22 22) u86 86),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,(R Z5166 u84 84),Z1023,Z1023⟩,⟨(R Z1975 u110 110),Z5819,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7298,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u7 Z340 7),Z4454,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1369,(R (R (R Z5283 u22 22) u86 86) u107 107),Z1369,Z1369⟩,⟨Z2319,(R Z6762 u52 52),Z2319,Z2319⟩,⟨Z3452,(R Z7512 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z631,(R (R Z4929 u22 22) u86 86),Z631,Z631⟩,⟨(R u127 Z1597 127),(R Z5404 u90 90),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R Z2586 u52 52),Z6923,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3677,(R Z7754 u28 28),Z3677,Z3677⟩⟩,⟨⟨Z788,Z5045,Z788,Z788⟩,⟨Z1788,Z5566,Z1788,Z1788⟩,⟨(R Z2767 u125 125),Z7077,(R Z2767 u125 125),(R Z2767 u125 125)⟩,(R Z4049 u84 84)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4262 u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1143 7),(R (R (R Z5204 u22 22) u86 86) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2019 71),Z6213,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z3181 62),Z7340,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z387,Z4524,Z387,Z387⟩,⟨Z1427,(R Z5316 u90 90),Z1427,Z1427⟩,⟨(R u62 Z2368 62),Z6803,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3505,(R Z7578 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z674,Z4955,Z674,Z674⟩,⟨Z1644,(R Z5445 u107 107),Z1644,Z1644⟩,⟨Z2629,(R (R Z6955 u44 44) u108 108),Z2629,Z2629⟩,⟨Z3761,(R (R Z7812 u44 44) u108 108),Z3761,Z3761⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5075 u84 84) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1854,Z5628,Z1854,Z1854⟩,⟨(R u56 Z2826 56),Z7147,(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4155 u84 84) u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R Z5104 u84 84),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z1920,Z5685,Z1920,Z1920⟩,⟨(R u57 Z2940 57),(R (R Z7211 u44 44) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z295,Z4338,Z295,Z295⟩,⟨(R (R Z1232 u86 86) u120 120),(R (R Z5233 u22 22) u86 86),(R (R Z1232 u86 86) u120 120),(R (R Z1232 u86 86) u120 120)⟩,⟨(R Z2082 u120 120),(R Z6549 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3328,(R Z7424 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4654,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1496 u125 125),(R Z5347 u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z6844 u28 28) u44 44) u108 108),(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,⟨Z3589,Z7673,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z707 7),(R Z4993 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1703 65),Z5484,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2665,Z7016,Z2665,Z2665⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4203 u22 22) u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z966 u84 84),(R Z5136 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1953,Z5734,Z1953,Z1953⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7265,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z327 71),Z4399,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5256 u22 22) u86 86),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2204,(R Z6729 u52 52),Z2204,Z2204⟩,⟨Z3385,Z7480,Z3385,Z3385⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),(R Z4914 u84 84),(R (R (R u12 Z569 12) u28 28) u44 44),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨Z1582,(R (R Z5384 u90 90) u107 107),Z1582,Z1582⟩,⟨(R u121 Z2544 121),Z6888,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3639,(R Z7734 u28 28),Z3639,Z3639⟩⟩,⟨⟨(R u71 Z749 71),(R Z5027 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u106 Z1753 106),Z5525,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2743,Z7055,Z2743,Z2743⟩,Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4230 u22 22) u86 86),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1064,(R Z5176 u84 84),Z1064,Z1064⟩,⟨(R u7 Z1990 7),Z5833,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z7302,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z4486,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1375,(R (R Z5288 u22 22) u86 86),Z1375,Z1375⟩,⟨Z2334,(R (R Z6775 u44 44) u108 108),Z2334,Z2334⟩,⟨Z3458,(R Z7520 u52 52),Z3458,Z3458⟩⟩,⟨⟨Z644,(R (R Z4933 u22 22) u86 86),Z644,Z644⟩,⟨Z1614,Z5420,Z1614,Z1614⟩,⟨Z2596,Z6927,Z2596,Z2596⟩,⟨Z3722,(R (R Z7761 u28 28) u52 52),Z3722,Z3722⟩⟩,⟨⟨Z800,(R (R (R Z5060 u22 22) u84 84) u86 86),Z800,Z800⟩,⟨(R Z1815 u107 107),Z5590,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2772,Z7090,Z2772,Z2772⟩,(R (R Z4055 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4278 u90 90) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1161 71),(R (R Z5211 u22 22) u86 86),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2030,Z6231,Z2030,Z2030⟩,⟨(R u126 Z3208 126),(R (R (R Z7358 u28 28) u44 44) u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4531,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5321 u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2408,Z6811,Z2408,Z2408⟩,⟨Z3517,(R Z7586 u52 52),Z3517,Z3517⟩⟩,⟨⟨(R Z678 u30 30),Z4960,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R Z1655 u128 128),Z5449,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2638 u52 52),(R Z6969 u52 52),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3767,(R (R Z7823 u44 44) u108 108),Z3767,Z3767⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5080 u84 84) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1863,Z5634,Z1863,Z1863⟩,⟨(R u127 Z2865 127),(R Z7165 u52 52),(R u127 Z2865 127),(R u127 Z2865 127)⟩,Z4114⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32924 ok32924)
