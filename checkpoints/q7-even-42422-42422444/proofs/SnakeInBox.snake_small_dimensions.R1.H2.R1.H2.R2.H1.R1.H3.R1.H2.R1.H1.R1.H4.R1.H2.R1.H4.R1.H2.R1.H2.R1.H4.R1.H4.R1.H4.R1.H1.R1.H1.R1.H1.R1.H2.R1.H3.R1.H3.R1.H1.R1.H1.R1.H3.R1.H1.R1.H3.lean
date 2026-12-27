import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s36352 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94562295316491) (lf 999906881764573252) (lf 57349)) (node (lf 88859811120685952352403462) (lf 981879282807029804) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6376005711) (lf 1103490769752735756) (lf 6376005711) (lf 6376005711)) (node (lf 2023635) (lf 7453178241490100633620) (lf 2023635) (lf 2023635))) (node (node (lf 79791760605869320014209030) (lf 119856096297024) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 7449468967) (lf 125351037075508) (lf 7449468967) (lf 7449468967)) (node (lf 16510599378) (lf 101166210785318) (lf 16510599378) (lf 16510599378)) (node (lf 3547567) (lf 909823886718533654) (lf 3547567) (lf 3547567))) (node (node (lf 14027071633) (lf 1008889885857579032) (lf 14027071633) (lf 14027071633)) (node (lf 1564735) (lf 125351036977210) (lf 1564735) (lf 1564735)) (node (lf 15101321423) (lf 7674539163777948139528) (lf 15101321423) (lf 15101321423)) (node (lf 3522869) (lf 101166211137574) (lf 3522869) (lf 3522869))) (node (node (lf 156136825372684) (lf 125351036878888) (lf 156136825372684) (lf 156136825372684)) (node (lf 113812943986883) (lf 8265123239698251857992) (lf 113812943986883) (lf 113812943986883)) (node (lf 135805189808295) (lf 666609716570521612) (lf 135805189808295) (lf 135805189808295)) (node (lf 3506533) (lf 891813892429758502) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1335429) (lf 123154631229492) (lf 882809986475393086) (lf 1335429)) (node (lf 57727112224777) (lf 1116987273641558060) (lf 57727112224777) (lf 57727112224777)) (node (lf 16040714439) (lf 1103496267847827476) (lf 16040714439) (lf 16040714439)) (node (lf 8121147495) (lf 765693306419363860) (lf 8121147495) (lf 8121147495))) (node (node (lf 1663115) (lf 119856096297036) (lf 1663115) (lf 1663115)) (node (lf 11879702701) (lf 1117018059967332404) (lf 11879702701) (lf 11879702701)) (node (lf 12691900403601361141784) (lf 134703329247300) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3260687) (lf 999910174259494934) (lf 3260687) (lf 3260687))) (node (node (lf 5704458261) (lf 981868287690752024) (lf 5704458261) (lf 5704458261)) (node (lf 105015575691422) (lf 1026937269984591930) (lf 105015575691422) (lf 105015575691422)) (node (lf 123710025113761) (lf 7010510420318724866056) (lf 123710025113761) (lf 123710025113761)) (node (lf 3506497) (lf 12349341784) (lf 3506497) (lf 3506497))) (node (node (lf 999903581619609754) (lf 123151745237032) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 44535120453641) (lf 1026943867054456908) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500509225) (lf 87970326183948) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424633) (lf 909818391173873702) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1409392645) (lf 1008906381149601846) (lf 107759119564868) (lf 1409392645)) (node (lf 24741897609229) (lf 981884780365135924) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 1103486372645683226) (lf 1728595) (lf 1728595)) (node (lf 140754200477940) (lf 7674701299961603538964) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 647215) (lf 1035951066443415563) (lf 647215) (lf 647215)) (node (lf 1387172460461588500) (lf 1026920777310011446) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 122610245001371) (lf 134704133767248) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293467) (lf 7453232287984164061210) (lf 3293467) (lf 3293467))) (node (node (lf 10256632912558071889926) (lf 9150485864056349065240) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 14161633475) (lf 1026930672914726976) (lf 14161633475) (lf 14161633475)) (node (lf 1892579) (lf 7453340364479616499720) (lf 1892579) (lf 1892579)) (node (lf 3490125) (lf 111061412675658) (lf 3490125) (lf 3490125))) (node (node (lf 11476967587) (lf 1035937872303685672) (lf 11476967587) (lf 11476967587)) (node (lf 114912455614601) (lf 8486529214475047567450) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449927759) (lf 855785093665898508) (lf 7449927759) (lf 7449927759)) (node (lf 3408255) (lf 909820589123387434) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1105927) (lf 125353386082362) (lf 1071971067906293840) (lf 1105927)) (node (lf 103915728511117) (lf 116553870213172) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933972254741) (lf 16442982504) (lf 48933972254741) (lf 48933972254741)) (node (lf 210014640652382) (lf 101165404733462) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 7600842271574581133446) (lf 83567984312344) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1107989974287311014) (lf 8412670160794827784246) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 761933) (lf 7305577260705321746440) (lf 761933) (lf 761933)) (node (lf 3162411) (lf 8191210137324945391642) (lf 3162411) (lf 3162411))) (node (node (lf 101165808427156) (lf 94561892663336) (lf 101165808427156) (lf 101165808427156)) (node (lf 125907571875973) (lf 1035947767908483136) (lf 125907571875973) (lf 125907571875973)) (node (lf 134155788370084) (lf 999873890375893000) (lf 134155788370084) (lf 134155788370084)) (node (lf 3440987) (lf 855774095059959844) (lf 3440987) (lf 3440987))) (node (node (lf 55528894275589) (lf 1035951066443415592) (lf 55528894275589) (lf 55528894275589)) (node (lf 44535388921925) (lf 1103486371437723656) (lf 44535388921925) (lf 44535388921925)) (node (lf 140753461969072) (lf 936825694213242892) (lf 140753461969072) (lf 140753461969072)) (node (lf 1116976279532273688) (lf 891809490222497840) (lf 1116976279532273688) (lf 1116976279532273688))))) (node (node (node (node (lf 548869) (lf 9060171828) (lf 999907981276201030) (lf 548869)) (node (lf 1035923583015338118) (lf 94563100786732) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449731147) (lf 134700106694676) (lf 7449731147) (lf 7449731147)) (node (lf 1728691) (lf 855771900063236116) (lf 1728691) (lf 1728691))) (node (node (lf 684626317392527492) (lf 125351036977163) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12819243183) (lf 1008922871206674484) (lf 12819243183) (lf 12819243183)) (node (lf 53332287332425) (lf 1103496269055787046) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227913) (lf 12348751894) (lf 3227913) (lf 3227913))) (node (node (lf 1543675923) (lf 819738698957897752) (lf 1543675923) (lf 1543675923)) (node (lf 4362592311) (lf 954873077803057210) (lf 4362592311) (lf 4362592311)) (node (lf 1008928926708908190) (lf 891800696276959240) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522871) (lf 101166479573034) (lf 3522871) (lf 3522871))) (node (node (lf 2080595991) (lf 100059853537320) (lf 2080595991) (lf 2080595991)) (node (lf 15503794375) (lf 9150593976835685220424) (lf 15503794375) (lf 15503794375)) (node (lf 1108012517094375590) (lf 909804095509020684) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3342697) (lf 999900283486847014) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1597575) (lf 136347495333895) (lf 8191264200311683235902) (lf 1597575)) (node (lf 90067113590792198824411146) (lf 8412697176895033917484) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 53331750395977) (lf 1103512760522489876) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986798647) (lf 792714904183635988) (lf 7986798647) (lf 7986798647))) (node (node (lf 5167751181) (lf 136347495530507) (lf 5167751181) (lf 5167751181)) (node (lf 3691421747) (lf 100060658876470) (lf 3691421747) (lf 3691421747)) (node (lf 52232909840411) (lf 16443179096) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211543) (lf 122052099637270) (lf 3211543) (lf 3211543))) (node (node (lf 5704687637) (lf 1116976278525132824) (lf 5704687637) (lf 5704687637)) (node (lf 21475369008) (lf 1026940568519524410) (lf 21475369008) (lf 21475369008)) (node (lf 1153045214564942032) (lf 765686709349597192) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3195205) (lf 891817190561988670) (lf 3195205) (lf 3195205))) (node (node (lf 1008894837821472912) (lf 109955995140136) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 48933703852101) (lf 1117019159478976588) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040878251) (lf 738667310608580620) (lf 16040878251) (lf 16040878251)) (node (lf 3539321) (lf 792726998811541546) (lf 3539321) (lf 3539321)))) (node (node (node (lf 4630683653) (lf 9328656442) (lf 936857580050448454) (lf 4630683653)) (node (lf 59926672416781) (lf 1116992771199516724) (lf 59926672416781) (lf 59926672416781)) (node (lf 1745107) (lf 134701181567012) (lf 1745107) (lf 1745107)) (node (lf 893021) (lf 7674728321559367811092) (lf 893021) (lf 893021))) (node (node (lf 1302673) (lf 1035953265466703883) (lf 1302673) (lf 1302673)) (node (lf 11437512784544503578662) (lf 7822320307239519846454) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 999920078253801626) (lf 720652915320127496) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3490077) (lf 7453277323980437848090) (lf 3490077) (lf 3490077))) (node (node (lf 13745439023113) (lf 8043735262827291246616) (lf 13745439023113) (lf 13745439023113)) (node (lf 55530236715075) (lf 119852807848000) (lf 55530236715075) (lf 55530236715075)) (node (lf 1859747) (lf 7674728314962298044424) (lf 1859747) (lf 1859747)) (node (lf 3375445) (lf 6494001601647080685604) (lf 3375445) (lf 3375445))) (node (node (lf 12013854883) (lf 125351037075496) (lf 12013854883) (lf 12013854883)) (node (lf 936859236700815496) (lf 9150612004428334268512) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1958095) (lf 936849886958714892) (lf 1958095) (lf 1958095)) (node (lf 83571943604235) (lf 93465468403754) (lf 83571943604235) (lf 83571943604235)))) (node (node (node (lf 581639) (lf 136347495383047) (lf 581639) (lf 581639)) (node (lf 846773498580123788) (lf 126450682822708) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 102762974726248130400518164) (lf 1103478676735262756) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2105593) (lf 999883785980035094) (lf 2105593) (lf 2105593))) (node (node (lf 5435957261) (lf 1035911484024356888) (lf 5435957261) (lf 5435957261)) (node (lf 16644513974) (lf 8486484158687564480566) (lf 16644513974) (lf 16644513974)) (node (lf 123160135155924) (lf 8191020976244990836744) (lf 123160135155924) (lf 123160135155924)) (node (lf 3309867) (lf 909811793030365210) (lf 3309867) (lf 3309867))) (node (node (lf 3959676955) (lf 954857684640038952) (lf 3959676955) (lf 3959676955)) (node (lf 1026930679425286276) (lf 1035953265466703936) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 57731273482279) (lf 5682263784414951669772) (lf 57731273482279) (lf 57731273482279)) (node (lf 3244383) (lf 936838888352776228) (lf 3244383) (lf 3244383))) (node (node (lf 94569074278532) (lf 1117019159478976552) (lf 94569074278532) (lf 94569074278532)) (node (lf 59928551710733) (lf 134699301928968) (lf 59928551710733) (lf 59928551710733)) (node (lf 974947) (lf 1071933684510818316) (lf 974947) (lf 974947)) (node (lf 3892641803) (lf 882809992917844030) (lf 3892641803) (lf 3892641803))))) (node (node (node (node (lf 548875) (lf 4295393291) (lf 111063023157322) (lf 548875)) (node (lf 26940786663461) (lf 1035922479140831276) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027448523) (lf 1103473178103300116) (lf 14027448523) (lf 14027448523)) (node (lf 958565) (lf 828752501322055700) (lf 958565) (lf 958565))) (node (node (lf 900803498022609030) (lf 954873081494143048) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 16040452267) (lf 1008926169741606964) (lf 16040452267) (lf 16040452267)) (node (lf 48933972287513) (lf 1103496269324222506) (lf 48933972287513) (lf 48933972287513)) (node (lf 3178765) (lf 104459510726678) (lf 3178765) (lf 3178765))) (node (node (lf 12013707411) (lf 7822239225953552613400) (lf 12013707411) (lf 12013707411)) (node (lf 4228341815) (lf 1117002666804314170) (lf 4228341815) (lf 4228341815)) (node (lf 12986944728738600517712) (lf 6125057697579801018376) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3506491) (lf 909823892490108976) (lf 3506491) (lf 3506491))) (node (node (lf 6375596055) (lf 1008906378532012072) (lf 6375596055) (lf 6375596055)) (node (lf 8486430125394151096454) (lf 981901273039798348) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273498697) (lf 6272586616372495335436) (lf 57731273498697) (lf 57731273498697)) (node (lf 3342703) (lf 7453340380972290916390) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1335443) (lf 100059450884103) (lf 999903577189843006) (lf 1335443)) (node (lf 11745468587) (lf 8486529189186280128556) (lf 11745468587) (lf 11745468587)) (node (lf 123709085573321) (lf 16443179030) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023655) (lf 891813891221798932) (lf 2023655) (lf 2023655))) (node (node (lf 94567664820362) (lf 1035944469373550603) (lf 94567664820362) (lf 94567664820362)) (node (lf 3959873587) (lf 1026920777309962294) (lf 3959873587) (lf 3959873587)) (node (lf 12765570287955624935450) (lf 134702925938750) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3326231) (lf 101165808435226) (lf 3326231) (lf 3326231))) (node (node (lf 83572884127876) (lf 981868287690801176) (lf 83572884127876) (lf 83572884127876)) (node (lf 5033746499) (lf 1117015860944044090) (lf 5033746499) (lf 5033746499)) (node (lf 1153045214430625952) (lf 792708308187611144) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3227975) (lf 1071961175657136190) (lf 3227975) (lf 3227975))) (node (node (lf 123156108083344) (lf 123151745286184) (lf 123156108083344) (lf 123156108083344)) (node (lf 48933166948361) (lf 8486511196778003169364) (lf 48933166948361) (lf 48933166948361)) (node (lf 15973761194) (lf 7674593209172499939340) (lf 15973761194) (lf 15973761194)) (node (lf 3391869) (lf 909828291207708714) (lf 3391869) (lf 3391869)))) (node (node (node (lf 11074084997) (lf 5100748811) (lf 999907975907491910) (lf 11074084997)) (node (lf 11068532859376786243596) (lf 116553870164020) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1794259) (lf 16443179168) (lf 1794259) (lf 1794259)) (node (lf 2105533) (lf 891794097059708948) (lf 2105533) (lf 2105533))) (node (node (lf 1433739) (lf 1117018061242564708) (lf 1433739) (lf 1433739)) (node (lf 105015777091763) (lf 9150485880549023481910) (lf 105015777091763) (lf 105015777091763)) (node (lf 6241869909) (lf 7674476113383164837896) (lf 6241869909) (lf 6241869909)) (node (lf 3227941) (lf 936849887898239002) (lf 3227941) (lf 3227941))) (node (node (lf 1261056275853262868) (lf 9150539907251877609496) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 55531042086981) (lf 136347495530560) (lf 55531042086981) (lf 55531042086981)) (node (lf 59930162274341) (lf 891787498916200456) (lf 59930162274341) (lf 59930162274341)) (node (lf 3490133) (lf 7453250307880231714852) (lf 3490133) (lf 3490133))) (node (node (lf 1351717) (lf 1008922871206674472) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 1103463281693196296) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 7674701295563557027852) (lf 16040911055) (lf 16040911055)) (node (lf 83572212318232) (lf 909828291610361904) (lf 83572212318232) (lf 83572212318232)))) (node (node (node (lf 1122313) (lf 109955995140107) (lf 1122313) (lf 1122313)) (node (lf 3288719403) (lf 981894675969933364) (lf 3288719403) (lf 3288719403)) (node (lf 1098999269653364884) (lf 1103490771363348516) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3195139) (lf 10738139158) (lf 3195139) (lf 3195139))) (node (node (lf 9731940489) (lf 9150359763266782461976) (lf 9731940489) (lf 9731940489)) (node (lf 16644513944) (lf 8486529194683838267446) (lf 16644513944) (lf 16644513944)) (node (lf 53332690034719) (lf 882780298318888968) (lf 53332690034719) (lf 53332690034719)) (node (lf 3211569) (lf 936833390794637338) (lf 3211569) (lf 3211569))) (node (node (lf 981871590588432522) (lf 1116987273641295912) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1630279) (lf 981894675969966152) (lf 1630279) (lf 1630279)) (node (lf 61029808136231) (lf 6272559594774731063308) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408225) (lf 7453250308979743342630) (lf 3408225) (lf 3408225))) (node (node (lf 1026915284114751620) (lf 1008900880973856812) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 51132458639373) (lf 666609718516678668) (lf 51132458639373) (lf 51132458639373)) (node (lf 811059) (lf 855765297221779476) (lf 811059) (lf 811059)) (node (lf 125353654517800) (lf 104465953390654) (lf 125353654517800) (lf 125353654517800))))) (node (node (node (node (lf 77978150488493595035746308) (lf 116553870114827) (lf 12348883032) (lf 77978150488493595035746308)) (node (lf 57727649128487) (lf 8486403088396713525292) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893198023) (lf 1103486372243030036) (lf 13893198023) (lf 13893198023)) (node (lf 2007269) (lf 7453232284685629177876) (lf 2007269) (lf 2007269))) (node (node (lf 614411) (lf 1035937872303685643) (lf 614411) (lf 614411)) (node (lf 1450033) (lf 1026943867054456884) (lf 1450033) (lf 1450033)) (node (lf 66526963769369) (lf 134701986283568) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326221) (lf 108857557303318) (lf 3326221) (lf 3326221))) (node (node (lf 945853788618653843) (lf 83567179153432) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 12819284142) (lf 125351037075514) (lf 12819284142) (lf 12819284142)) (node (lf 1585320401323098192) (lf 738665111585325064) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3350935) (lf 107764488863812) (lf 3350935) (lf 3350935))) (node (node (lf 14966595743) (lf 4295442472) (lf 14966595743) (lf 14966595743)) (node (lf 57729259987013) (lf 1008926169741606988) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731273269289) (lf 101165808320524) (lf 57731273269289) (lf 57731273269289)) (node (lf 3424627) (lf 891803992664358950) (lf 3424627) (lf 3424627)))) (node (node (node (lf 872488965) (lf 100059853537291) (lf 891820485338775620) (lf 872488965)) (node (lf 1417261) (lf 100059853537332) (lf 1417261) (lf 1417261)) (node (lf 123709085524113) (lf 16442523670) (lf 123709085524113) (lf 123709085524113)) (node (lf 13872496543863466164312) (lf 999900282278887444) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 385041) (lf 1035947767908483083) (lf 385041) (lf 385041)) (node (lf 100067571941522) (lf 100060658925622) (lf 100067571941522) (lf 100067571941522)) (node (lf 121510733439179) (lf 134703328591940) (lf 121510733439179) (lf 121510733439179)) (node (lf 3162395) (lf 87971265708058) (lf 3162395) (lf 3162395))) (node (node (lf 116558434312324) (lf 7822320290746845429784) (lf 116558434312324) (lf 116558434312324)) (node (lf 15235326147) (lf 109956263641152) (lf 15235326147) (lf 15235326147)) (node (lf 15504023779) (lf 909828288926007304) (lf 15504023779) (lf 15504023779)) (node (lf 3162443) (lf 108862389289030) (lf 3162443) (lf 3162443))) (node (node (lf 2886000675) (lf 109956263641128) (lf 2886000675) (lf 2886000675)) (node (lf 57729796874249) (lf 9150621005030519259220) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693645) (lf 765688908372852748) (lf 7315693645) (lf 7315693645)) (node (lf 3506557) (lf 7453367404769078444074) (lf 3506557) (lf 3506557)))) (node (node (node (lf 13221601413) (lf 116557561364538) (lf 111057654448202) (lf 13221601413)) (node (lf 103915460059301) (lf 126450682773556) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698569875) (lf 134703731703882) (lf 14698569875) (lf 14698569875)) (node (lf 140753864720572) (lf 936830093333495828) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 1695879) (lf 83566373699608) (lf 1695879) (lf 1695879)) (node (lf 135802505322663) (lf 1035927976699068470) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510321741) (lf 720657313366704136) (lf 6510321741) (lf 6510321741)) (node (lf 3260711) (lf 7231979445490303877146) (lf 3260711) (lf 3260711))) (node (node (lf 101715631349909) (lf 9150593950447406153752) (lf 101715631349909) (lf 101715631349909)) (node (lf 125907571876035) (lf 1035944469373550656) (lf 125907571876035) (lf 125907571876035)) (node (lf 107598678076771388835266596) (lf 8191264170624869285896) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277145) (lf 792723701350400036) (lf 3277145) (lf 3277145))) (node (node (lf 55528357437477) (lf 1008926169741606952) (lf 55528357437477) (lf 55528357437477)) (node (lf 12175256455500754599946) (lf 1103473177297993736) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 17248690353) (lf 891789699013197836) (lf 17248690353) (lf 17248690353)) (node (lf 981868290710913048) (lf 855780692129726512) (lf 981868290710913048) (lf 981868290710913048)))) (node (node (node (lf 79790579942186610048679940) (lf 116553870213127) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3154468903) (lf 1117002666804314164) (lf 3154468903) (lf 3154468903)) (node (lf 14967005383) (lf 1103503965503078436) (lf 14967005383) (lf 14967005383)) (node (lf 3293443) (lf 101166210138134) (lf 3293443) (lf 3293443))) (node (node (lf 10805715081) (lf 900803493190074392) (lf 10805715081) (lf 10805715081)) (node (lf 1414164371814629402) (lf 5100798010) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6376087583) (lf 720660611901636616) (lf 6376087583) (lf 6376087583)) (node (lf 3391797) (lf 1071941381092212762) (lf 3391797) (lf 3391797))) (node (node (lf 1812111373) (lf 109955995041832) (lf 1812111373) (lf 1812111373)) (node (lf 98531217785703672605851654) (lf 1117002666804346952) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 127008828350631) (lf 7231790286609372577804) (lf 127008828350631) (lf 127008828350631)) (node (lf 3539297) (lf 7453277330577507614758) (lf 3539297) (lf 3539297))) (node (node (lf 88858040197222780681601030) (lf 8412535047308448284716) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 100344827939109294114897932) (lf 1103473177566429196) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2007267) (lf 6125012668180596998164) (lf 2007267) (lf 2007267)) (node (lf 136347495235591) (lf 891820490707484740) (lf 136347495235591) (lf 136347495235591)))))) (node (node (node (node (node (lf 90117) (lf 94567328743468) (lf 107764488405060) (lf 90117)) (node (lf 127005875298467) (lf 1008900880973905964) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449747535) (lf 1103496267310956556) (lf 7449747535) (lf 7449747535)) (node (lf 2023603) (lf 693635712381304852) (lf 2023603) (lf 2023603))) (node (node (lf 84122371432581) (lf 123154362794048) (lf 84122371432581) (lf 84122371432581)) (node (lf 7449600047) (lf 126450682921012) (lf 7449600047) (lf 7449600047)) (node (lf 16510501062) (lf 134702523793446) (lf 16510501062) (lf 16510501062)) (node (lf 3383707) (lf 96762929217558) (lf 3383707) (lf 3383707))) (node (node (lf 14027202705) (lf 1026904284635496472) (lf 14027202705) (lf 14027202705)) (node (lf 35738356244535) (lf 126450682822714) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321375) (lf 693629115311538184) (lf 15101321375) (lf 15101321375)) (node (lf 3359031) (lf 855775199403425830) (lf 3359031) (lf 3359031))) (node (node (lf 1279072873453092876) (lf 126450682724392) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 13490512067) (lf 8412697192288196706376) (lf 13490512067) (lf 13490512067)) (node (lf 1108016365720846534) (lf 8191020978444014092300) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3539301) (lf 909828290939273254) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1597573) (lf 125351036878859) (lf 891817186803892286) (lf 1597573)) (node (lf 57727649128457) (lf 8412670155297269645356) (lf 57727649128457) (lf 57727649128457)) (node (lf 16040845519) (lf 134700107235348) (lf 16040845519) (lf 16040845519)) (node (lf 8121147447) (lf 765693307493105684) (lf 8121147447) (lf 8121147447))) (node (node (lf 1155085) (lf 125353654517836) (lf 1155085) (lf 1155085)) (node (lf 11879686289) (lf 1117019159478976564) (lf 11879686289) (lf 11879686289)) (node (lf 12691900407449987383320) (lf 134703463465030) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3293455) (lf 111057654333462) (lf 3293455) (lf 3293455))) (node (node (lf 46732801155093) (lf 1008889885857628184) (lf 46732801155093) (lf 46732801155093)) (node (lf 175926223028272) (lf 1035944469373550650) (lf 175926223028272) (lf 175926223028272)) (node (lf 141302345490593) (lf 7453232278088559411208) (lf 141302345490593) (lf 141302345490593)) (node (lf 3522881) (lf 122058140024926) (lf 3522881) (lf 3522881))) (node (node (lf 123705863954585) (lf 125351036928040) (lf 123705863954585) (lf 123705863954585)) (node (lf 57730333745223) (lf 1117015860944044108) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282128667113555558440) (lf 87970326315020) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3449251) (lf 8781559997477323096102) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483134469) (lf 1116992772206690358) (lf 1071964470836396100) (lf 2483134469)) (node (lf 59926403964965) (lf 1008906378532012084) (lf 59926403964965) (lf 59926403964965)) (node (lf 6107603027) (lf 1103489671180615706) (lf 6107603027) (lf 6107603027)) (node (lf 1153058410315284664) (lf 855765298966937620) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 81605370723245044590002182) (lf 1117015861950873696) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1499191) (lf 1035927976698970166) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 134704133898320) (lf 120410684874907) (lf 120410684874907)) (node (lf 3375389) (lf 747682206444732442) (lf 3375389) (lf 3375389))) (node (node (lf 10256632915856673923078) (lf 1008889885857775640) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 15235375299) (lf 1035937872303685696) (lf 15235375299) (lf 15235375299)) (node (lf 15504007363) (lf 855758701897170952) (lf 15504007363) (lf 15504007363)) (node (lf 3178833) (lf 114359947558992) (lf 3178833) (lf 3178833))) (node (node (lf 12013838499) (lf 1117002666804314152) (lf 12013838499) (lf 12013838499)) (node (lf 114912455598217) (lf 9150612001129799385178) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449927727) (lf 882806691430170636) (lf 7449927727) (lf 7449927727)) (node (lf 3441023) (lf 909820590197129258) (lf 3441023) (lf 3441023)))) (node (node (node (lf 73735) (lf 125351036928011) (lf 122052770775128) (lf 73735)) (node (lf 103915460010125) (lf 119852807749684) (lf 103915460010125) (lf 103915460010125)) (node (lf 102762974726248130400632900) (lf 134706147623022) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 210014640652350) (lf 855768595756695574) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1187857) (lf 954846689523728408) (lf 1187857) (lf 1187857)) (node (lf 1107989974220161190) (lf 9150539923744552026166) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101305051) (lf 7453151213295266594824) (lf 15101305051) (lf 15101305051)) (node (lf 3195179) (lf 7453376403172240179226) (lf 3195179) (lf 3195179))) (node (node (lf 101165338624136) (lf 94562295316520) (lf 101165338624136) (lf 101165338624136)) (node (lf 125908377182341) (lf 1117012562409111616) (lf 125908377182341) (lf 125908377182341)) (node (lf 1099004218327990436) (lf 74773770731528) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3490139) (lf 882795693897973796) (lf 3490139) (lf 3490139))) (node (node (lf 88255274378863047984037892) (lf 1117015860944044072) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 59928820162635) (lf 1103489669972656136) (lf 59928820162635) (lf 59928820162635)) (node (lf 17181573296) (lf 936825695286984716) (lf 17181573296) (lf 17181573296)) (node (lf 94567328481320) (lf 909823887658270768) (lf 94567328481320) (lf 94567328481320))))) (node (node (node (node (lf 286727) (lf 3892740107) (lf 108864000032838) (lf 286727)) (node (lf 1035927981061849222) (lf 954857684640202796) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989319) (lf 1103466581033435156) (lf 6375989319) (lf 6375989319)) (node (lf 1108019663920054450) (lf 909815095591780372) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 7379382255801213173892) (lf 125353654517824) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040468655) (lf 1026937269984591924) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769429) (lf 134701315194918) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260681) (lf 122058139484182) (lf 3260681) (lf 3260681))) (node (node (lf 1812111379) (lf 819738699360550936) (lf 1812111379) (lf 1812111379)) (node (lf 4362592303) (lf 981894675969933370) (lf 4362592303) (lf 4362592303)) (node (lf 1843297) (lf 909815094786473992) (lf 1843297) (lf 1843297)) (node (lf 3359035) (lf 909820593955225642) (lf 3359035) (lf 3359035))) (node (node (lf 4228112411) (lf 900819985864507432) (lf 4228112411) (lf 4228112411)) (node (lf 13893165251) (lf 8486529204579442917448) (lf 13893165251) (lf 13893165251)) (node (lf 1108016365720617126) (lf 76971719704588) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3162479) (lf 101166210678822) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1204363) (lf 136348502523956) (lf 909831585313407038) (lf 1204363)) (node (lf 10994466657705893576714) (lf 9150566939844758159404) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 101553310987325458780586000) (lf 16442982422) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16712130791) (lf 792714905257377812) (lf 16712130791) (lf 16712130791))) (node (node (lf 81000834017446539126980612) (lf 136348770959436) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959857203) (lf 954863182198292534) (lf 3959857203) (lf 3959857203)) (node (lf 50033349713947) (lf 16443179112) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227927) (lf 6980042774) (lf 3227927) (lf 3227927))) (node (node (lf 83418980840614172431630340) (lf 900803493190172696) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1597507) (lf 1117012562409111610) (lf 1597507) (lf 1597507)) (node (lf 1013431976714698912) (lf 828759097586614280) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3342661) (lf 909831589071503422) (lf 3342661) (lf 3342661))) (node (node (lf 123156108132504) (lf 5100797992) (lf 123156108132504) (lf 123156108132504)) (node (lf 57729796874309) (lf 8412697198885266473044) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040681643) (lf 738667311682322444) (lf 16040681643) (lf 16040681643)) (node (lf 3187075) (lf 792726999885283370) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630814725) (lf 109960223064122) (lf 936857581124190278) (lf 4630814725)) (node (lf 59926403915789) (lf 4295442484) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698586323) (lf 134701315784742) (lf 14698586323) (lf 14698586323)) (node (lf 208914994790492) (lf 882786896731209748) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 1433745) (lf 1035953267949748324) (lf 1433745) (lf 1433745)) (node (lf 11437512784544503578646) (lf 8265042165009354391606) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 990912328639266970) (lf 828739306377019400) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3522845) (lf 792718202718519322) (lf 3522845) (lf 3522845))) (node (node (lf 48929945346069) (lf 8265096191712208519192) (lf 48929945346069) (lf 48929945346069)) (node (lf 46734412161093) (lf 123151745384512) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 882780299661443080) (lf 1876069) (lf 1876069)) (node (lf 3391829) (lf 828753601907441700) (lf 3391829) (lf 3391829))) (node (node (lf 15235080355) (lf 126450682921000) (lf 15235080355) (lf 15235080355)) (node (lf 110514207752328) (lf 9150621011627589025888) (lf 110514207752328) (lf 110514207752328)) (node (lf 1958063) (lf 101164465717260) (lf 1958063) (lf 1958063)) (node (lf 83571943735320) (lf 1071950177185234986) (lf 83571943735320) (lf 83571943735320)))) (node (node (node (lf 1122439) (lf 136347495383051) (lf 1122439) (lf 1122439)) (node (lf 846771849111306380) (lf 136347495432244) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 117112149942421) (lf 134702523777060) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249018081) (lf 84669374873622) (lf 17249018081) (lf 17249018081))) (node (node (lf 3288473609) (lf 1116976278524985368) (lf 3288473609) (lf 3288473609)) (node (lf 136351858475160) (lf 9150566945342316298294) (lf 136351858475160) (lf 136351858475160)) (node (lf 1826911) (lf 666607518621007880) (lf 1826911) (lf 1826911)) (node (lf 3391789) (lf 8191264180520473935898) (lf 3391789) (lf 3391789))) (node (node (lf 6107389979) (lf 1008900880973791272) (lf 6107389979) (lf 6107389979)) (node (lf 8412670170696942895236) (lf 1117018059967332416) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61029942616135) (lf 720657313635139596) (lf 61029942616135) (lf 61029942616135)) (node (lf 3277151) (lf 999889283538681892) (lf 3277151) (lf 3277151))) (node (node (lf 125355869642914) (lf 819749693805723692) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535388872717) (lf 1103503963624030216) (lf 44535388872717) (lf 44535388872717)) (node (lf 974931) (lf 693635708220522516) (lf 974931) (lf 974931)) (node (lf 109960223064104) (lf 891817192172601406) (lf 109960223064104) (lf 109960223064104))))) (node (node (node (node (lf 286739) (lf 9328656436) (lf 111063023288394) (lf 286739)) (node (lf 22542605918217) (lf 1116987273641459756) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027448519) (lf 1103475377126588436) (lf 14027448519) (lf 14027448519)) (node (lf 958549) (lf 7453223277486374420500) (lf 958549) (lf 958549))) (node (node (lf 106507) (lf 1008916277022687304) (lf 106507) (lf 106507)) (node (lf 12819226791) (lf 1026940568519524404) (lf 12819226791) (lf 12819226791)) (node (lf 66526426865689) (lf 134701583630378) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195149) (lf 999903577189629974) (lf 3195149) (lf 3195149))) (node (node (lf 14161191059) (lf 8264961083723387158552) (lf 14161191059) (lf 14161191059)) (node (lf 4228341791) (lf 116553870311482) (lf 4228341791) (lf 4228341791)) (node (lf 1585320401457348696) (lf 6493992579054663139336) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3522875) (lf 96767761383472) (lf 3522875) (lf 3522875))) (node (node (lf 6375858207) (lf 1026920777309929512) (lf 6375858207) (lf 6375858207)) (node (lf 1646665) (lf 1008922871206674508) (lf 1646665) (lf 1646665)) (node (lf 57731273498665) (lf 7010456379322219577356) (lf 57731273498665) (lf 57731273498665)) (node (lf 3482023) (lf 855775194571587622) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597587) (lf 100064618299446) (lf 104460584681534) (lf 1597587)) (node (lf 11611234467) (lf 9150611975841031946284) (lf 11611234467) (lf 11611234467)) (node (lf 14027448521) (lf 134702925594646) (lf 14027448521) (lf 14027448521)) (node (lf 16577781943) (lf 909828289731313684) (lf 16577781943) (lf 16577781943))) (node (node (lf 94567463469188) (lf 1117009264881107028) (lf 94567463469188) (lf 94567463469188)) (node (lf 3691405331) (lf 1035927976698921014) (lf 3691405331) (lf 3691405331)) (node (lf 12765561280206010400794) (lf 1103490773510832196) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3408153) (lf 855771900465889306) (lf 3408153) (lf 3408153))) (node (node (lf 116558434312338) (lf 1008889885857677336) (lf 116558434312338) (lf 116558434312338)) (node (lf 13356277955) (lf 1035953265466703930) (lf 13356277955) (lf 13356277955)) (node (lf 1859683) (lf 855785093397463048) (lf 1859683) (lf 1859683)) (node (lf 3260743) (lf 909834887606386756) (lf 3260743) (lf 3260743))) (node (node (lf 1335331) (lf 125351036977192) (lf 1335331) (lf 1335331)) (node (lf 57729259970569) (lf 9150593983432754987092) (lf 57729259970569) (lf 57729259970569)) (node (lf 15973564586) (lf 747674509863337996) (lf 15973564586) (lf 15973564586)) (node (lf 3416479) (lf 101166478983210) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221568645) (lf 9328754746) (lf 936859779073704010) (lf 13221568645)) (node (lf 97318390292645) (lf 119852807700532) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728707) (lf 104464343015486) (lf 1728707) (lf 1728707)) (node (lf 2007261) (lf 7674755343157132083220) (lf 2007261) (lf 2007261))) (node (node (lf 1695883) (lf 1117019159478976523) (lf 1695883) (lf 1695883)) (node (lf 101717107957927) (lf 954863182198439990) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241869901) (lf 630578720528236552) (lf 6241869901) (lf 6241869901)) (node (lf 3162407) (lf 101165405241370) (lf 3162407) (lf 3162407))) (node (node (lf 1261056275853262856) (lf 9150566928849641881624) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 97926090784102505085681668) (lf 981901273039798336) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678076773038304280644) (lf 891787499989942280) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3539285) (lf 765702103586127908) (lf 3539285) (lf 3539285))) (node (node (lf 29139809902627) (lf 1026937269984591912) (lf 29139809902627) (lf 29139809902627)) (node (lf 50032947060803) (lf 134699301388296) (lf 50032947060803) (lf 50032947060803)) (node (lf 17248936145) (lf 855760900920426508) (lf 17248936145) (lf 17248936145)) (node (lf 900803497418096664) (lf 101166881636400) (lf 900803497418096664) (lf 900803497418096664)))) (node (node (node (lf 22541666230281) (lf 109960491499584) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288719399) (lf 1008916274136809524) (lf 3288719399) (lf 3288719399)) (node (lf 1098995421161226388) (lf 1103492970386636836) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3227907) (lf 10738270230) (lf 3227907) (lf 3227907))) (node (node (lf 10805715085) (lf 819738698689445912) (lf 10805715085) (lf 10805715085)) (node (lf 34638576115739) (lf 9150611981338590085174) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510338127) (lf 909801896485765128) (lf 6510338127) (lf 6510338127)) (node (lf 3244337) (lf 936833391868379162) (lf 3244337) (lf 3244337))) (node (node (lf 119857371897994) (lf 100059182432296) (lf 119857371897994) (lf 119857371897994)) (node (lf 56629748359235) (lf 1008916274136842312) (lf 56629748359235) (lf 56629748359235)) (node (lf 108203214782563847118798886) (lf 6493920523659648335884) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440993) (lf 765703202024013862) (lf 3440993) (lf 3440993))) (node (node (lf 125355869642884) (lf 1026915279751774252) (lf 125355869642884) (lf 125355869642884)) (node (lf 59928551661581) (lf 1103463281961631756) (lf 59928551661581) (lf 59928551661581)) (node (lf 679987) (lf 909808493555531796) (lf 679987) (lf 679987)) (node (lf 126452897726504) (lf 999903583229689918) (lf 126452897726504) (lf 126452897726504))))) (node (node (node (node (lf 1106053) (lf 119856096297012) (lf 122058139566174) (lf 1106053)) (node (lf 57727112241161) (lf 954857684640301100) (lf 57727112241161) (lf 57727112241161)) (node (lf 14966972619) (lf 1103489670777962516) (lf 14966972619) (lf 14966972619)) (node (lf 2007253) (lf 747678907909849108) (lf 2007253) (lf 2007253))) (node (node (lf 1155211) (lf 1117002667811340360) (lf 1155211) (lf 1155211)) (node (lf 35737416605737) (lf 1035951066443415604) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526426767385) (lf 134701986414640) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162383) (lf 108858631045142) (lf 3162383) (lf 3162383))) (node (node (lf 1220629) (lf 900803493190123544) (lf 1220629) (lf 1220629)) (node (lf 12819284126) (lf 136347495530554) (lf 12819284126) (lf 12819284126)) (node (lf 123710025212113) (lf 738665112659066888) (lf 123710025212113) (lf 123710025212113)) (node (lf 3375425) (lf 108864000491590) (lf 3375425) (lf 3375425))) (node (node (lf 12819095707) (lf 109955995090984) (lf 12819095707) (lf 12819095707)) (node (lf 40136939708425) (lf 1026940568519524428) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500738633) (lf 855771899526365196) (lf 66527500738633) (lf 66527500738633)) (node (lf 3252619) (lf 7674755353052736733222) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409359877) (lf 900819990092513334) (lf 936856480538820676) (lf 1409359877)) (node (lf 26941055131685) (lf 900819985864507444) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027399313) (lf 134700913082394) (lf 14027399313) (lf 14027399313)) (node (lf 1693419988264583272) (lf 101165002719252) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 647185) (lf 1117012563684425818) (lf 647185) (lf 647185)) (node (lf 1387172460461703204) (lf 954863182198341686) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 121510733373595) (lf 134703462678598) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195163) (lf 87971265839130) (lf 3195163) (lf 3195163))) (node (node (lf 30238650343447) (lf 8265042148516679974936) (lf 30238650343447) (lf 30238650343447)) (node (lf 13624729795) (lf 954873077803057216) (lf 13624729795) (lf 13624729795)) (node (lf 1876195) (lf 936849886690279432) (lf 1876195) (lf 1876195)) (node (lf 3195211) (lf 108862389420102) (lf 3195211) (lf 3195211))) (node (node (lf 3422871587) (lf 954873077803057192) (lf 3422871587) (lf 3422871587)) (node (lf 57730333745161) (lf 8412724223781565628506) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315693613) (lf 765688909446594572) (lf 7315693613) (lf 7315693613)) (node (lf 3539325) (lf 7453376411968333201450) (lf 3539325) (lf 3539325)))) (node (node (node (lf 11074183301) (lf 119856096297018) (lf 1071967769371279434) (lf 11074183301)) (node (lf 103915460059277) (lf 136347495383092) (lf 103915460059277) (lf 103915460059277)) (node (lf 1744981) (lf 134704134357072) (lf 1744981) (lf 1744981)) (node (lf 7986864223) (lf 999880487445659668) (lf 7986864223) (lf 7986864223))) (node (node (lf 1433759) (lf 819738698689347608) (lf 1433759) (lf 1433759)) (node (lf 855785096552530086) (lf 1116992771199696950) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 794717) (lf 6124985639985762959368) (lf 794717) (lf 794717)) (node (lf 3309863) (lf 7453340374375221149722) (lf 3309863) (lf 3309863))) (node (node (lf 101715094446217) (lf 8486529178191163850776) (lf 101715094446217) (lf 101715094446217)) (node (lf 125908377182403) (lf 1117009263874179136) (lf 125908377182403) (lf 125908377182403)) (node (lf 107598678076773038304034852) (lf 909801898499457032) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3342681) (lf 909828290805055524) (lf 3342681) (lf 3342681))) (node (node (lf 29139809902597) (lf 1026940568519524392) (lf 29139809902597) (lf 29139809902597)) (node (lf 13893198019) (lf 1103475376321282056) (lf 13893198019) (lf 13893198019)) (node (lf 17181819088) (lf 7674755338759085572108) (lf 17181819088) (lf 17181819088)) (node (lf 1008889888475185176) (lf 855780693203468336) (lf 1008889888475185176) (lf 1008889888475185176)))) (node (node (node (lf 79791760533807327459983364) (lf 116557292929088) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4228243499) (lf 116553870311476) (lf 4228243499) (lf 4228243499)) (node (lf 16577716423) (lf 134701181108260) (lf 16577716423) (lf 16577716423)) (node (lf 3318163) (lf 909818389160312854) (lf 3318163) (lf 3318163))) (node (node (lf 11879456905) (lf 83567984410648) (lf 11879456905) (lf 11879456905)) (node (lf 1414164371814563866) (lf 116553870213178) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 12913153249393756454942) (lf 7010456377123196321800) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3424565) (lf 101166076919844) (lf 3424565) (lf 3424565))) (node (node (lf 6241345557) (lf 116553870114856) (lf 6241345557) (lf 6241345557)) (node (lf 12027736542807803314182) (lf 8265096218100487585864) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 135805726941383) (lf 7305577262904345001996) (lf 135805726941383) (lf 135805726941383)) (node (lf 3391845) (lf 792724800862027814) (lf 3391845) (lf 3391845))) (node (node (lf 88859811084653856798556166) (lf 8486322023603420708908) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1695823) (lf 1103475376589717516) (lf 1695823) (lf 1695823)) (node (lf 2007251) (lf 6493947549655459119124) (lf 2007251) (lf 2007251)) (node (lf 136348770959400) (lf 909834889216999492) (lf 136348770959400) (lf 136348770959400)))))) (node (node (node (node (node (lf 155653) (lf 1026915282369413164) (lf 1071964475802632260) (lf 155653)) (node (lf 127005875364007) (lf 1026915279751823404) (lf 127005875364007) (lf 127005875364007)) (node (lf 5302214727) (lf 134699570364428) (lf 5302214727) (lf 5302214727)) (node (lf 1859795) (lf 693635713455046676) (lf 1859795) (lf 1859795))) (node (node (lf 110511187370117) (lf 123151745286155) (lf 110511187370117) (lf 110511187370117)) (node (lf 11879702699) (lf 136347495530548) (lf 11879702699) (lf 11879702699)) (node (lf 16510599366) (lf 1103489671985922086) (lf 16510599366) (lf 16510599366)) (node (lf 3178761) (lf 104465953177622) (lf 3178761) (lf 3178761))) (node (node (lf 7674638256168252833928) (lf 1035911484024455192) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 35738356244511) (lf 136347495432250) (lf 35738356244511) (lf 35738356244511)) (node (lf 14967070927) (lf 101165808287752) (lf 14967070927) (lf 14967070927)) (node (lf 3408183) (lf 909818394931970086) (lf 3408183) (lf 3408183))) (node (node (lf 156136825323532) (lf 136347495333928) (lf 156136825323532) (lf 156136825323532)) (node (lf 13893181639) (lf 9150566955237920948296) (lf 13893181639) (lf 13893181639)) (node (lf 1108016365720846502) (lf 666609717644263436) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3457383) (lf 936849888703545382) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1204359) (lf 125353654517812) (lf 7674755366246876266558) (lf 1204359)) (node (lf 10920940892388331929636) (lf 8486457131592242069548) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1712209) (lf 1103503964429336596) (lf 1712209) (lf 1712209)) (node (lf 974951) (lf 828759098391920660) (lf 974951) (lf 974951))) (node (node (lf 1140957189) (lf 126450682920971) (lf 1140957189) (lf 1140957189)) (node (lf 97318457409680) (lf 100059853570102) (lf 97318457409680) (lf 97318457409680)) (node (lf 1794139) (lf 134703731900490) (lf 1794139) (lf 1794139)) (node (lf 3195157) (lf 1071967769371164694) (lf 3195157) (lf 3195157))) (node (node (lf 3556941829) (lf 1026904284635545624) (lf 3556941829) (lf 3556941829)) (node (lf 21475369022) (lf 1117009263874179130) (lf 21475369022) (lf 21475369022)) (node (lf 123709890896033) (lf 747672311913824264) (lf 123709890896033) (lf 123709890896033)) (node (lf 3547567) (lf 12349341800) (lf 3547567) (lf 3547567))) (node (node (lf 123705863905425) (lf 126450682773544) (lf 123705863905425) (lf 123705863905425)) (node (lf 48933166964745) (lf 1035953265466703948) (lf 48933166964745) (lf 48933166964745)) (node (lf 13282196222757233557544) (lf 7453223273088327909388) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3473785) (lf 999890383050309670) (lf 3473785) (lf 3473785)))) (node (node (node (lf 4630618117) (lf 9060220986) (lf 909835982286176326) (lf 4630618117)) (node (lf 26941055082509) (lf 1026920777309929524) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107586627) (lf 1103496268250480666) (lf 6107586627) (lf 6107586627)) (node (lf 136905708437688) (lf 855765300040679444) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1187979) (lf 1117015860944044043) (lf 1187979) (lf 1187979)) (node (lf 34638307581975) (lf 1116992771199598646) (lf 34638307581975) (lf 34638307581975)) (node (lf 999920078253867210) (lf 16442523736) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3391773) (lf 7453250302382673575962) (lf 3391773) (lf 3391773))) (node (node (lf 10256632915856606773254) (lf 1026904284635693080) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8338874188302428700867) (lf 1117002666804314176) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007331) (lf 855758702970912776) (lf 15504007331) (lf 15504007331)) (node (lf 3244369) (lf 10738270296) (lf 3244369) (lf 3244369))) (node (node (lf 15235063971) (lf 116553870311464) (lf 15235063971) (lf 15235063971)) (node (lf 114362699792580) (lf 9150621008329054142554) (lf 114362699792580) (lf 114362699792580)) (node (lf 1648378493358686254) (lf 891813890684928012) (lf 1648378493358686254) (lf 1648378493358686254)) (node (lf 3506559) (lf 936842186887659562) (lf 3506559) (lf 3506559)))) (node (node (node (lf 188423) (lf 125353654517818) (lf 1071978764487606360) (lf 188423)) (node (lf 846773498580123812) (lf 123151745286196) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 102762974726248130400632852) (lf 1103473179177041956) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 210014640521278) (lf 909811792090447894) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1140957193) (lf 1008889885857480728) (lf 1140957193) (lf 1140957193)) (node (lf 136901614297241) (lf 8265123229802647207990) (lf 136901614297241) (lf 136901614297241)) (node (lf 14832853205) (lf 7674512142180183867400) (lf 14832853205) (lf 14832853205)) (node (lf 3244331) (lf 891797395594592282) (lf 3244331) (lf 3244331))) (node (node (lf 101165808427144) (lf 900814488306286632) (lf 101165808427144) (lf 101165808427144)) (node (lf 1026937276696404162) (lf 1026943867054456896) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 134155788124324) (lf 1071931485487562760) (lf 134155788124324) (lf 134155788124324)) (node (lf 3539291) (lf 909817290588504100) (lf 3539291) (lf 3539291))) (node (node (lf 125905692565667) (lf 1035953265466703912) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388921869) (lf 1103490769484300296) (lf 44535388921869) (lf 44535388921869)) (node (lf 974965) (lf 999876089399148556) (lf 974965) (lf 974965)) (node (lf 9060122664) (lf 909823888732012592) (lf 9060122664) (lf 9060122664))))) (node (node (node (node (lf 155659) (lf 9328607284) (lf 1071965575314260038) (lf 155659)) (node (lf 1035927981531652230) (lf 981879282807078956) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449731143) (lf 134700913033236) (lf 7449731143) (lf 7449731143)) (node (lf 2007157) (lf 87970863054868) (lf 2007157) (lf 2007157))) (node (node (lf 900799099506311300) (lf 136348502523968) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745452199) (lf 1035944469373550644) (lf 11745452199) (lf 11745452199)) (node (lf 53332287332377) (lf 134701315325990) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293449) (lf 12348882966) (lf 3293449) (lf 3293449))) (node (node (lf 1812127763) (lf 7379517368183718068248) (lf 1812127763) (lf 1812127763)) (node (lf 4362592287) (lf 1008916274136809530) (lf 4362592287) (lf 4362592287)) (node (lf 53332690018385) (lf 87970057748488) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391803) (lf 93469226500138) (lf 3391803) (lf 3391803))) (node (node (lf 6375596059) (lf 100060658843688) (lf 6375596059) (lf 6375596059)) (node (lf 15503777987) (lf 9150611991234194735176) (lf 15503777987) (lf 15503777987)) (node (lf 9076870067985174806694) (lf 76972793446412) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3285391) (lf 1071957877524906022) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335435) (lf 136347495333899) (lf 936853182003937342) (lf 1335435)) (node (lf 10994520702001000833034) (lf 8412724198492798189612) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 12396576851988690042896) (lf 134701180551190) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2040055) (lf 855785094202769428) (lf 2040055) (lf 2040055))) (node (node (lf 774698310208405636) (lf 981901276328181844) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3557187619) (lf 981884780365168694) (lf 3557187619) (lf 3557187619)) (node (lf 12765570287955625001034) (lf 1103489673596534846) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3277079) (lf 130849266401302) (lf 3277079) (lf 3277079))) (node (node (lf 117108257235091) (lf 83567984508952) (lf 117108257235091) (lf 117108257235091)) (node (lf 4765294659) (lf 1026943867054456890) (lf 4765294659) (lf 4765294659)) (node (lf 1153045214564941984) (lf 7010555456314998652936) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3162439) (lf 104464342777918) (lf 3162439) (lf 3162439))) (node (node (lf 123156108132496) (lf 116553870213160) (lf 123156108132496) (lf 123156108132496)) (node (lf 44535120437257) (lf 9150566961834990714964) (lf 44535120437257) (lf 44535120437257)) (node (lf 15235375275) (lf 828753600296828940) (lf 15235375275) (lf 15235375275)) (node (lf 3219847) (lf 855785095679164458) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9463472261) (lf 109960491499578) (lf 999907975236354118) (lf 9463472261)) (node (lf 11068532859376786292772) (lf 109955995090996) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14295916739) (lf 134701986873392) (lf 14295916739) (lf 14295916739)) (node (lf 2105589) (lf 7453376399873705295892) (lf 2105589) (lf 2105589))) (node (node (lf 1695889) (lf 1117018060974129252) (lf 1695889) (lf 1695889)) (node (lf 11437512780695877238806) (lf 8412616117599299239990) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1810525) (lf 7305541231908302716936) (lf 1810525) (lf 1810525)) (node (lf 3178789) (lf 855785094605422618) (lf 3178789) (lf 3178789))) (node (node (lf 48929945346057) (lf 8412670144302153367576) (lf 48929945346057) (lf 48929945346057)) (node (lf 55530505183301) (lf 125351037075520) (lf 55530505183301) (lf 55530505183301)) (node (lf 59930430971941) (lf 882780300735184904) (lf 59930430971941) (lf 59930430971941)) (node (lf 3424597) (lf 7453232293481722200100) (lf 3424597) (lf 3424597))) (node (node (lf 12013887651) (lf 136347495530536) (lf 12013887651) (lf 12013887651)) (node (lf 114362699792520) (lf 9150621013826612281444) (lf 114362699792520) (lf 114362699792520)) (node (lf 16040911055) (lf 101164465848332) (lf 16040911055) (lf 16040911055)) (node (lf 83571943833624) (lf 855785096081817648) (lf 83571943833624) (lf 83571943833624)))) (node (node (node (lf 1368199) (lf 136348770959418) (lf 1368199) (lf 1368199)) (node (lf 846773498580074636) (lf 109956263641140) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121510330671253) (lf 1103486373316771876) (lf 121510330671253) (lf 121510330671253)) (node (lf 2105569) (lf 12349341718) (lf 2105569) (lf 2105569))) (node (node (lf 5435957257) (lf 774702702281457688) (lf 5435957257) (lf 5435957257)) (node (lf 136351858475160) (lf 8412724203990356328502) (lf 136351858475160) (lf 136351858475160)) (node (lf 53332690034767) (lf 87970057207816) (lf 53332690034767) (lf 53332690034767)) (node (lf 3457325) (lf 909811794104107034) (lf 3457325) (lf 3457325))) (node (node (lf 85232590957989897410068490) (lf 1026915279751708712) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1026937276495052932) (lf 1117019159478976576) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61029942616103) (lf 6051198665889813790732) (lf 61029942616103) (lf 61029942616103)) (node (lf 3318163) (lf 1071946878650351652) (lf 3318163) (lf 3318163))) (node (node (lf 1026915284114751620) (lf 94562295382060) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 51132727140365) (lf 134699302060040) (lf 51132727140365) (lf 51132727140365)) (node (lf 974899) (lf 87970862514196) (lf 974899) (lf 974899)) (node (lf 116557292929064) (lf 909831590682116158) (lf 116557292929064) (lf 116557292929064))))) (node (node (node (node (lf 548883) (lf 109960223064116) (lf 114361558040656) (lf 548883)) (node (lf 57727112241189) (lf 900814488574951468) (lf 57727112241189) (lf 57727112241189)) (node (lf 14966989007) (lf 1103478675661520916) (lf 14966989007) (lf 14966989007)) (node (lf 958517) (lf 738671708655091732) (lf 958517) (lf 958517))) (node (node (lf 221195) (lf 1026930675263766600) (lf 221195) (lf 221195)) (node (lf 16040452263) (lf 1035947767908483124) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769417) (lf 1103486374122078256) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244301) (lf 909834881834975254) (lf 3244301) (lf 3244301))) (node (node (lf 12013756563) (lf 8412535036313332006936) (lf 12013756563) (lf 12013756563)) (node (lf 96111964126363120197550110) (lf 119852807847994) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1585320401457348688) (lf 828752500516749320) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3244351) (lf 96767761514544) (lf 3244351) (lf 3244351))) (node (node (lf 10805829787) (lf 1035927976698888232) (lf 10805829787) (lf 10805829787)) (node (lf 44535120453701) (lf 1026937269984591948) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500755017) (lf 7453178237092054122508) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359091) (lf 855775195645329446) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1597603) (lf 100059450884107) (lf 891820484265033796) (lf 1597603)) (node (lf 11745452195) (lf 9150620983040286703660) (lf 11745452195) (lf 11745452195)) (node (lf 15101206735) (lf 134703328296982) (lf 15101206735) (lf 15101206735)) (node (lf 2023607) (lf 936849887495585812) (lf 2023607) (lf 2023607))) (node (node (lf 139275) (lf 1117009265149542484) (lf 139275) (lf 139275)) (node (lf 12282388643) (lf 1116992771199549494) (lf 12282388643) (lf 12282388643)) (node (lf 122610379350219) (lf 1103496271069052996) (lf 122610379350219) (lf 122610379350219)) (node (lf 3424537) (lf 891800697484918810) (lf 3424537) (lf 3424537))) (node (node (lf 954846693886673028) (lf 1026904284635594776) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 13624713411) (lf 1117018059967332410) (lf 13624713411) (lf 13624713411)) (node (lf 6913040483) (lf 882806691161735176) (lf 6913040483) (lf 6913040483)) (node (lf 3293511) (lf 107762877661252) (lf 3293511) (lf 3293511))) (node (node (lf 2617548835) (lf 126450682822696) (lf 2617548835) (lf 2617548835)) (node (lf 57730333810761) (lf 8486529211176512684116) (lf 57730333810761) (lf 57730333810761)) (node (lf 15168258218) (lf 7453250294686092181516) (lf 15168258218) (lf 15168258218)) (node (lf 3441021) (lf 7453340383171314171946) (lf 3441021) (lf 3441021)))) (node (node (node (lf 10000375941) (lf 116557292929082) (lf 936859780147445834) (lf 10000375941)) (node (lf 103915728511147) (lf 123151745237044) (lf 103915728511147) (lf 103915728511147)) (node (lf 1728659) (lf 134702926397502) (lf 1728659) (lf 1728659)) (node (lf 2007229) (lf 909808494495481876) (lf 2007229) (lf 2007229))) (node (node (lf 1302663) (lf 1117019160754192486) (lf 1302663) (lf 1302663)) (node (lf 105015777091751) (lf 981884780365316150) (lf 105015777091751) (lf 105015777091751)) (node (lf 761947) (lf 630578721601978376) (lf 761947) (lf 761947)) (node (lf 3211559) (lf 999900282681540634) (lf 3211559) (lf 3211559))) (node (node (lf 1261056275853246472) (lf 8412724187497681911832) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 97926681115941660810297348) (lf 1008922871206674496) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 107598678076773038304280612) (lf 7674755336560062316552) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178841) (lf 828759099465662500) (lf 3178841) (lf 3178841))) (node (node (lf 29140078338083) (lf 1035944469373550632) (lf 29140078338083) (lf 29140078338083)) (node (lf 99739700883462732043010058) (lf 134700912934920) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17248936113) (lf 7453367388276404027404) (lf 17248936113) (lf 17248936113)) (node (lf 83571944030232) (lf 101166881767472) (lf 83571944030232) (lf 83571944030232)))) (node (node (node (lf 40133852274697) (lf 5100797963) (lf 40133852274697) (lf 40133852274697)) (node (lf 4228259887) (lf 1026930672914726964) (lf 4228259887) (lf 4228259887)) (node (lf 9003002017000365523092) (lf 1103496268921569316) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3252619) (lf 909817289648668694) (lf 3252619) (lf 3252619))) (node (node (lf 11879456909) (lf 83566776451096) (lf 11879456909) (lf 11879456909)) (node (lf 34638576050203) (lf 9150620988537844842550) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510338079) (lf 936823494652641288) (lf 6510338079) (lf 6510338079)) (node (lf 3309873) (lf 999883785980543002) (lf 3309873) (lf 3309873))) (node (node (lf 119857170497674) (lf 3892740136) (lf 119857170497674) (lf 119857170497674)) (node (lf 56630151028807) (lf 1026930672914759752) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407143526599) (lf 828743704692031500) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490145) (lf 828759099599880230) (lf 3490145) (lf 3490145))) (node (node (lf 1368103) (lf 1035922479140732972) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114947140) (lf 134700912967692) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13651122103079349665842) (lf 81369766215700) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 126450682626059) (lf 104465953521726) (lf 126450682626059) (lf 126450682626059))))) (node (node (node (node (lf 1138821) (lf 123154362794036) (lf 130854232637544) (lf 1138821)) (node (lf 26940786647049) (lf 1026915279751970860) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040714443) (lf 1103490770289606676) (lf 16040714443) (lf 16040714443)) (node (lf 2023543) (lf 828755799856988180) (lf 2023543) (lf 2023543))) (node (node (lf 1269899) (lf 1117002668079775816) (lf 1269899) (lf 1269899)) (node (lf 11215841098488869093392) (lf 1117015860944044084) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12691792317210304249880) (lf 104465953628222) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3211535) (lf 936859778536783894) (lf 3211535) (lf 3211535))) (node (node (lf 3556941843) (lf 83567984459800) (lf 3556941843) (lf 3556941843)) (node (lf 12819218590) (lf 981901273039798330) (lf 12819218590) (lf 12819218590)) (node (lf 123710025212065) (lf 6494001586253917896712) (lf 123710025212065) (lf 123710025212065)) (node (lf 3408193) (lf 111063023747146) (lf 3408193) (lf 3408193))) (node (node (lf 14966579355) (lf 5100748840) (lf 14966579355) (lf 14966579355)) (node (lf 48933703852103) (lf 1035947767908483148) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500738601) (lf 891800696545394700) (lf 66527500738601) (lf 66527500738601)) (node (lf 3375481) (lf 909818390100131878) (lf 3375481) (lf 3375481)))) (node (node (node (lf 2483101701) (lf 954863185621057590) (lf 936856481612562500) (lf 2483101701)) (node (lf 26941055131661) (lf 100060658843700) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101206673) (lf 1103472078994309146) (lf 15101206673) (lf 15101206673)) (node (lf 1693419988264583256) (lf 1071957876316946452) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 385055) (lf 1026943869403299936) (lf 385055) (lf 385055)) (node (lf 1387172460461703188) (lf 981884780365217846) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 122610245066955) (lf 134703462809670) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244315) (lf 7453223280784909303834) (lf 3244315) (lf 3244315))) (node (node (lf 84022336846697872777953286) (lf 8412616101106624823320) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 14161600707) (lf 981894675969933376) (lf 14161600707) (lf 14161600707)) (node (lf 15369789635) (lf 101164197281800) (lf 15369789635) (lf 15369789635)) (node (lf 3375437) (lf 936859783905542218) (lf 3375437) (lf 3375437))) (node (node (lf 6644097059) (lf 1008916274136809512) (lf 6644097059) (lf 6644097059)) (node (lf 114912455614661) (lf 8486511200076538052698) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315497005) (lf 7453277316283856453644) (lf 7315497005) (lf 7315497005)) (node (lf 3359103) (lf 891806191687614506) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13221666949) (lf 123154362794042) (lf 999910174930747466) (lf 13221666949)) (node (lf 103915728511141) (lf 109955995140148) (lf 103915728511141) (lf 103915728511141)) (node (lf 48933972369429) (lf 16442982488) (lf 48933972369429) (lf 48933972369429)) (node (lf 7986733119) (lf 81370840498196) (lf 7986733119) (lf 7986733119))) (node (node (lf 1695903) (lf 83566776352792) (lf 1695903) (lf 1695903)) (node (lf 1107989974287311026) (lf 8043735279319965663286) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 6241820749) (lf 828743704423596040) (lf 6241820749) (lf 6241820749)) (node (lf 3326247) (lf 7674701303260138422298) (lf 3326247) (lf 3326247))) (node (node (lf 101715631349897) (lf 9150611964845915668504) (lf 101715631349897) (lf 101715631349897)) (node (lf 125908377215173) (lf 1008926169741606976) (lf 125908377215173) (lf 125908377215173)) (node (lf 125909316706469) (lf 936823495189987336) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359067) (lf 101166076461092) (lf 3359067) (lf 3359067))) (node (node (lf 55528894308389) (lf 1117012562409111592) (lf 55528894308389) (lf 55528894308389)) (node (lf 14698504387) (lf 1103478674856214536) (lf 14698504387) (lf 14698504387)) (node (lf 17181819056) (lf 909804096448970764) (lf 17181819056) (lf 17181819056)) (node (lf 1026904286984699928) (lf 7453367408067613327408) (lf 1026904286984699928) (lf 1026904286984699928)))) (node (node (node (lf 79791760605864921497911300) (lf 116553870213131) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7449468971) (lf 119852807847988) (lf 7449468971) (lf 7449468971)) (node (lf 135254830104774) (lf 1103512761596231716) (lf 135254830104774) (lf 135254830104774)) (node (lf 3449251) (lf 909820588183601174) (lf 3449251) (lf 3449251))) (node (node (lf 14026940553) (lf 954846689523826712) (lf 14026940553) (lf 14026940553)) (node (lf 1414162721943142426) (lf 119852807749690) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101321435) (lf 7305604282303086018568) (lf 15101321435) (lf 15101321435)) (node (lf 3473717) (lf 909817295420342308) (lf 3473717) (lf 3473717))) (node (node (lf 156132396138508) (lf 119852807651368) (lf 156132396138508) (lf 156132396138508)) (node (lf 12027736546106405347334) (lf 8412670170690432434248) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 135805726941351) (lf 7453151215494289850380) (lf 135805726941351) (lf 135805726941351)) (node (lf 3424613) (lf 855785095410728998) (lf 3424613) (lf 3424613))) (node (node (lf 88859811120682653817520134) (lf 900814488306401324) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436465227) (lf 134702523580428) (lf 5436465227) (lf 5436465227)) (node (lf 2007219) (lf 828747003763834900) (lf 2007219) (lf 2007219)) (node (lf 94561490010123) (lf 936856486981271620) (lf 94561490010123) (lf 94561490010123)))))) (node (node (node (node (node (lf 286725) (lf 100064618266676) (lf 108863999901766) (lf 286725)) (node (lf 819750800901554310) (lf 1116987273641410604) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6375989323) (lf 134699570495500) (lf 6375989323) (lf 6375989323)) (node (lf 1859763) (lf 101165808386068) (lf 1859763) (lf 1859763))) (node (node (lf 110511187435657) (lf 125353386082368) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879702695) (lf 981901273039798324) (lf 11879702695) (lf 11879702695)) (node (lf 135254830104774) (lf 1103492970520854566) (lf 135254830104774) (lf 135254830104774)) (node (lf 3211529) (lf 111063023042582) (lf 3211529) (lf 3211529))) (node (node (lf 1204243) (lf 1116976278525083672) (lf 1204243) (lf 1204243)) (node (lf 4362592315) (lf 109956263641146) (lf 4362592315) (lf 4362592315)) (node (lf 14967070879) (lf 855771899257929736) (lf 14967070879) (lf 14967070879)) (node (lf 3424567) (lf 91270203244582) (lf 3424567) (lf 3424567))) (node (node (lf 1302559) (lf 100059450884136) (lf 1302559) (lf 1302559)) (node (lf 127007486189767) (lf 8412724213885960978504) (lf 127007486189767) (lf 127007486189767)) (node (lf 1071983720075411622) (lf 8781316788803793485836) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3309929) (lf 101166210547750) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1335431) (lf 126450682724363) (lf 909831584239665214) (lf 1335431)) (node (lf 1400875) (lf 9150539918246993887276) (lf 1400875) (lf 1400875)) (node (lf 44535523156041) (lf 134700107366420) (lf 44535523156041) (lf 44535523156041)) (node (lf 974903) (lf 7453277320681902964756) (lf 974903) (lf 974903))) (node (node (lf 5167521805) (lf 136348502523980) (lf 5167521805) (lf 5167521805)) (node (lf 1466419) (lf 900819985864540214) (lf 1466419) (lf 1466419)) (node (lf 51133398212635) (lf 134704134553680) (lf 51133398212635) (lf 51133398212635)) (node (lf 3162391) (lf 114355115524118) (lf 3162391) (lf 3162391))) (node (node (lf 5704425477) (lf 1035911484024504344) (lf 5704425477) (lf 5704425477)) (node (lf 175926223028272) (lf 1008926169741606970) (lf 175926223028272) (lf 175926223028272)) (node (lf 141302345375905) (lf 7453250292487068925960) (lf 141302345375905) (lf 141302345375905)) (node (lf 3178821) (lf 130854233047150) (lf 3178821) (lf 3178821))) (node (node (lf 88521290481808) (lf 136347495383080) (lf 88521290481808) (lf 88521290481808)) (node (lf 57729259986953) (lf 1117018059967332428) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040878283) (lf 7674584201973245181964) (lf 16040878283) (lf 16040878283)) (node (lf 3506553) (lf 7453277332776530870314) (lf 3506553) (lf 3506553)))) (node (node (node (lf 2483200005) (lf 4295442443) (lf 909835983359918150) (lf 2483200005)) (node (lf 59926672416805) (lf 1035927976698888244) (lf 59926672416805) (lf 59926672416805)) (node (lf 6107586579) (lf 134700509888538) (lf 6107586579) (lf 6107586579)) (node (lf 140754200461496) (lf 7453367392674450538516) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 1187975) (lf 1117015862219309152) (lf 1187975) (lf 1187975)) (node (lf 11437260579116744491030) (lf 900819986133090358) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 999920078253867162) (lf 5460866824533992112136) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3440925) (lf 765696604954247194) (lf 3440925) (lf 3440925))) (node (node (lf 1253401) (lf 1116976278525280280) (lf 1253401) (lf 1253401)) (node (lf 1613893) (lf 116553870311488) (lf 1613893) (lf 1613893)) (node (lf 1859779) (lf 7305793433487435923464) (lf 1859779) (lf 1859779)) (node (lf 3342673) (lf 130852622024808) (lf 3342673) (lf 3342673))) (node (node (lf 11476983971) (lf 123151745384488) (lf 11476983971) (lf 11476983971)) (node (lf 936859236700815496) (lf 8486529217773582450784) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1958119) (lf 909828289194442764) (lf 1958119) (lf 1958119)) (node (lf 3539327) (lf 999892582073565226) (lf 3539327) (lf 3539327)))) (node (node (node (lf 319495) (lf 126450682773515) (lf 130849266532440) (lf 319495)) (node (lf 792728653582860428) (lf 125351036977204) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 102762974726246480931749908) (lf 1103475378200330276) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 210014103650366) (lf 84668301131798) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 3288473613) (lf 1026904284635398168) (lf 3288473613) (lf 3288473613)) (node (lf 12416630936) (lf 8412697182392592056374) (lf 12416630936) (lf 12416630936)) (node (lf 15101305045) (lf 666607517547266056) (lf 15101305045) (lf 15101305045)) (node (lf 3260715) (lf 7674755346455666966554) (lf 3260715) (lf 3260715))) (node (node (lf 1269787) (lf 94563100622888) (lf 1269787) (lf 1269787)) (node (lf 954873085387358340) (lf 1117015860944044096) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1892455) (lf 666609712141336588) (lf 1892455) (lf 1892455)) (node (lf 3162463) (lf 909817291662245924) (lf 3162463) (lf 3162463))) (node (node (lf 125905692565637) (lf 1117018059967332392) (lf 125905692565637) (lf 125905692565637)) (node (lf 42336231399437) (lf 1103496267042521096) (lf 42336231399437) (lf 42336231399437)) (node (lf 958515) (lf 76972793987084) (lf 958515) (lf 958515)) (node (lf 100059182333963) (lf 999895880608448560) (lf 100059182333963) (lf 100059182333963))))) (node (node (node (node (lf 286731) (lf 9060220980) (lf 936859785516154954) (lf 286731)) (node (lf 8486322024707295297670) (lf 1026915279751872556) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449862223) (lf 1103472078591655956) (lf 7449862223) (lf 7449862223)) (node (lf 991349) (lf 87970863185940) (lf 991349) (lf 991349))) (node (node (lf 900803497552822404) (lf 136348770959424) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12819226795) (lf 1117009263874179124) (lf 12819226795) (lf 12819226795)) (node (lf 66526426865737) (lf 1103486373719425066) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326217) (lf 909831583300042774) (lf 3326217) (lf 3326217))) (node (node (lf 10403094675) (lf 819738700165857304) (lf 10403094675) (lf 10403094675)) (node (lf 34638576148511) (lf 1026930672914726970) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332555800657) (lf 87970057879560) (lf 53332555800657) (lf 53332555800657)) (node (lf 3440955) (lf 101166882226224) (lf 3440955) (lf 3440955))) (node (node (lf 4228112407) (lf 954863182198259752) (lf 4228112407) (lf 4228112407)) (node (lf 15503843527) (lf 9150620998433449492552) (lf 15503843527) (lf 15503843527)) (node (lf 66527500755045) (lf 6051225687487578062860) (lf 66527500755045) (lf 66527500755045)) (node (lf 3309935) (lf 7305766428382346068006) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1597579) (lf 136348770959412) (lf 936853183077679166) (lf 1597579)) (node (lf 10994520702000933650442) (lf 8486511174787770613804) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12396644407632502259728) (lf 134701985955862) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16712130743) (lf 882806691967041556) (lf 16712130743) (lf 16712130743))) (node (node (lf 79174300680324) (lf 1008922873824018516) (lf 79174300680324) (lf 79174300680324)) (node (lf 3557187603) (lf 1008906378532044854) (lf 3557187603) (lf 3557187603)) (node (lf 12765570287955625000986) (lf 134702925807678) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3293463) (lf 122052770775062) (lf 3293463) (lf 3293463))) (node (node (lf 117108257235077) (lf 954846689523925016) (lf 117108257235077) (lf 117108257235077)) (node (lf 5033730115) (lf 1035951066443415610) (lf 5033730115) (lf 5033730115)) (node (lf 1153045214564843680) (lf 7453277314084833198088) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3211591) (lf 104464342908990) (lf 3211591) (lf 3211591))) (node (node (lf 1008894837821472912) (lf 119852807749672) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 57730333745221) (lf 8412724220483030745172) (lf 57730333745221) (lf 57730333745221)) (node (lf 15973761226) (lf 7453232280287582666764) (lf 15973761226) (lf 15973761226)) (node (lf 3375485) (lf 891813892698193962) (lf 3375485) (lf 3375485)))) (node (node (node (lf 10000343173) (lf 5100748807) (lf 108858631192646) (lf 10000343173)) (node (lf 11068532857727317475340) (lf 5100748852) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14295916691) (lf 12349341813) (lf 14295916691) (lf 14295916691)) (node (lf 2105565) (lf 891794095985967124) (lf 2105565) (lf 2105565))) (node (node (lf 1302667) (lf 1117018059967332363) (lf 1302667) (lf 1302667)) (node (lf 11437512784544503480342) (lf 8486403093894271664182) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510321755) (lf 7453115184498247565320) (lf 6510321755) (lf 6510321755)) (node (lf 3195173) (lf 909828290133966874) (lf 3195173) (lf 3195173))) (node (node (lf 48929945329673) (lf 8486457120597125791768) (lf 48929945329673) (lf 48929945329673)) (node (lf 55531042054213) (lf 126450682921024) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731139018789) (lf 7674737322161552801800) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473749) (lf 747687705076613156) (lf 3473749) (lf 3473749))) (node (node (lf 15235113123) (lf 981901273039798312) (lf 15235113123) (lf 15235113123)) (node (lf 114362699776136) (lf 1103458883646619656) (lf 114362699776136) (lf 114362699776136)) (node (lf 16040911023) (lf 7453340366678639755276) (lf 16040911023) (lf 16040911023)) (node (lf 83572212269080) (lf 891813893100847152) (lf 83572212269080) (lf 83572212269080)))) (node (node (node (lf 1630343) (lf 109960223064128) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 954873077803057204) (lf 1433647) (lf 1433647)) (node (lf 1098999269653364932) (lf 1103489671851704356) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3187075) (lf 111061412429846) (lf 3187075) (lf 3187075))) (node (node (lf 5436219409) (lf 8412490000317058220056) (lf 5436219409) (lf 5436219409)) (node (lf 136351858475160) (lf 9150593966940080570422) (lf 136351858475160) (lf 136351858475160)) (node (lf 6510338139) (lf 101164196741128) (lf 6510338139) (lf 6510338139)) (node (lf 3178801) (lf 8781559990880253329434) (lf 3178801) (lf 3178801))) (node (node (lf 86871821664394) (lf 1035922479140667432) (lf 86871821664394) (lf 86871821664394)) (node (lf 1026937276696404100) (lf 954873077803089992) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 57731273252903) (lf 6124985642184786214924) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342687) (lf 828755801064947750) (lf 3342687) (lf 3342687))) (node (node (lf 125355399856260) (lf 900814488306352172) (lf 125355399856260) (lf 125355399856260)) (node (lf 59928820162573) (lf 1103512759717183496) (lf 59928820162573) (lf 59928820162573)) (node (lf 811091) (lf 101165002047508) (lf 811091) (lf 811091)) (node (lf 123154362794024) (lf 936853188446388286) (lf 123154362794024) (lf 123154362794024))))) (node (node (node (node (lf 548899) (lf 116557292929076) (lf 122058139484248) (lf 548899)) (node (lf 26940786663433) (lf 8412616112101741101100) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040730831) (lf 134702523645972) (lf 16040730831) (lf 16040730831)) (node (lf 2040053) (lf 828753600833699860) (lf 2040053) (lf 2040053))) (node (node (lf 352267) (lf 1035937874518523976) (lf 352267) (lf 352267)) (node (lf 16040583343) (lf 1117012562409111604) (lf 16040583343) (lf 16040583343)) (node (lf 53332287234073) (lf 1103489672657010736) (lf 53332287234073) (lf 53332287234073)) (node (lf 3293453) (lf 909835981346619414) (lf 3293453) (lf 3293453))) (node (node (lf 14161240211) (lf 9150404799263056248856) (lf 14161240211) (lf 14161240211)) (node (lf 105015575691422) (lf 123151745384506) (lf 105015575691422) (lf 105015575691422)) (node (lf 1585320401457315920) (lf 7453223270889304653832) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3309887) (lf 104465953980478) (lf 3309887) (lf 3309887))) (node (node (lf 12819112095) (lf 1116992771199516712) (lf 12819112095) (lf 12819112095)) (node (lf 48933166964805) (lf 1117009263874179148) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500754985) (lf 693631314334793740) (lf 66527500754985) (lf 66527500754985)) (node (lf 3391859) (lf 891803991590617126) (lf 3391859) (lf 3391859)))) (node (node (node (lf 7158066364012550996100) (lf 100064886734902) (lf 8191246189211708604484) (lf 7158066364012550996100)) (node (lf 783720904639398026) (lf 100059450884148) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 15101206729) (lf 16442392598) (lf 15101206729) (lf 15101206729)) (node (lf 2039929) (lf 101165002588180) (lf 2039929) (lf 2039929))) (node (node (lf 253969) (lf 1008926172627337306) (lf 253969) (lf 253969)) (node (lf 12282388627) (lf 900819985864589366) (lf 12282388627) (lf 12282388627)) (node (lf 122610379350171) (lf 134703328460868) (lf 122610379350171) (lf 122610379350171)) (node (lf 3490073) (lf 909815095994433562) (lf 3490073) (lf 3490073))) (node (node (lf 116558232961156) (lf 1116976278525181976) (lf 116558232961156) (lf 116558232961156)) (node (lf 14161584323) (lf 1117019159478976570) (lf 14161584323) (lf 14161584323)) (node (lf 6778806339) (lf 891813890416492552) (lf 6778806339) (lf 6778806339)) (node (lf 3342663) (lf 909835987118014534) (lf 3342663) (lf 3342663))) (node (node (lf 2885984291) (lf 136347495432232) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852041) (lf 9150611997831264501844) (lf 48933703852041) (lf 48933703852041)) (node (lf 130857051963562) (lf 7674611223571009454092) (lf 130857051963562) (lf 130857051963562)) (node (lf 3473789) (lf 855777393594843178) (lf 3473789) (lf 3473789)))) (node (node (node (lf 11074117765) (lf 116553870163979) (lf 999910174259609674) (lf 11074117765)) (node (lf 97318390292621) (lf 125351036928052) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569923) (lf 134703329050692) (lf 14698569923) (lf 14698569923)) (node (lf 1810621) (lf 936830092259754004) (lf 1810621) (lf 1810621))) (node (node (lf 1433735) (lf 774702701744554008) (lf 1433735) (lf 1433735)) (node (lf 135802102669479) (lf 1026920777310109750) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321749) (lf 5682263782215928414216) (lf 6510321749) (lf 6510321749)) (node (lf 3227943) (lf 101165405372442) (lf 3227943) (lf 3227943))) (node (node (lf 88520954912905) (lf 8486511163792654336024) (lf 88520954912905) (lf 88520954912905)) (node (lf 117111478853827) (lf 1026937269984591936) (lf 117111478853827) (lf 117111478853827)) (node (lf 107598678058756990325784612) (lf 909801897425715208) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3211609) (lf 7453277329477995986980) (lf 3211609) (lf 3211609))) (node (node (lf 29140078370853) (lf 1117009263874179112) (lf 29140078370853) (lf 29140078370853)) (node (lf 12175202411205714526218) (lf 1103472077786349576) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16040730801) (lf 7453376395475658784780) (lf 16040730801) (lf 16040730801)) (node (lf 954846692946640920) (lf 7453340386469849055280) (lf 954846692946640920) (lf 954846692946640920)))) (node (node (node (lf 40134926082057) (lf 9328754752) (lf 40134926082057) (lf 40134926082057)) (node (lf 7449485359) (lf 1035937872303685684) (lf 7449485359) (lf 7449485359)) (node (lf 1098999269653250196) (lf 134701180977188) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3260675) (lf 90165859352598) (lf 3260675) (lf 3260675))) (node (node (lf 14026940557) (lf 83567179104280) (lf 14026940557) (lf 14026940557)) (node (lf 1414164371814629418) (lf 109955995140154) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6376087631) (lf 74772696449032) (lf 6376087631) (lf 6376087631)) (node (lf 3375413) (lf 84669375381530) (lf 3375413) (lf 3375413))) (node (node (lf 981871590588432522) (lf 4295393320) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12027628456416746422278) (lf 1035937872303718472) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 131407143526567) (lf 7010429357724455305228) (lf 131407143526567) (lf 131407143526567)) (node (lf 3514795) (lf 7010555472807673069606) (lf 3514795) (lf 3514795))) (node (node (lf 56628540153895) (lf 1116987273641361452) (lf 56628540153895) (lf 56628540153895)) (node (lf 100344827939107644646129676) (lf 1103472078054785036) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2023669) (lf 81370839957524) (lf 2023669) (lf 2023669)) (node (lf 126453166161960) (lf 1071961177267748926) (lf 126453166161960) (lf 126453166161960))))) (node (node (node (node (lf 1204357) (lf 123151745187851) (lf 7453367415764194721854) (lf 1204357)) (node (lf 57727649128485) (lf 1035922479140929580) (lf 57727649128485) (lf 57727649128485)) (node (lf 14966972615) (lf 1103492969312894996) (lf 14966972615) (lf 14966972615)) (node (lf 991351) (lf 7453250299084138692628) (lf 991351) (lf 991351))) (node (node (lf 1400971) (lf 116557561364556) (lf 1400971) (lf 1400971)) (node (lf 11215908654132681310224) (lf 1035953265466703924) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 12691900407449987481624) (lf 134702926594110) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3244303) (lf 111056580591638) (lf 3244303) (lf 3244303))) (node (node (lf 3556974613) (lf 954846689523875864) (lf 3556974613) (lf 3556974613)) (node (lf 105015575691422) (lf 1008922871206674490) (lf 105015575691422) (lf 105015575691422)) (node (lf 141302345490641) (lf 828753600028393480) (lf 141302345490641) (lf 141302345490641)) (node (lf 3440961) (lf 114361558630480) (lf 3440961) (lf 3440961))) (node (node (lf 14966841503) (lf 116553870164008) (lf 14966841503) (lf 14966841503)) (node (lf 57729796874311) (lf 1117012562409111628) (lf 57729796874311) (lf 57729796874311)) (node (lf 57731139051561) (lf 909815095054909452) (lf 57731139051561) (lf 57731139051561)) (node (lf 3408249) (lf 8191264187117543702566) (lf 3408249) (lf 3408249)))) (node (node (node (lf 4630585349) (lf 981884783385329718) (lf 999906875724726340) (lf 4630585349)) (node (lf 59926672416811) (lf 954863182198259764) (lf 59926672416811) (lf 59926672416811)) (node (lf 1008921229322158224) (lf 134702523695130) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1693419988130267224) (lf 7453340371076686266388) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 647199) (lf 1035951068658057312) (lf 647199) (lf 647199)) (node (lf 11363716796102272647188) (lf 1008906378532094006) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122610245066907) (lf 1103496271471706186) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277083) (lf 828753601236353050) (lf 3277083) (lf 3277083))) (node (node (lf 10256524826167014998022) (lf 8486403077401597247512) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 15235342531) (lf 1008916274136809536) (lf 15235342531) (lf 15235342531)) (node (lf 15369789603) (lf 101164197412872) (lf 15369789603) (lf 15369789603)) (node (lf 3457357) (lf 111061412544586) (lf 3457357) (lf 3457357))) (node (node (lf 11208532131) (lf 1026930672914726952) (lf 11208532131) (lf 11208532131)) (node (lf 110514274869385) (lf 9150593986731289870426) (lf 110514274869385) (lf 110514274869385)) (node (lf 1957999) (lf 792710507210866700) (lf 1957999) (lf 1957999)) (node (lf 3383707) (lf 7674755355251759988778) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221798021) (lf 123154631229498) (lf 114356189331536) (lf 13221798021)) (node (lf 97318390243469) (lf 5100798004) (lf 97318390243469) (lf 97318390243469)) (node (lf 51133264076821) (lf 134705073881182) (lf 51133264076821) (lf 51133264076821)) (node (lf 7449862207) (lf 1071938082557329428) (lf 7449862207) (lf 7449862207))) (node (node (lf 1695919) (lf 83567179005976) (lf 1695919) (lf 1695919)) (node (lf 1107986675685277862) (lf 8265096208204882935862) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 761941) (lf 7010429355525432049672) (lf 761941) (lf 761941)) (node (lf 3457321) (lf 855768597501820954) (lf 3457321) (lf 3457321))) (node (node (lf 87971199090824) (lf 819749693805658152) (lf 87971199090824) (lf 87971199090824)) (node (lf 117111478853765) (lf 1026940568519524416) (lf 117111478853765) (lf 117111478853765)) (node (lf 134155788370116) (lf 936823496263729160) (lf 134155788370116) (lf 134155788370116)) (node (lf 3391835) (lf 7453340379872779288612) (lf 3391835) (lf 3391835))) (node (node (lf 55528894341157) (lf 1026943867054456872) (lf 55528894341157) (lf 55528894341157)) (node (lf 981897982089117834) (lf 134702523547656) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15973613744) (lf 909804097522712588) (lf 15973613744) (lf 15973613744)) (node (lf 1035911486239457304) (lf 891809489148756016) (lf 1035911486239457304) (lf 1035911486239457304)))) (node (node (node (lf 79791760605869319544422404) (lf 116557561364544) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 4228243495) (lf 123151745384500) (lf 4228243495) (lf 4228243495)) (node (lf 14899888326) (lf 1103478676869480486) (lf 14899888326) (lf 14899888326)) (node (lf 3514795) (lf 93464394285078) (lf 3514795) (lf 3514795))) (node (node (lf 11879587985) (lf 981868287690702872) (lf 11879587985) (lf 11879587985)) (node (lf 1548460) (lf 123151745286202) (lf 1548460) (lf 1548460)) (node (lf 123710025195727) (lf 7453178234893030866952) (lf 123710025195727) (lf 123710025195727)) (node (lf 3506485) (lf 90170691616804) (lf 3506485) (lf 3506485))) (node (node (lf 156136825372692) (lf 123151745187880) (lf 156136825372692) (lf 156136825372692)) (node (lf 12027736546106338197510) (lf 9150539933640156676168) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407143297191) (lf 7674512144379207122956) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457381) (lf 882806693175001126) (lf 3457381) (lf 3457381))) (node (node (lf 88859811120685952419553286) (lf 94563100737580) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436465223) (lf 1103489670241091596) (lf 5436465223) (lf 5436465223)) (node (lf 2023651) (lf 7010456383720266088468) (lf 2023651) (lf 2023651)) (node (lf 94561892663307) (lf 107764488273988) (lf 94561892663307) (lf 94561892663307)))))))
set_option maxRecDepth 524288 in
private def p36352 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1db437451e9838209a239bc7190e6d1b4e36980c2a3cf07040f451e58d3a030a8f1c28b0bb547868e38328a2b306fc8ac51df82b20bc28eed18f0d29476e086813c84530bd4114511b80da446a8a0c19b2281476604b8228a377183c8dd51d785360ca28eac3070645474e0c8818f22160be48e8c7c10e1b1ecc38651cf8f1a1b9a34cc7470e321a628e6c1990359472e07a825f0549472604d80f504be44d28e3c7a10e3d4716183918a8cf31db433c51c3850e081a8e0c63b237f192c3cf87b30f611b7e3c986de8c7b183c221849309a218f288dc287223546f686b8512a377187c31d51b9845644de89b86e48ebf1ecc3af51b78f661c348d251b58c4618ec1648219064546ce8b486e4a3630a6487dc5bf0bb91c2e87d870a8f431e8c3d046a38d46030a8d7c4370a611d2e3d9874aa35b185415582bca2fb06e48be9126a3570aac15d51a983360c828d3c58f20fd4696158831105f1468e07991228f7b1efc3de910aa343183c15582f90e161efc3ce863aa33f105c070519d884614228cdc0f10cf546660df81e8a31718548c5519782ba464283cc15d20f1462e155918aa32b08ac8a2c0c3228a1b8a370c7ab0dc1464e3cd86d6a32303e40d3518f8f361a228c1c067042e460a8c6c065027d45960329164a3170aec33f82f8a3131efc385518781ba0c828c2c6150576442431d516f8dc645bc14e50bf809e42fa8c1c03b00f11a4e3d68692a3031bbc14e50838bea192c8418794a1df43bc332517f8c1e43bc88546838d061ef43325175812e019c0dc917522fb08ac36a91618f5a1b8a8aec06722e91b4e34d87ab0d2119ee04d915c8cdf1b4c36d866f0cf61a1439a91608e631a7c061467581861a6c34f866f0cea1a143989161a2c201f28bdc79b0e6145e636d876d0e6945de37a829ca2eb06e40fd517386620dfa8b8c079000a04f28b7c7ad0de145b6050916b882203828b3d167018545a63cd86aaa2cf1a8485d813ca2cb030c34f91638cea1aac0a246f58cf61bd28b0c00906f1448e04d9122a2bf1eac353515d809a02b289dc0652275456e0a38088a24b030c8928684a2b30a4c03682d5040d455e3c686bea2ab0ef41b45153851e0c728a8c293063944b689686d2a29f062409e514d85260b7a8a5c66f0d4e04fa8a4c7ab0da5451e03580888d771eb435d472d8f561cb28a2c7ad0d39450e0cb914185120c7289fc0c9054944f60cb831ca277043489cc0c30d3e44de33a86ab027d44d602b80aca2671ab43c686d8a26304f403c912f8d4e44b63d586848d4b1eb4352512b8cf61b6a894c04d011107ce36d80c30cf61a8a0f5c1eb004207ca0b9c09d02e5449e0dc81f88ddf030c37791258f561a6a891c0550159448614485dca23f03240658320a23b01b4149911b837e081a047c06b011d44660368293037e082288bc0c901960c7288ac61f0cc641d431c5113804600d40f4509180a64242877c7bd0d061ebe3d7864aa0f303e40444177813a05da384c61f20f10c6e20f852886330c6c06d83188d031a04384467fa1de1c2a0e4c1c90396182a31ec4650ea218f433f87a6a223136c289510f8c42165431c510d82d605fa885c61f0cc9438e871870aa2131e7c37cc7b30df119f63d0867d0e3e0c8a883c1010359441621285e0a1e7192c28a90f30f61440e3908324a20318d4320c6170cd2190287fc1c3006d43f63138664a1f71a0c38d8324a1f30c9416590f78e361c0e3df8702a1eb1d2c879c7b30ee11bee37d83250cfa1c7a878c7bd21df1efc37b50ed857a071632581c50df543ae307863c8f331e642fa50e98d8e1d363d1874c8ebb1d743df86c28d6f19fc35b41ed80b607b2873c7630eee1c42872c7bf0eb9438e3df879ca1c303fc15250df8c2e190286ec6c721b71e8c37d50d98a22435e3d087a30ee5157e30c855ea1ab189c18482c8a1a7007c0198366a1a3070412c8236a19f01ac07d8088a19b0444098509986764262865d0cb1aba0e7c6a846478cd6191a865d0c31abe0e8c6a750c9826200c40f750c78192033428450c58c5a1912861c3b5073a354a860c06f0c620e4285fc06b01f2055c04540018012001400083ff073a0ddc09f90bd8e6642ee3c686aca173066428450b781a6036401b50b58c22156c859c64b0efa07163d187b48387070c0e2860a88ff18c423f806f08320e42858c62d0c8142be2ed85e3051642b621180e0a15717fc3028480a15318ac32250a789de1452852c0f900d6057404447678f561d9a851c0c7036303540d641ab836203240d550a18c2e191a84fc0db0359427603580fb0119426e215872d0f561d0a84cc0a108320f7a242c4850c0211fa293c5270a4a196228fc51f0a36196284bc199034d4256240847f0c62424a844c0a1066a4222849c41300de0ef41998390a12301ac07e83c30119423e0cc8521082a1422846c06b08260f041c8508b80d603f41e1808aa11310441ef50878c960c8c3d887b30e39421631184990c79420e3df87aea103071c11b507f8c1e18ec2aa879f0ef71ecc3bd46ed8c961bb43c987b6a0fb15fc834507b899e12ba218c4310872038283cc63b20ef198c83ac79d20e71efc3de4171822e05c2838c6050c0216242c18295040d41be30785a1092a18fa836c60f0c4618f2227c44d089e00da835c2b106060bda834c1c7051a083a31cc60f0c71) (ReplayFast.packedGroup 6 0xbd40c5827b062947ee0339228a29f0434032914ea3eb03c40269146a3e701648fd51c380da470a8d5c6152355465e0cb91968c8f185c32350a98c2e42a2866c05b2199434604f90d087bf02841ef40b3813602ca2b0c6190ac141f6036907c840f01b4103420f80da083a105c06d041508260368208841b01b41064237813e08da840c09f210111c630d8470872301bc1c8408b80d6022a048c06b012102be04d80ae815b026c05640b1813602c22b2c6190ac9158e30c856288ef186c23b44738c3611ca237c61b08dd11d630d8474811b01ac04646458c2e1912321c6170c8505c604e817082df02740b74175813a05d2315c62b0c814276028909ca0d301b483451ef82f2387a8edcce302f2333a8c1cdaf22c705e470c50798a8e00da6d2c0eb23051b8e6cf81791c15030e11e823b1b49022606180891f223f5c76d8fb50d563caa33dc0f10cf51aae3558dcf0dc63d7c02886f1a14a3fb2371c273012a06e411e822b0dc61eb437880e704220a72355c06b009a41e47f6408981123b247bc8fa71d0202540c582f5021a019c13f81b9058a49aa044c275224602243558ec51cfa062c08682c523723d44785805122c546e603381b5042247d2355c6ab1d0e47cc73746ab8dae3adc0dc809704ea0bd411786e50f361aac74a8147224f0b9c78e46d7858a06e404b806704ea45f46ca823d04561b943cd86d7224e084489ad13500a23af28bec2c5031e06e404b806704ea0bd4936408980d63b046d781791e0a386407c804f02ae0222891c6a7224601347859163a14a3ec2891d1232295456e02680f100d6456a8a5ceb7226f013489ac06b20f23b3a891c1b9012e09d417a822f0dca1e6c355804d01e201ac8ad8e951d0e48fc7374e958316019c16291da8d4f1a9c76046e780ca44da353c04d01e201ac8ad8e7b021a01940c58f7105ea03c413a91370d4d030e8b180c31f223f5c76d8fb51a823a3c37386e9829a409a373c10d031206e404a827300ce1afc71f8f2b01e6448c11c91b88d7f04340c486ad81d6019c8a59182827f025435f40c3a2c6030c7bc8f711a463b0473d82f503160434782806304ea03cc35386e50f361aac09f46a7812e026c117822d036e08e489a8f4c8d3b496c0c580eb00c60bd404b827523b61a9c35686ab0f561e343cd86850d3a1b9c38a822d053647ba34ec063012e45c43b686e9245608ba344c4f722c9030e8b1806704fe45f492b82c51cca3a046798e7d012a062c10b82f5037208bc37286e30f361eb434486d70d3a07ec2b380c31d4239bc07580f30332069c0a38159230637ca061c0eb018649042058e9d1d2e424c74a803f00fa0ecc751526380aa04c28bec27f00ce45f467f8ec91d8a39940758217012e06e40c7912722623adc36b81490f36380437291a3047208aa8bec27f00ce02540c5917d05ea06e411786e50f361aac36b912724b2498c74091db028e0b9a931c18b00ce49a28bec18b04fe498c7d35163a4ca458c8be8f791ee2348c7608e7b1b5e09d404b82f50316043411e822d0dca1e6c3558063027f04fc92dc14d1f3945f6162925b1cc9458e932917d24ca02540c592671ef23dc46918e7b1b5e09d417a8063021a08f48b1822ca4cf062c04a806704fe499c7d38e8105ea06e4936c10d24d708bc8b1d1630dc9499e13f80670316025493382f5037208bc372879b0d561b5c8939269842e33cc0868144a4cf09fc0c592639cfa349c10b9262a4cb3e447eb8edb1f6a35046e78273012a06e410b80eb047a45bc115517d9d8233fc7648d951d8a019c13f8217012608f48be46bf82da1afc117526381d64986898925f829a3f0292ec509239f114426546bfa39e1afa92dc09504fe0b147408cf31cfa362410b80eb05ea06e411e916f045d1c5e3b68716a4b33f4410b8d38a4af3e0c1628e86a4ab063c8985239813648e236dc051219d1ae63d586b88cf3006433c86daa4a700cc1b65251813a067491a524f8782120a926c2870549492e01a836ca49306fc0f752478712120a350c0c30d421e343b584faa28b104c243508ba28a08ba841c053211512ae03580510119129e25584a72105491607981a6a4870664240524181de1004061523f809a429291ec6a1018548ee02890a48cf708e433d51f382ba0b9a4c4d1f3131148e602680aea46f040c20980e0a46b040c919c41501c11b4e36980aaa463025c8b252018e5a1a1234dc0c324021a6a917c297063948b619883d8a457001c03c522984f2449a913c72f0e771eb439d5225813e0a14070522381fe069a910c06301861a6c3d5868500fa001c0f9521f8546038290ec743085d486e036828701c1486621285e2a423062c04a9210a42f033406f82a4a42b1f043305213858a44c2908c10d241f0b148b2520d85860c82905c0390155482614385e0a40f463c372467581d6101433a520387fa018c1989202a40b018c901c3a106f11a7e34f80c2a4031eac3a1842ca3ff018c1d0837c8d3f1a7c8c7807ca3fb032406d82a4a3f7032406780aea3f3463c3a2467584460e9c0318674a3ef1a6c06141f383e607ea3cbc7b30f2e17d28fac1f90db61db43578144a3e70c1c4c351f180c6084c01e8078a3df0bd418a46f3a31e1bca8a5d14b0d0947b6031803f076601ea898c06322e21db436d81f90026001c898517180c61a343579170a3d7)) (q (ReplayFast.packedGroup 6 0x49840fc512984561b948c981f905860b9c69c4d17811244a40738d171b3e49a4667526b865a0de2934c0e7232e371a68bd12901de02dc0718fd704e2345c6858f3d24d23bf4935915d0db242ec93e8e6ea4d73d042b7926aa4d306e4138823b04561b9478e916923ea056c70592691cdd345e0718fd7011249d468b805725024a0e11c80aca50302247eb9275016e06e4138822b0dca45a469c819723724a046714d17832e06e468b8ce3237234e268bc2711a2e08ec11586e522d202dc940c10b231a33ca93ac0e3247149a6085918ca2533f5c0dc8271225249a46cf8d0b047a08ac372919303f20b0c3719275224d49a60dc827124d2333c11e822b0dca45a4679927f831249f6086918ca4d345e4939923b24d149ee21b85e2a4d3371c11e81b904e249a293cc29724ef108407052738372030c8b7526984561b948b49268a253022489492731a1647d493ac15b1e3949ce0cb80f3034e055c0ac8d38a2533f5c0dc91291a1619ec8b7526b9e6e0f0425551299fae49ac0799271047208ec8948d16a4e306e48b7c27122dd49ae33d926aa4df42cc2ac526da3f644cc8a7526b9fae06e4138822b0dca45a491f92699c663a1c933c10b031246327ebcfd71e094996199836aa4c70154059526185860b9a922c1b7007a4816115920700f1458e373822a9faf3f5c6d79245240a45e48b152459b5e458c7c18daf248a3d340738159247639ec691803905ce0b0c92d9210a48b039c11e924184e206dc8b7d16f045548de325922d8e460c92902d2051a4548ae19c83370c15484603c920ba25e453a7ebc69d1a463f5c902c2231f413f5e7eb8f82a3ef100c21651d3852e0c7a7ebc69d1a4603ac04481971fae38648dcc15924893f5e7eb8e7aa34303cc8bec197034d3f5e01d810b031205247d3c0790d571a148af918c8d3b48fc7c142e18da21b92044c0890d3a0b843558ec91f4e36f47888fd7037205e4713827b05ea0b0c11786e5232607e48bc92591a5e05641098f5723be433631790cd05c545e607c86d782ae1b5602791468d571aac785869d01120b0c0dc827305c21b54372919303f208643558f408dab08ac36a823d1b291aae044869d0d563b1417086d71b6945d6080843e8daf3ed40c582c305b639f408686d71a4e085c16180e704e6062c08686d724c2349a8b9c6d92176051236bc273247646e47a846ab8d3a06e413982e101120b0c16d86ab1db63654732823d0dae08ac67f86e5042e45c68c991fa8d5706e413986d50dca45a48c981f9042e45c43558d40a2e3085c108818b22e21a9c6795171a47645f473a46d5845e08ac17a823d1b9d0b8634e808905c20b0c7eb8ec903163e9c17a827b037208bc37291690d4e3a02170c2e10d3a022436a8ec51a4e03ac10b82731f6a062c1618e7d2262051c0a48e1f24c60adc861c63505c51b5634e82e10112430c79586d5042e342a36ac1b904e60b0c8fd86d522c208bc17a8eb6a18706e413982c32186350410b91fb0daa44ac8b0868d045608e48d18e3f1b4a053c81350c38586430a894c0570159430e0dc82732186085c67f8cf305ea062c0869123845e432637290c5a2d20512861c1b904e647ec36a912b22c208bc11582f5047233fc73291a301d6063c8b881491c010b861708f110d3a022416191231d1e3ed476d90c3043240aa861d1fb0db242ec8ad914e85c3013404490a505b70b6c30182e0a16345e41bc469d81120b0c7608f911ee23de417a827b03161a746d7823d045a1b948b48e7b0d4f04340a2469d9f223dc47bc808905861a9c6918ec10d3a39ea353cf910d4e3de2344c1930d111b4e04986d283e7019c0f947bf8c46468233ac0990ce91eee0c491d28cdf01a4337447f88fe1202114c09704511ee604c922c8f6f09fc90847b3880e45ca3d8c61721891eb602d90c88f5703ec89447a380de48da3cdc3ff24091e66049920a8f2709e48ba4791876e430a03ec06300f901e6031807880ff018c03f407b80c601ea040c0630101155e30885568ab318442ac41f980ce07e2055c093015508ae04b822a82db02540b6437b80d20dea1bcc06906f10f5e04c83d686ef01a41bb437f80d20dfa1bec06906f907f603381fc8403019c10041fb80ce07ea0ffc06703fd05160328144828301940a0414380ca050a09ec06502790f5604c83d4857f185415f42bd8c2a0af2160c615058111a6309846888cf184c23344658c26119215dc615057508be04b822e87b302641ec463b8c1e18ea31fc60f0c7d118e3098462845b025c116455b8c22156a2a9c6110aa5155630885548f1f185c858478d8f461e62383c7a30e0d1ad63d186b48efb1e8c3be478b8f661ec2375c7b30dd51b163d986c48ce71e6c33946d18f361b423bbc7ab23ed1ce63d5878a8e4b1eac39c47238e4a1c8a389c7250e251c0639287008d971c9436547758eee1dd23b1c7770ec51d463bb87508e831ddc3a046c98eee1b223c2c7930f091cfe3c9873e8eff1e4c3bf45f58f7e17d238cc7190f211e2638c87888edf1c643b7475b8e321d6a3a3c7190e8d1cae38c872a8edb1db43c747878eda1e1a3b5c78d0ed51d663c687588ce31eb433847298f5a1ca2367c7ad0d9d192e3dd864a8f6b1ee432547b18f62192a3cac7b70c9519de3da864a8beb1e542fa40198cee0062339c673003119c63388018a453) (q (ReplayFast.packedGroup 6 0x3d9a6eac089190e3e447d0437584f2025c03386e522c2463c8c991e500f202048ae83fb007e00e41c983750ace37549398dd69f2309e40dc8f911d1e0bd411786e5231e47c403c8e75007242b27c8cf9104f244c416291351e554a668e48f5ea26b09e47c89131058a3fb408692a11ebe0b0c8e48dcf02f238fc0ac82e6a15b47246c44fa1990e02247d090ad226a33fa777c40f08023bbc2eb8ee6a26b44d475b51b981f645ba89ad1971d9d42b6856913519e634e48dc8d0b252f065c94a91daa373342c0c4828904f206e404b8067237244de89b91e4a373065c04d828907f603848c1c01b015d44d689a91b923063c7292cc53b0abd460e0519182a373465c8bc9298a34305e40d381571c6544d689a92391b8e460e371916f809e46828b1c2790372025c0339258a26b065c14491971d0e09e40dc8067031244d46e35137854a458411c822aa26b01ac04b809b2336038411c83fb23293e860448fa1215b03ec07f8d0a9f43321c7d08edb19fe3adc89b8d951cca0b140c790ad22f23802856c2790372042409e86a922c208ac12091349f43321c7d086f104f206e47e8cf2b05ea08bc37291691d2a39ba7d1c28b05491bc613c81b902f23e6c7d18e3f009e1bc27d1c27903720bd411786e522d23a548bc8df28cf71b9c33d822a9f43321c13c81b91f3609e40dc92391e093e7e035815b0f553e6e6a082f5045e1b948b48e9519e53e460c581891d1d3c166e78ec185ea08bc6c48e198dca36be8b48e94990f02247608fd11b5e386464345d98bb2196270cc1791e0a386407f8197034e05647c14f7181be10fa7a6c0ff1f45321e7608f9103163dc417a827b0d3a348c7e88daf01ca00e40318095190e022478280ff215a01e403d83931f423d347cf82a504720974116916123d6479434b83fb0f32109c7cd8fa38a4e10fa7cfc0ff1f22036c1458fa3035a3e741db8f9b0cbe14847cf50ad9e0a03fc7c8818b05ea09ec0728063012a1a143708777045a08e415280ff01b60a2c7d18403081e3e6c7cf90578a4206b27e8cfd101121a7469191c91e9a3e861108fa09fa30224760869d1a4647247a6803d1cf6062408692a31f420eec7ce469d9d821a74782917923051a7634e8f049f4f0a240cf92349ef3067c69742e1836e08ac17081e29e2315042da4ec9865a0dda061c5c901c1022604480c31fa13a0602f8366818702240618fb09c4f13743254dbd84e615b42e24d2f852e42b2356c53b0b69030e04480c31d9d02b682d840f20ad022604480ad1c4e3de47888ec91b7a465c69780e500723a040c486ad1f4e05347f14fdd85560bda713ce27015a02247ee8ec51b2a3adc0dc823d01ce465c67f821722dd3f7671380ad0112030c6da8f0b232e349c7ee925f1cf93f768cb8d27042e039c73e803900f23f5e342915f24fd389e7608fd71ee102b60449297015a3de46978e271e213e9e0868fa69eaf08e48b14e279d9203cc8dc8e811c4e052401d8fdd0426345c7ab52aba31a4aa685d80189fbb06240868fdd25471aac03f4fdda4c201647f183b11fb93f96209843e8d5b086c7f240ada52e02240568f711a4e1ab470f91b91e154a8635591f0a373065c8dc46ad9d8a042c73e818902921ab2726c2630cb11afe07b80ae815b4a8494b86bf1c9a03cc056528386660d9a894c03506d102b60568eb69c9b4a8494b92a92546051c9509297015a33fc75b912902b23af4726805725054a8e950929725464aa610b80c319fd4a9e32885e2a5470224056917d1d6d4a5e94b80892546465c78552a583f61b7439b837aa547030c91f8eb6a5433f5c7605297a3ea0574788527181de45ba92cc6a3225649c28d0c15b228d030e7eb8089015a08648d08f41042e06e4138929722f24964061815905ce08ac67982c3253f1b9494ec189021a431294bd2972537371c94cc1791c654a5e8cb91da818708f4061923b199d468610c8f4123420864809529582b2069a8d0d1a102ba1afa947c02703d1345e02b80ae8d7f085c10c8d5a815b3f5c0dc8d1701d602b435f92911b3d1afe0568d171fae022435f80cb02024a3c07581b925224a4e6c4814d1bb94a4611e916ea51f065c0758271251a1a1403c80810072376c1dc8ddea51b06e48a49271a41a07e235fc0ad1a2e03ac7eb81b904e2022435f917d028e05646e39205847a00e49024f5b8776377235fc0ad1a2e3f5c7ad81471c9a08f46be86bf1b1139360dc82710f2608ac2b386e5231e39327add17d011102b668b80eb1fae3d6c05692811c1649c411c9262a503053c79f40ad9eb6345c7eb91291dfa015c07582711cde06240868f3f250208e405680f71e7a04340c483b70d560202940c1b922c53d6e68b8fd701124a047ad528b838607c2944d18f00f94a16210927386660e427add1a11eb6015c930c0f3015d47de07583b723ed39360758da50102498472a83b7074a394c8498e4c9eb744a47ad912902b2384c35f8e74a4c303ac6d28079007e391a894c0eb04e208ec92251278c2e0baa68bcfd7037209c468b8147250a44a46cf823d04561b948c981f90586449a894c1472252039c6678dc7037209c491d80c304561b948c99260a253051c0dc827124e6333c11e9128a4e7051c07c9273250f01448a352859a2e4a148ad8d0aa2e345c437252859a2e0224940c0f3032e49a60a381a6a4c3) (ReplayFast.packedGroup 6 0x3a5e74b8149029e3a7a74bcdf3029a395274ace9d08023a8270fc21323f519ee06d81a6861f19ec6858089061e02d2371c1470da90c3e3718147061d1b8e75b915b0dc535660a3806b0f561b8a33dc69d016a051c04480ff0cf6387c8bc8cff034e09e40dc8097030e065c0cc8d4119e6356417a810d058a1a2409f4e1f9c3e338c6798e7b8296355a70fc1471bb703fc0d58437012119ee04480ff0d3a06e403380b5028e376c8bc8cff0cf635526edc0890d3a02d46ed8d39011202d434e8ddb1d9e022405a869d1bb638068ad929a9bb7051c6ed8d2319fd376e64380ff0372019c0a38d230cf719ec0d34dd5880244da33dc187032e06646a0867b1ab1348e07f923f0db6069c0d580db03320a94336826b0cae14a2643cd551dce394c807923f02f2376a19ec33f067a182a34ec0b50d3a348c92d8e7a8cf710041b9c09704f60bd4845430f81f61b5205ac089190e0c3c07180b9016a0dcc69380ed01ca3c2c7df8db506ea3b1433d91c91ea119ee70f803b013606d4109867b0512065c3d18fbb1f86373e1d3856f00fe44b40fd467b842606d47da8e7d084f0b1474a913303f10dce05a8f0b016a0c3c05d80b9190e02241b98db501d23efc33d842702ae42fc36d908307260f047a88fb91f763f0c0da856f065a42c40fd467b9f6248ec7a882151f85109e05a8ec5084e0dce05a923f1f6102d618780b70172038c64380890cf603b407280b51d6e3b9c6ca83731c020dd602a80ae86e73cac04d803b06e60a240cb87a3251a3b8c342807f074e3bb21b9cedb1cca0b1408491fb226604f205ac30f0cf6039405c80e3190e022405a8d9f06e60dd46e78fa11b8d0dd60dc8ec086e70dcc10d8dde86e735f41b98dcf032e0a2401d928d0d0a01fc7ad8dde86e706e417a822f0dca45a474a8f90816b0c3c33d80ed016e321c04480b51baa0dcc73a8f3d0512472c7378efd021a00f41ba4e7580aa49826eac213043639d48d1825f1ecd0dce05a830f0cf603b464381b9017202247e881b9234608e4130822b0dca45a48c991fb05860dcc3c992571fd91e4e0ac81ab224e149a1b9c793204902d6187867b190e022405a83730426086c6ea4e75a3923bf26eac2891ba90dce07680b706e6382c79e803b02160dd61448f4106ea4a8c737437581360ecc1d38f331e6e47cc3d1437381da0dcc2eb85b286e7065c1448e9d241a49b205ac67b190e0c3c05c8089016a084c94c81b905ea08bc37291691d2a472473a40b5861e19ec05a8c8686570b0c8b840b5817203b475e80b506ea042c01d832b1d1e02dc1b98059203e40ac1d992a286e7038c057432b8372019c17a822f0dca463c8b491930ce601fc74a915d06560e4c1b985671d2e38fe209839086eb38fc1ba8df29d7b06e481282f5045e1b948b487939d2a3a7233dc30f190e19ec67f80e3229636540748ee71d6e3b3c378d23b02ba024475e83c104823b8c776856f042a1e4a33dc30f01c6321c04486f11eae19ec7cd8d0b252e34e27cdd1b922f23c72743c44908dd19ee7ab867b1a72038c7d08d0a8cf702e405b8f9f03723a1c086867a9eaf3d5c8ed8f9b215a3c72866cd9f01d23cf2856cf9b032e038c8d08dc69f37465c3714f57816e02e4071927519c6042c14481b919e63d5c1524f05a2f234e2751d1b91a151bc6643830f01721bc26d7c64105e11bc60dc8fd10de23c140dc8daf1d453c160dc8ea3247e3c12751c1b91f35384e8d9822e9b5f371c8cd823904561b947f68daf1d0d0dd6162926c861f321c044830f06ea384c7d890ad05123a8c1098f51239636d40bc8ec49d473a8c856ce1f1e1603fc7d0c19725293a8e7628e7d007601e4342915f24cd384e1878fb1061e321c1ba80891c26084c7a88ea3219a3c2a751cf51239236d48f78ec49c273b147da818b04fe484c73e46e7836a47c489681f88d2f05e470f91791e15109e2138e1e86eb0c3c0448d271f623b148dc8e1f06ea109e0bc8db486eb01348528f0a861f321c0448fa1061e0dd42138d95226a00e403c8685037209e4370822b04720a2489f928c884f0dd414484270426472c75e442786ea0a2413c91cb1d7a47c42138685030e4a32213c28904f2025c03391f10d0a1ddc9468eef033e3baa1bac37503123a8c1ba8189030e0a2413c928d0d0a47c403c80391b120a248e58e7486eb09e40dc80670dce0dd4109821b2026109c07f8f40884f0a2404b82a5047208ac372916123d6463c8f2869707f6377c01c879900f6109c0bc83931e82065c0d381591c26307c729825d1e990dd637381b904f20dd4115823905120a94064928d062e1a14161807924da00e46c446e78dce1a1413c81b90dc208ac11c80f51ebf0a2415246e7851247c47af91f100f2001407a828904f206e48e582a5047208ac3738e749ebf086c6ead1cb1ecd0c3e7d08c870112375476d8f5f215a49cc3429135061d49ce6ca8039226a01e2922c521035d42b67d08dd5190e3b6c856913584363bb2856c27924263992187c2790372452437091fb061e08ba7afcf2b01ea09e48e48ebd248a08e40584f2b8426472475e4dd7876e01ec3478747085d37567d08c871baa086c10980891bae42b47af8fed1b9e3cac0bc8e3f219b05648ef90cd05cd42b6643827903720bd411786e522d23a547d08dd51d47086c7514f919b1205e46f94dd7a392)))) (q (q (ReplayFast.packedGroup 6 0x489e3c9826aa43f1e543bf8552a40b14e43055201803a00b40f748a38d5a228a759ce091d6547e672181791ba5382670481791b350b2e34082caa3b71c048ed46818d021ea28f9c2ab21d947c627784aea3bb00e403d91dd0f3147be31182b1060643e274ace950ced47964588462a3b71ea431d51af82f236828d4ce371da605e46e551a3851a071c10451a1876608842a789bea32f0a1c8b849c593a627141a689ba8497185437c878b04960b020e6c1cd039e182a8bec75f0ee2144a8bbc09704e21a8a8b8c1bf0411456e202833106fe489c1ec514b88120cc42b8837ea27f15c41be51398132101c3bb513784463e2a89ac27f03261cc2896c14d028543360cd816ea193189433150b181fe42b60cb80e0a11703fc841c19901c141e67ff83ad2029414e14282532057070411b502981f24a1a812c7bd0f39407e229847b067e182a7e8c3e507c235e27dfc2ef0c5a065c7df4fc39b0205346b34fbf835e19ac7dc4fbb8c5a3ee617386429f6b01bc2424ccf820203cc6bf42cf999e0df2163c2c70bda0b3a7d8c05b02693e862bf820e9f3f47e42164f9b8eea1ed27c8c0ed07fa3cf27b3c09f051e03827adc0ed076e01ea7abc3b108c212727a8c32f0ce21a1a7a0c71d06493cf603291389e6f017c01b4f33881a15ac1bc48c98832232218bc28f062d3cae86d871e9e170c4483690750cc90c8614483209ddb41cc3304ec58eea1f12760c4e70cb1234e273846e8273043c0b741338272007c09948b9852243423fac7f511a619a445c48c986760e421b7c2bf0be215621b2c36500460dba460c33506cd22e63fa878f11a522c63a887b4914b13bc2678512904f139422584708feb22943cf91bb104e1fd446448a5904e2324762860f0f162294460875f11723b0426f8ee31161229626d860f0f15226618382fa904f22643cf870d104d226677688990c3e2294460849521d53c1631a84869ddb22944608ec10c3e43ac24588b11dd70d746dac44908e5229676088a51dd63bb477e88b109ba36d277ec35d08ed3af607f8529033242ba6dacebd1b693bbe33691ae9ddb133445c87650d9636d2775c61f11323bac87543378c0a15842af805f066e0d9a775cec1091e22c4773c4e71dc7112423847f58b3a1fd2760cec109c22292387c70f1dc3436c8d64ecf8c6a0b72762c5b911493b0608d80950126060c75ec6c32312209a75bc53b0b5d3a9636487b49d4718d42404ea1a1ae43aa74ec35d0abd3a5e27784b09d2b1d342324e938c3e43aa747c7710ee61d2c3d084650bd643aa73dce7b057939f629f853d006d39ee2f690ea9cdf112c2624e6988a2131a413c095012e209a732c2a1243d36262688d889cc7471c1924e0b8252060a45cc0950132133427184e7117236244584e01a3121b0a433c7af0556462417e482790ce209c6f9c2ab05f9376e8df90ea9bab136c6dac095012606026cfc7610f4243aa6cac415087a03826c4c4430965356614791a89aab019c39a917b22561cc400781fa9a83026420487769a73026c07980e09a4f007c0f44d2380b202ba685c05b03dd33ce685818919e5342e6858e6303223b82685c18f0316064c7344cff8202415a679c18d03163a4a671c379199f480403e4c878332040491947b380ca1ecc85e81448f57457c34847938c3207ba378c03f01d6088c1d9807c8dc715042d7469d807e0e6c1bc920100f514be0128176897f12fc0b8452b8a5e193c2954697831e0b1409e468981d6085c13c81b924090dce22884e309fa1312195c10f061f06540b7413f81d201141f580aa816b45dc357408984764902039c0b500e639f4044925f1a4d02267858ec51f6248fc34b8db480e702d4044869d027e038c187807301da03941958d9f06ea0dca195c6890656051c3718dc72346015413081ab0272186c29346e3865638cc0a7901086573a5c94982790372468c11c826104560cac3c946899d3a0534829430f861e3adc18780b501121a247518d39027e038c37180b48d133564685430f8d120c3c7824689861e3b3c18780b51c0234e2187c13f0d3a0c3c0718cff247e365407486f11dcd0c3e187813f016e038c34e80b5028e0224344917919e645f40868d408d131a246f9817919c51a260a386891bb6476a344c0a3247e39ec3d5430f827e02d40a380890d120c3c09f869d199e0222187c13f016a051c0448689027e1a7405a8089061e34e48ad8d54861f321c07480b7028e1eac671810b061e065c6918d4184f206e46a082f5058a448a667cccf1e09355680780e91b8d333e05b80e304f206e48dc8cf31aaa04340748ccf23463e8411c8d4104560b148644ce399e648fc6c447ab99c648fc6be46899a16433403587aa861f038c934413f827e02d4344830e8dd3152483c457b8aea15ec30546899cde053479f4373a502382a09fc69d016a051c044813f244603fc06d819703323b6c7328eeb1dde09e40dc8067012e063c89b413f811203fc05a814722fa022405a869d061e375475e8187033204fc3748e8e827f06e40338373027e3a8420785d71d4904fe0dc827905ea08bc3729193012e0434162813f23f61a2410d905c9bab022405a869d01fe051c8be814701fe09e40dc8067012e488c06d818703323a548128dd520513a5613c81b900ce0bd41b9822f0dca45a474a810d058a051275ec0ff24d1) (ReplayFast.packedGroup 6 0x1bc06a802502de367267eccb3076632f2666c01b251d22be0de806f00d63544035806f072600a400d88af08b611841b38d46915f01ac037811b115e33f48c18ccc99fb01ac037852f02f233f2457c06f104e121427e930f115e125445952ff80de01b43188588a5e318c4243525b848a02aa81cc4fb0ede1ac27fcc701058134d669a8d3707623fe269ac3a5072e34d20dec1bd206b13ac7da50158c76353e88482bc9a770e8c1d78d468ee701bc035851b21961dcc1ce8d5e9a13342481a83bb207134261d883b3209d33961cd83a7074a410228dc3a50a351dce037806b2196358a28dc3a1074e417a0dec393037a1dcc6848d4f07420e6c1d28d3b19ca40fc28d903a9a7734246a783a5074206f43b9866d1a76496c80a5037837207ca69dc1bd0ee634246a783a51a760e9c7a24d3b8a4234ec80b4d4f9a1201bc2c581bd0ee634246a7806f0a4240dc79c515d84f2457281bcd0907761dcc0de8d4f0a4201bc79d46e784261b9a804c22720d5353e336839300de413480483b1206e339469d852c9a1f063c9094d098ee606f41c9806f00d6342468792ff1aa2353c1d492f11a8d4bfe687806b07264bfc6ae839525e2352a97fcd0f00d60e4c1ce83971a924bc633692f0a5eb40948dd52f199ca496e2988d3b82b24c72687c06f00d634dc69e839d1a7534263b98fb50a4201bc035925b1a1e0e8c6844d0f8a4201ac6875275848a46026a9cd53072e353292dc52100d634328c1c0c72305412622488d29d6b476c9334ce98052006c30d861906d53396014801b08da0d9a670c4d124b5207693a91ac8ee733843b9930f11864ca445f85951039338675a81bc90bb0c1c42e4cdb8bda0af240ec773261e230c985881d0c6a46ec42088bd8f3e17d637c92668b17162c1db83b9209d162e82483bb209506f60de806b00de162c67041bda6624c3c035806d19b633a43b981bd0bea230c675856f0b3622fc3e5d2f1117917d603587cb02bd06f60de85f50fb6126c46145f580d61f2c66c41bd80d6339a0ddc1bd037617d23e5c52119ce0e74672477380d6142c97f87cb19ce142c3b947cb8a164c3c06c80d500de125424488b3090a14244138773a5fe4c849878773092a1224459930b105618d426d88430a2a4bd4933477380d6145c3b987a10d6a05543e58d3d02b234323e5c7cb20de1f8299ac5390ac14cce30285ff090534c66988d24a65b09fc90953298c624c2a992c39301b2031c1d2843f20bd4bfe996932900de4ccc99283bb25fe3ce2992d30f00de4c9424a84970fc2056479d5333874a0e9c99693291e8a4bfe0ac92fea65b4cb4998c3a7074a3972997c6f905814cb6037858b9ca20eec72745878b1617fc2c3532980de4ca41dd932b874a402a994d007074e406275ac025003604da6ceceb502f23672993c6190cb14bc631892f0a647187c3305321a6460ee41db9321264b01bc827532388524c3c9918495114d4c8e990806b00de3542990c3a1073e0e740358d62a63f0c1c885531d804a006c098513b831244ea297c0d50a5d4c6e3cf92878df20aea67cd2870c7d3326664817919f14c6637d91aca1eb43d42344ce3802e001c67153178e521a1a98ac6850e5a0dda34ec32d0d394c4e0378482a6231bf415d46f38de60a72983c0d901aa01bc9838508a61f18b4320530d8c5a4c2e03793098892120a983c45109054c16981806b1a094c0e70381491cd945ce8b98200a603009400d8134a5ff035406381aea5fb0c2487e92fb86464be639187c69a63084469852f78df20af297ad0db0ee5344e10c8d12902f094c15247cd902e1f32979d24123593d5610b82131ea94bc6037806d25df14e42c452278caa489a976d14725d7008410340098d161ccc1d08377001201ea974c5ab0b5a160a973d08d0c6a0cf2337c66f03f543e60c4818b21f14b96196839706ed4b8e0da828103f54a2621592890e89022e02680f1011542de85b8390a5c310841c852df8a8216da96ec33507bd4b6e0e48206a5b312a40b646a783121a9a351c06503221a8a96bc4c121314b5613c8200a5a7063c0a252d181e20232967d2cf023e04a44a652cf9206048454547cd8fae04a43e648178242047c40b52cd80da082401680e0a5971e7c3bd85528ebb12bc3ae8180a56702a495952c98c4218e21fac5bd07e94b1e22492c58c6a182a961c04f011d0dbe3a787530efe1c041b752578bd617b492b52c188961484263832b104d4afe0cb8f66917314ec35688b90b5d4af629c855e918315842af805f11814aee29d82310b614ae62de80a907f31e5439f83f8a56f133c27784aca56b0d641b08036a56706148748466a4a7007c92952b186120c92957c05901653c46050809f1e21498630a9260a55b347c7bf839b1f014a8e29c92a18712162294dc60f092a136c6ed5299825220ba94bc02d040d3e6e7cd8512a52b18142b048a38b7a228a949c5bf0cc54a362e385dca50f1e7c37c91ac900b028404f8804a5030af493ac7010f5243aa402c5b90d5a2012450c4e109aa2282939c09b003a027c01681ef04d549b62aa86fd8efe1bf2933c2a905791fde31892468fe3232c3f8858f0fed232e2cb859d119549860e291aaa4bf1e7c37c91aa9147028404f85bb1145496e2218464a47f028404e84e5247d495e23282bd24831c043a9523f8896132a919c4eb095d)) (q (ReplayFast.packedGroup 6 0xd0c19a81baa81f122c9f64b9389be136c2708b92a81b13845cb540b89c22d1aa04c4370a51501e14c85dca80b0c2491b478383ba26da3c0c7810f061c043a893ff057d500e14c8264a593163c9645401882214a29d3c309274d4ffe2f98466a213442431c53fd89164ea29fdc1671cd14fe6208841d0bc14fde051826ca7eb163c31d53f38b7206f29f8c64b0f6a1c043a88790a7df4d9c23353ed82524ea29f5c6151bb54ea692b93a89d2b04a474a53e9878a014c1e653e7a2164f9691687c6a16742cc2aa531b85524c6a9f1c2970bc1207e6ea881ea7c318c430553dfa35a0af41548ab0a7bb16842ca89e4a7b74e9487553d98bd6199286bc51321ae18e29ebc0a108de0cd401b810f08e14f56307861115414f4e195852ca7a31f1c94953cf86064e3a9e6c029113521be014886ea7970c249c753c983360c7274dce9b06514f1e07e808ca78b046c8d653c38066008c09a53c185320ca29dfd1e121d54ef61788c6aa777189c1848662a77339942f053b782524ed233fc67f1fb947ce30a91f2a1c70c1c8dd90e31fb94ed68d6910923754ece0b58ed2a7630d0c19a855e839f073c0e08560a7174e2c3e153af88aa00da9d6c6050bfe11f29d5d0f10cc54ea687593698f3e1be43a59368a74f1bec9334cdb8f1619dc3cf90db19b618ea458c8b108cd4e96997879ea6fb11543055371a6e2119a3c8c7910be64df23c8c12908cd146e28d8790a747115408c53a180be07ba9cfd2671e560ca29cec0ef0d354e6e19491c70c7541e683c8d3c9b3f187c6cf463d824218f29ccc02303dd4e5e86b8518a72b39941365025a04a43aa9c9c30716694e46245938e917b22f4836538f9cc641b29c6c1e70ac538e67168e3d0cbe38e29c5c7a123754e2686d82bca70f309460c865f18514e163078613151d4e0e0ca81a6a7030654070537f8f161e7c8dd537d82520af240ac02910294dee244848b17194de609482c0a6ef4374160537582524dce2349371a4820b023dfc5950f7d4dbe0878136a6db0a442f0536ba3a2198a9b4c46526cf17cc15e53658c3e376a8dfd1bf0c7d4d8e0ca81aca6c30ba4654535f8912122c53c535d8916123448352b389be4aca3aec4d50eb94a260769288a573138495c4f0b8c4e3c2a6e7c21b1b9d06f62c781bc801303b4004535b88a23a8a89ac0ef053d019e03391348f6706443d9442784fe109a976c0ff035934be04d8d2ea4b7010c92d4d09850e4bb2672cce51a114b660c692d8a583139c96052c78c364b1a89fc40d227d42c614490b0a6b3133c74b527b8cda49ea114c27b04510f6620483d88f7310143dc47098c1e1c22853c4cf214d3e661fe8f989f2f06747cb47c9833a1f223edcee70fb53e8614a8fa0a6af0c2487e51d3833e474a67fc19919fd1e660728798a10b183c84248058b7a2012968c04d25a112fe0ce84bea6ab015435f5081851a42029a9c5710cdd4d4604a80971be54d3e211934d852203829a5c1df049d4d260df8206a68f13f42945345850e08329a1c031003e07ba671c1bf041507f667181fca683181c2c4533f8a76158299ec0eb0cdd4cee30482de86f70cb41bd533981ee02c2337cce30cdd4cde211819f0a114b560dc92d4a663016c09b51f9a3f23b7a8d7d1af1d714cb62738470a64b040c07f852aa19718cc29c85828a37146c86547918a36357c3c88d628b1729d40948b7c8a37146c2c553218c6a0b7a965c351069e26e2697c06b01e234ba91cd1330285460e0da827f03f144360789238a0eb112c263504d833a04e2822c0e908061b4a7f0c4d522193f7e2a280369f330cbc1f083d49f2f106c26085089e9b008c0984d0f8c62160a67ac1bf041d33c61438208915f389466e86db1c211fb68bd83768f2f16e42a941bd8c4214d4965863a80c314d42c7863b0f2e1e7a014c1bd115e018401483a5074e3aaa014c06b023633dc1ce839719ea33c40148fb500d6148467646d18d2a1b440f147e58cc241d487547d982363b9a3e4c4c102ed1dce2fd85f7090d06ee0f4856283631fb409487e480c322bc3b98f4d037a06c40a488af073600ec1d28109023601b403580611a1e057c3e490351f2e3b9c27e87d70fb2184c22184d108c61d2487284ad095e10141988189231a1aa435886710e6e0dfc31281bb1e0d343e6878f4c9f2f22bc1d383a520c53d3645781b1074e0e849924cc989b614623edc06f090a036406a87da80530e4c06c80d500de00a400d848506ce1f6e4138508836322bc3b981bd03621f6c687839301b2031c21f47db8296046c037806b02be12143ed84fd230614bc66447db8fb64c3c24a87e0999301ac66441b180d634344578773018e343c0d84e9b8eea1c8274cc6010c120b8a6a3c109231933360c8918c915f351c45781bd00de333474c8fdf07763f8274ccf4d1a8e06f44578e99029203ac08d839301aa01bc03680610b164c847cb83bb1f32411c1398da50d0a33fc74d90509f2f052407580d500de01b40308f97208a09cc6d2868519fe3a6c82653218052006c947d0892273209c1b34e9b832244e274cc06f1d320eec74d4f4d915e01bc6844d0f8a423ed2674c21704e6343a666cce900de046c1c980d9018e00a400d858b1a1210fc7a6836706d2149423886050ac209746664cfd831e4cb2674c39300de33a467e4d9d876632ca6a3c1bd2306) (q (ReplayFast.packedGroup 6 0x49742645563850a0a2c2d855618a764cd42e3955fa0a616c2aaec2ef1fe152c606494b0aa5314eca948560aab7017c2af4d278062349aaaccf9d1aae085c7f15557866a00daaaac33527f20f7aa9bd537161a123c58f5537891654daaa8d5511c19554e245891eaaa339c4aa7c1491a190d061a083dea91310842424acba912125456546fb8df60aea57ac66521fa2bd2aa6cd3d1fa6085c7c3554b8b7e16c29c2c615270955269838fb4aa8f0a4c1045545883e0e42aa1c2e305d155061838324aa7f523479591aaaa7b14eca94ceb70b6a0704a94553b87ba3ada6a8c3991aa12b2e5648acb09162b42a9cc597143154c62f195310bb90b2e30f82cb1d2554b64e189e308522732a85c6332a22182aa59d50b2965419e1838aa6931354b44c44f55a0ce34547aa8f4aaa6f1254584553596b60c1c5925533833e1212170c03d04260b82a97c63526f944562ca9114aa5316d42e58236aa230ad4a9754f980da035ca7c5067aa525442819d0672066197c8315531882e10faa97c2b7006d3f6e20a843e9a8b3f6c6a282171f2954b61848311133141de01487ea96f70a54104493b927624e424c8b7a9277124c245893a9f93187c83b4ef79f9240cc17a8ef6aa5719843338625166e0c1c5b647e58c3e1f92a43c4d9290d52ce58283111589521e214851897132e24a4394b3176554a610e82111a3d549e64384849fab34fc7ea82171f15549695a95238c6a115415b860aaa432cc459284891621547e2ca8978aa3b13ac9c5551b9d4612142298390aa334cdc86155178cce43245e284ef17954dae183936b05f5219e30a8866a9235244571551589162aaaa45d48b168a2d6c2448b66a917522c247848b167d2bd63128af4aa134eeca848662aa270c1c17b55119eea3d54695550f857248aaa86cafb06222aeaa85c3092a130c1c55a550796c613bc5b355058222044c3055503a9ee3dd410d8d2a868b114c1a2467fa3560c1c33f550185560aa455754ff8a0e131a45fc7ef0b2e22faa7ed25f2375530ea6193baa9f707dc86a54f981aa0c7416d44878a06121aa7bc2190446347aa7ac1f7146d4e2e9c59322a9e7110c26890f4a9e318c42c254ef879a4fa48a354ed83be41faa75c95309a6251aa74c2f105bd539e21b83cca9cb0c2419154df86a2537a87ad0f50f5d538e97c8662a9c30c249f293baa9bf0d3c5bc494d89322532a6ec2a908e2536e08d90eca6234c442aa54d98c62182c7efc5431fbd535e2f984aea04b187c81254d580be4a2aa69c38907895346a0e8ac4a99f03bc13b9180a99b163c2ce89e0a483490423354cb8ebe12baa64c9c709a62762126c29b0499531e2f5907aa98b4d5ca61d0f12839190e1728642a983189487754bf83b22362a5ec32529773cac15e54b98df21acaa5bc1f70ae50e061c08344a4ef01bc93b54b58902120c20f8508a5b70a5496d5077a0ee43aaa59c49716fd52c606e843ea95f114c1c18344a95b41cc94953658c1e4d92a55c4530c1543d687284ae8a2343d428854a9a56a157a322c2e50c89529e26c84d714f548563c59214a94b1e2c3e08666a94714e4a4b54a18c624a82a4fc295040d52761c483cca9370aa48765437892650daa4cc5390ac5525e1c48d0ea1b343648755495888641ea902c619240947c622191f097132e24a4354938916123c249893a971312342488b88a9232bbc2448ad0a91f0aa431182c8a917522c5aa548d85360c8a9afd35f14f22a742448a8ea6bf52349af849514dd5236539848f1511522e24a8b3aa9132b7c2478acaa90f25644a0848912a11f4e01487d2a4ab3a247c38d3d1fa638dc7f8827f058a05240759254a90b183c8df4f9181323e42a41c27f0dcd43b630a90eca9030a9ca3fc61f2501353e6a791baa6cf4d9c25752fba5f6198aa3ec1d7057551ee094946ea8f31e2ca3bc71d06514a1e12282c0a0ff46ec83f879f0be24a1a988c5ed262151d69d2863ea8e70c0433e547182363b8aa37c4db02fd25ae0ef81dd12d551b608f93a6a8d718cc2a2860aa85f1854a17546983be07744b8546789b613545df546580ee05528c3c0df230d518e26d84d515214e2630793889bb7183c6ed54618b3626a2a28d0db0efa0afca288558a8bf1394225846f104e517619a945b80ba0da29c4d3eb0cee17b49c4545988961394237545783a21582a2ac53f03ca1582a29c1d713bd51461a3811b08e9440e3649102a89f138426d8ba2a893136ca24544d8236209aa25c4e1169551262708ba0a88f136c2708a7ea88b1394225805f00b611d2a19c1df286519f633e863aa88716fc14c85e0a88316ec3c5496383be07744b1543f89a2137453e543d8eda1cd2a1dc12308c950e62cb89d8a3cb110c8f2543782464ea2a1ac6030c0e160aa19c1d713a550c63cf811f265d342607d8d088f0f1e1c39a542f8f6a1b240c2542d8042470a8d3c5350c42469a523c621148d50ae26d8b548dfb1bf416051e3a3c6178a902c6352409479630991e4a6374c6c836542982520b0426f81c58c260712a13c48f20d950969e085dca7eb18849fa542380ae02caa10c2990bbd507e14380fb0549507615482baa8373fe4325541981520612a0bd1bb05820af42a793fe837700d401181baa82b040c1525413886e176a882c2992209504620e80e08e831bb4127434381521ed43a083f68377) (ReplayFast.packedGroup 6 0x17dc24156498c32185c30d84372621591e30c85f70c2e186c2fd96492c962edc2cb85a12c8e120ab25c5f70c2e186c2fd85930b3a167c5dc924716fd592630c85f70c2e186c2fd89d313ae166c2c789bb248e2752b23c6190c362df41c48bb48873194c3268439034a14c2b22c38f09091bbe07786eeac8718cc17156418a8216c2b1fc1dd29f952de31494b6ac7b0c0c8358323044e500ab1dc4df21d91636af6858cac4f541401b55a3a09a1312894c0212251566eb138ee29ef7077483f4f4fab3600da453c4232b451a0618886230b2e229c34091ba9a6311441a048a783ee229a68dcf4f1a62346a7a7cf4f042e084c7ac4f4f9e9e08747bd4eaf831206347575639855a0af2692c21f04223492b1bc0eb044657c2b1ac06301d609c491e4d0b837e342aa76c61f0b7653b2b19c4492c6318d4241562f8c36139432c562d89de4c8ab15c4491d4558a677384e72c4f0174237562586220ac417b55738a8255cab09d6131b31588e0878113098d58862e386e2ac3f3fac2b78f7c83ff09fc0ff4ac396060c445615353881a4d4ab0ec24107ce259aa63c0e500f91986277907321ca531c330561b869a1e5a97cd2f92561586629481010a59585e30984df0f1530ee61d817917e95856011808cac2705e4758561193ce26140ef8970a4b7075c0ec8aa093d727ac52281d713f127ae0ee81d913d51b4602182450da2496a94bd29701c157f601e95fcac1f088c040560d807a01eab05c20d04120b5c0e456078a76581ab04c1c31a15581eab19234ac0b073411b560388364b72b00c33906d157fe29c9092abfb087403c55f9abf21a2aafdc21b0ade19baafcc759093957de198840506f157d601c807aabe7007caf9513585620be26c8c097012a3642377c2770dde44d2af9c03306d1543e01a80332a1d57c6138829eabdf01442af81eeabdb071c1468206abc34d2402880cb228d50f60278134a80303e40d75311978e2ed42458bcca5c715b497186dd0f12168a0f9c011002e07ca954d43d0b890b3616695e100ca4aa227fc4ff2802131283fd07f0bd24c428ccc12909be4ea250ec0eb0de601f24b3ca1d12cd287e1fe842c943b4c3c51085970b3a168450f8a1d142a0e243188539257a4cd41b091990b1119ae335878eabd7136c7cd55e982364cb2af3c4df024211a2af2c543071a1622af1c437079d578616482cd031e4632aefc41b07bd577630486030901576e08085deabb3115424155d78afe0f2aaeac60f09c24dfaae9c05f2aad574687384ae9a0303ac0778d00a67b09cc99e5145990e45128b5c195013a04048b54019865e012c00c55cf88f611e40e6469f80c61a7a3f1c09f0136099c3f155cd8322351aae5c40b25c9572635486a50255571e04f828d01c15716202833106ed570e0c88144ab8303dc20880af00460f7aadcc53b0b61443e887871ca0eb139483a547f81d601f28dec68b00f5428e38782f88beb442c2fa87c0a06b46f417147db855651fa06cc62d21461f2c81a80d90932122c012801b0c6a56e409887db0fad56e603588b385d20592415d0f12359036641595b90c6a210c9d380d9025222caadfd3572b7b4be4aa05035a06a56e498780d701aa18d4421831f06120ba47f855b98c5a223281ad0352b7156ee26c878aab731f2c30e90eb2b6f1e9c3ba9110ab6b0f442d751bd86024092887c70d1185233609492668fbb4fcc3ee48c385560be245fc49921d1229e15882c881b318b431a884305521f2c06c80d5279a3ed43ed88a70a12046c26c945906ba23342dc90ec910712548de910e90bb04dc0af47ef8c0e17fc16f47cb8fde1f2c98788c290830ac418182c88f971f2c45f8fb509d64bd442e88828f9721042ce87ca908301bc03685870b7e1c2418095b510820c2444155b580de01b431994910c0e0b8aad9c35d2579460e2bf8b7a8cf306d433c918280130ffc004513584ee44d2697c19f1a5d496e073925aaaf3138cabc53d58c2a4f52ad8c62f0cd6190a8dac60f236901863088060a2cf01948b35477875a00fc03d513b812a44ea943c05121fd092e94382498492092ca3b52878f1619dc38e90db250e0ca2a20c611288156be2698676ab5b04a48d655ab80ba0d9aad4c101233d532e0b594caab4f3f8486ed0dd2359398e731863aab4b0aac874c11f2501119626a8443024211948748fe0ab470a2c84554bba9765502ad0ce371a7a0524744559f89de43f2acec09d0142132a6a8cce51a9635446b154c5a6be522ca628acaab375444a9755999d46565e3048eceab2b0aac18386faab270e3c2e68d0eab23173c2ef558f8c02180c08c529da53a1af2ac6c53d06b6157a8f2c4d123c9562e1838a4cab13181c2ff82dc8afb15f430555878886119aac2c3071211560e0cf831caad30ccca8854918c661622565cacb29213db67b095691ed956061848a36aaff52c428454ab8c6a52aaabed47321854eae18393ab235555ee2e595630bc155e627e8e68a87f50fc54384d314f54c0e9818d04aaef0aacab55575a0e6179433255738b8e16c2ab8c5ed0cc955be11d8fdcaa7f089c7ee537d8c624df281fc3072a7d401681f9020a0033fa4800865f2009555e0509556aadb19442ee556b860e0be2ab4c65f1ed5559e26b8518a087031406882a4a07f40fc32f9042a3c347847495565aa224b1622892c48993))))) (q (q (q (ReplayFast.packedGroup 6 0x5aee02c965cad730e4c30c861b06ca32e41da8cb6ad6f0bc462856b5802a0dda7aecd151eba3e2c1098d3e9a2b5ad410d82151a295ad67a582211a3d5ace0d1852a8a4b14948ba5503834614b27ead5031fa956160ce84b702e5242eac2890a9e930c1c1848aae8993142426480e09a3b185cb054d1b822a05ba688cd1b1a3a3d2468850678612419ab58c97712c626ca68ecd1b043e088410a8d1cad5f16f412756ad8c2a4ae2b55d5630b96177250ac5b91429190e31786429d373a6c28956a980a60232b1dc8c106c951e625a9602a7ff04a49ff90eca7c311249f05357868e578a97cc0cf018a06b23f8d6890fe14b7e094963a8fe3027cab987f0a35f46bc706489f89be138444f4efd89ce3bf23fdc60f28f11fc63f887faa42b0bc416e48c7a5f24d5a3fdc8c7247e1fec06980cf0142027c2da8509215523561ae8e8691a30ef474348c78ff64c3c46388b509ae184c050809f2d12234496f84eb1e2216cc45588d50b7e16e43129214a5bf4b7cb4b85ff09014b7e30296968993034c06780a1013a13228b3c27b22cd1fee33587fa9a27081c2c247fb9a261fea3c4c0a1013e4b7a2d2c0390b4a531c3c4868ead4f136c91b54bb855652eab52c6510f1d5a8e32790de9e93086c11182211e915a868d586f90e3a19fc8e282f506455a7e26d94789a27027cb448d1311a15a768bd95c4a683180c9a0569b9ada153c6bc4d138b2655cc46a4d119a263442b4cc0e907ca10b2b4bc0a1013e16d2b4ac59d03ba4e969d291ba8b1b14e42c6569389c21e2ab48c4db09be2c7ab47c6491ef716747bd568d89aa137c58e4b2789aa136c593568b89b613545ae5689813e0284356538d86c64e32b43c26b01ea02bab42c30729c7538caa05683855e047415e568189b61e2ab3ec307221f443caa056778ca6193429856638902107c241557b832e17e42fb92ff2cc603841c7957b0ee5598e2fc85f705260a5c2c2557b9ef2160aaa1c1971d9d117e0df918280c310e4655845f2cee0184b2c92eca48f0e1424149698b7241fa030d67700c205744b481470872185c5f68c39193600ec08480eb00f61a148af924702814e562fb85fd0c2e42c490d954292d3117cb3b8061087217e42fb864d0c2e186c2fd839300524d7cb2c84830902107c4b4815d17da0edc1d88cc319720404b3190932b52177490d8584a5eb04240a04969823619540b180f925a259cc0468c6b003a014c6508461272a25a294cc3ff06f9117e2fb85fb090213ac22f84390c32185c30d967d25ea4a645db94fd16414a6621c80612cee068c0d2931308be17dc2fd84810906107c275967d0a424a64b4085f90c9a186cb1f88592af54a6603096770346069498985f70bf61204241841f0a4217e43269298a5eb186430b861b25ea2edc0ee89d6a5eb186430d968103ba2d5c97a830716415a0630d89ad25ea59fe183899eacfb04a422f558b8c46476ca0e445f8872185c22f94cb85d232aa22fd67700c24c4c0d281a3087217dc2fd84810a4213f42fb85fb090213ac30b861b2b1629845358a6308ba117c8dd879f2996292aac5c5f70bf61204241841f0bf21934ac59299a53255eeabd80e0ab1717dc2fd848109d6186cac592f5060e2942ac5c5f70bf612042758483083e123cac5838923761ea439185f70bfa1934194832505320c0417192cd2cf70a542f0558bab164bd2a29c97f153207644f8496b92d6514c51654338be20aea923c2c305d125a6a1986190c36491c4b454338c32186ca1955f9abf201eab3cc3bf090559de21c8c60ace7186402881ef038207ac32a92d1213a09a29aec72d0ea9491e0ee8a2280c310e4630806101f259640d3447d8c32186c5d789d103ba2a22030c43900c2053c5f6406180c2185c30d82f392a204a448340618872186430b861b2ce623f49ae89031202118422e845f091e23e423e861f09d613f447f9247120a46ec97a80610f3e1d7c47a82f3095d59ce21c96730252186c471963f123d59d6954837cace7186430d92ce88fb194c2fb864d0bf611f4b378528ace31cb4393509ba1365712465c3cb1196348ab37c3bd1971592630c86172c9159b60c78d46a8ef03b4a3b566b8612398ab34c1a30a0614b2b26c6170c3659345bf4e638c46398ab33c12917654516b2c93130bee17ec8a280e0aa4354dca90537b976e4dec5e45661891e5982b32cb8726f62df2b31c0c501a610fab30c495175d597e0299264acbb186430d9264acb703743268415215d59662fb85fb2485253630c894d1d7a124c24589570b1e25524a6c6190c363af4b2b858f129a2ebab2bcbb10932253a4abc48b0926255ab2ac5f70bf61204b28c19902bd4a6630b861b253222d2989c5f70bf64c4a75ec6530c9a3af2b23c8a70bb53af621b927b1d7a3bba21cd6470872594424796470c32594c0948981248e163c4c15653825225e2b28c4392c8e185c0948984ac9f10ec2f144398872591c2c9859d0b3e593c30b924702522a8a923c5f70bf6491ab27c6172c9b04a453c55a98b9e56a221cd6470c32185c21c848f2c9110e6b2386190c2e10e4b24c1291541232e07b80f1079910e630c861b0b2e592cb26858b00de591c24985970c32193430b861b07124c444ad88cb2c9210e428190aeac9b194c30c864d0c2e186cb26838926225924294564d8c32186c2c5564b8bf6) (ReplayFast.packedGroup 6 0x1b9e12f83c904a617e43738bdb18052fbe30b82f117f91b9e1e4803904a617e411c95730b62465c2eb8c89198632440dc8279043608ac90394c68793097c4de80630caa0a8c11c826b17ee024c072803907e22fbc0a3807b23ba1a141e48c750bae1b9c67f8c7d18de31e41f3840f18e6104461681910eee0a0c1408c6d18ca065c0368f668793097c5fb803907e203945f7814700f61a3c3a3823923ba26f430c861b05460f941f58c7318de0cd41e4836d18e201741ff8c0f085e05e4285936318792fbe30b93bc879301bc212825f17ee00e432a826b013e26f432685db18ee229c63c8c2d080214340a68bce84bf097c65d83c917de0e4c1d696bb18dd2fbe1e4806f1976375c12f825718ce025c04d89bd00c60dac30d82a117d6303c01d8bef004246e421088a7230631ec69c8c7918ca594c0c3840104f244928dcc5f90b612fbe15180ae879332ec212825f00e20dac30d82a318e20e8463d8d2307922fbc659c6190c3659342c5859d196532ee12f82570bf232ea6ebc25f04ae17e40768cbb98ea2f6e2eb85b0937b0a844de80e51892472c5fa49bd937a2f6c6248c5704a6489c61cc6190c36307602f836c982f017409b4bdb84be31224dec9bd054208e45ed4bef981e2fae02a813697b700fc30b8c4918b6472c1d68bf5027e1a548c7807b028e5ada4dec5f90bae312412985b08dcf0fc42eb86190bf217dc30d82a106ca0ef42c186e704124e8463d8c7d18e23194140821b26a51b9e30c861b0042492a1b5c6190c2e4d0c3738bdb05e2056462486190c36494c1b5803d0c2e2f6c17482c30dce0bc40a38159021e007c1518bef137a2fac1108cb897df03940578bf4937b185c5ed82e905860bc40a386e702b20dac08386530c32186c4de83b12c1a1a148af8bef1dde050461c82210a9e274c4f3848b13bd2fbe30c91a118c126f630b8bdb05d20b0c17881470dce043c1b58c4707e230dc905960c937726ec24589bc97d7310c9088c3497b71b9c1b582a30c324d0c635803d17b600940158e6518a20fec5f58147035a32a42858435179e329a5f5c61b02652f6e373861b17b6051c0994bdb81ba0dac012802b054200c43738619268631ac0878c3f17b642c46284bdb986217dc2fe82dd193e081c6418213036a109a373c6170dce0bc45ed8ca88dcf051c5ed836b00e218649a1810718ee00f45f382c302c630dc05e813d21761a2c1f8807f0442331205ec2c3017a02dc0c786e7195e0b546454be78c2e4d825edc36b00e2009401585f70bf601845eb96552cc639925ebc61705e2305a5e7c0ed1bad27960308c1686d70a8c00f836b011a17e42fb8bcf13ca4a8432685db0bee17ec2bf848293cb0a841b580310bee17f410489e529960b7c8dc96bc93cb0a8401882090c9a0a8c1b58bcf0bb618649a18025005627945eb8c650ade31c421080e12cb231225ebc2a1006208244f282a3003e59741b58bcf17ae2f6c2fb85fd05be46e45f3856f191601846084be79976018460e4bdb8c2e0ba4651856f19052f5e01882090c9a176c0a38025005617dc2fd842101c212040cf9373033a45bc6188c83193e30fc0da8215084d2796150803104120a8c00f836b179e023430c9343004a00ac2fb85fb2c960efc75e848126e645bc6358ca10a9e27925e7c01f011a17dc2fd924e93cb186430b861b13ca4c4410a8c8a86d70a8c1508bcf17ce0fc45ea85d717de2fb4b5c861926862f5c00f965d0066009401586170c36321c5f58bdb06d62f8c2a78b8d137e197c2cb8be12af62e2a5edc025005617dc2fe843321620b740ac91be979f186c30c925317aa1094151801f2cba5ae45e98065058618649a18bd7028e041c012802b0062193411c8be300962fb42ed854f114e2fac0c8813d0d521a4c367813f179e095c5ed8097036e19c40f1832d042a2f948c18bd8ad8305645f4806117a15ae630b82e917bd59768a396beaca7185c03d807d028e08849de5373804a00ac2fe864d0bf642bc0ce8118a37f009401585fd0bf6344c0ca811898b30f9462c4d139d7a06b2659d653137510e613d869a87e30fc421c8d13197232cc1d18cb69a270e4c30c861b06c910e61f883930bf217dc30b82a1237e175c21c82e91942597484980211a2546fe1f896b90726186430d8365196910e615096c10fe21e8c21c83f1072646fc5f196bf2cba0174b2a51bf85425b043f887a32d820eec0c382c307e24dcc61b91bf02855b0e1788ecead830fc41c986190c360d9465c43f187e20ec4b24c3b319890fc61f88bed087232f41cb8cc487e3185c1cc83f105d2328c21c8bde87e30ebc1cc8cbb05861fc4b5c82a108722f9c2eb87a32c920fc4b5fc61705e22f7ab24c5f904ae16c2a65c6172995489e01a8023244d4dce30b814705e232a28dfc39304720eec8df8c052d7632da8dfc3bb21761a2c35486930c32185c30d80e500721e6403c84e10b3e16841108aa1176e59249b943f1828e061c21c91bf02860fc460383b3179d46fe5e983b318710fc621c96b90726186430b861b0c1a0a8c11c86a90d265afc1f983f106960d345db89c50b422fb41d891bead7f1e645f38bd503463f9221cc3930546023402780532d7a5afc60d8439196d5afe15083932d720a8c046804f2d7a0ebc660808d003a1e8cb2c8c5cad7b309c0308cc4ad735ae41d583a91989)) (q (ReplayFast.packedGroup 6 0x1abc8958c6d036a32fc0fc4f2b8fe215bc2b68d7b24f2361a636cc6d1ad930a66c3840301de159c1378d6700ca063c7368d6f051a35c461491769cdb063c03282c51ca61cc48b2919300260802729c00d001e45ca724ccff1ad5387e07f8d6a9bdb06446b34dd78e5a31cc83e90691af6159c612cc2506f90c5e0cf83169b9f35d48ac8d6c9a2715b46c24cc3802a005c8c6913303f533063998735217644ac8c6801303f532fe10a8d84997701ac07d80e0996b025c13d873098b348ac79b46cd8ade36120e5c0f9199e331c3c3821d007a3292025c02d037e35b462c81c7004202346c281cb077e158cb4d8cb3243635e40258d71036632d411c81e30d9a1b846b58197032a35dc1148d68996b06fc0e3802118b202346c281cb077e158cb4d924d196735c46b68d7304ce08ec10f896c994f08846448cc6994b03b403e4c8981f20dc42128c89078a0244649c15d1ae932463ad84a29913014c8528d7498fb03bc2174787873a36022d1c56b1af25a6c1cc8f330f0e168a63cd42d011931d603f821b044235bc9a48d6c98e70b546ba4c71877e5aa2637c097206d31b691d8d7498cf08646c24c65985a3612631c0ef0502085c1d0935298c33de462fc7f11b09316607c8d6a98ab321c6b54c47999e35aa622c4f5085d310e04c83fd244130fe6b38fc3242530e610e8d6c985b09dc2b5839f07fe59d2614c76d0b8930961d28d809843197c6c14c118ae20cb4206837e97131c3c461494ba91a3caca3e493b971224eca49849b092a252a606c6630c3e545a605c449090130262498499175d301e592848d166130165b58b6509162d5a601cd310c1530069c98b6a97ff2ff4560831116012ff6184830715612b0e5618309060e2aca5fdc47908f607225fccf211a0a05347364bf7a9662fdc1838f49061254525fbd50d09162fd655f831115fd2fbe0a6814f1bd92f6e94f822884bf1144240420d84be15fc14a820d08422f6c6988ea297bf10045e74bdb84be141c84c4bd7817a47f24f2c48b025229924decb5b025229aa373d5111d9d1836b098e0689ff3f4472443f187e2394c1f38d7e87e30fac1f08d7c84bf460c0e585b484af00d40e5856106d902f605e82572d7e2f54b6080bd17be095e12b861704be0bc40ae8c0d06d7018462e425f9952279412bc36b0c360a8c8b7943d02ae31420a4c04f026d04fe30c9248817b02f430b814905e204fc038836b0c362fac0af41b180e2046c0af40bd8c2e052417482c305e2051c09f82570136097c1b585f70bfa0a8c150823902b206c40d183f1227a0b8c90d83fb086a018461b80bd195e330408480ed192611f604b916687e3194c32685fb182630241f88c0b02ee13fc989939487e306dc161914f0d521abc8b0912b045211f20d8c1490c2e0bc40ac82e9058604fc12b825f054608e40d88c23182630240db83f088fb306416a8e1f18210fc69769363030e065c605912d18320f263549161045106c60a4861705e20ba41618147027e095c12f82a3047201846498c37036e042405e813d0d5245849769363032e311c1148cae829304fc04d825f06d6186c1508c5117d60f245eb8c3103560fc40a48437036105262858149007a194c3268ca7195214a45e7908b07fe01bc65143f18a16052401e83fb086a329c5e78ca88793186c1b5813f17d601c40b141b18c32186c65583652342328209fc13f17fa06c45f98061180906c630b91df17e904fe0d880ed07e2097c23e84250caa0744135823923ba0f9437382a308fa0fc411c81b101da097c01e807b0d0e1a4c09f91dd0d0a19540e8826b00c60dac30b861b0792183409b91df00ba315a306c47d07e208e40d880ed23ba0f9412f84250caa0744135864d0c1a307a1e4c09302f20f2462c8c3b0f92433462f8c550802064c2d587770506318a1e4c3c900c2311a1e4c09f219a06549b183c902ed1b9e3268ca50c1b16ac2ed447d8c2e051c178861b08f906c630b861b0362051c178847d82662f6a0d8c3f10caa097c0e8826b013e185c30d82a308fa0bc40d8813317ad11f61f8865504be0744135836b0c360a8c11c86e7023626f409b805d17de03948ee8c5b09c2315c63086190c2e186c110854f2342279c4e98981086e4ff430c860d08fa25fc4ef854f0a9a4fc25f7c6190c2e186c6018bff180e08842a791a113a6279c4c0843709be503c4ef49bd82b22fbc30d8137003601744de4bef8bee17f416e95ed18622ff464f8c8301ca0b14a4149bd8ca619340cb8f67035a10d4601852901ca477420d8c2c8dcf0fc4031836b05421b9c6108bf30bae024c07295f518521a146068cff184a103c4de8c0b031a1ddc141913d183126f667f90cd270d1b9e32a825f03a209ac038836b05461b9c0af809f05460a848a241b18c362ff4655822102f206c46598c51187e065468946e7813e300c0bc8c5b188a43340ca817726c6329c1e4c6530bee17f432686170bf60ba417184ff2435097e1f886e704be0f241299227137a2fbc30c861b183a051c5fd842500e22ffc01f91b9079e301cab9919725c22fe460081b904f2373a4dec6e704be0f241299227137a01c41b5861b054608e461c8bf707d64cc460d8179188632e49b195e319652fde07686170c362fdc8ee4c3d81ca4772373c3f10dcd30b665a83e7197d2fde0a382f11f622f6e5eb814f1951) (q (ReplayFast.packedGroup 6 0x4894ab9400780663cdc1c88567050636f46c085a3198e3e847098fc3076e35cc35790bb0db244ac3458d6f00f6001c1004fa19b02384c85d8fc3076e1a2c8624f3787263cdc85d868b0b46331c7d08d6f0db235cc7e190c4a24748ac6bc50c59fa2583c6c24717877a3f0c6c291ed1af116a65f984030b52361a36cc03104861b6414387169f43168c6638f3721761a2c357912b07260a0c8628fa11ae602ec36c4fa187260a0c7958fa100f9431610b916f1f43001c0fc4f379ad6012c6638e139ace041c7e181408db3359c0328283020e00cc36c828b050e0a241428d871ade35dc6b8818f012e43143988dbd1afe384c6c2856d25aa44ac1e086af198e3f0c34b4e138722159c9698715a2664b5236cc0250056090c36c43158056090c18a8d730e2a35bc360876d9c3e486a38bd19f1b0e15fc10447159ace0b140dc818f0506041c89146d99c3e038218acd67031e025c0328283020e1b646be83151ade0b14862873107fa101c6b58d7f19fe360a18ac3150d83107c2108f371b050c565f986c11ad2045408b91dd0db235f404b803300620e44927839308120c546c382c31f411b663608d69022e0454019803117e6106436c8d6f23ba0e441c9924b062b359c0c78283020e4b4c35486af2176458438b868b062a35ac0258cc7045e08b4003829b00f91b666b3818f0506041c0dc82c5218a1b9438a91d9062a0a6c8fd86d921764b4a360c1071ace063c360816d050612943b68d6f058a06e470986a68edb025c1418d67031e01940b39157247a42ec8bb876d0062489c6c3924f0ace1712927cd67031e4936141810700624594925c2c30415489e14a857f244d455e01891571f4248a615b93a2a2af361c20490991af91b066b3818f044e025c032828300661af48ab918f22d248f43608d6f24520a546c384031afe55cc849908d1af248e6663922b8de23612914c3fb1ace0094015803104860384913857f1b0e100c6235227841e0b0c35346c18d821c5c8f586bd232606e4162822903f20a6c914522184463612909cd8524170eec6c052078486086410d8d731976331a8ffc0250056090c0718dbd01c2105c6bf51dd8af2160430551bf806208222d4c0311f42169ca914283a37e47744b082b717e60a0c13d8d871ae216a4a9751dda37e09bc0188206a3970b0c3d98d668afb15dc2be51bf9ade09fc6bb826f2373090c18e4bdf8a1a2f7a621c56d0502086c0fd86dd0e8e310a8cfc403081a10246bf8d7b1afa02843d1517388060a0c398516f842e51fa0d7c147035d459e14b912d84860c7a892c28b233d07fe162923903fd433689592d4a06f0ee46c24f2b843636126dec0ed1a11109e1ca8ec8848734246c282431ade086c6b58195032e359c6b48d77058a3f0c6de84270d5e42ec003912b0d163cac2b381fe9fa303ac684429f84ee0a7a7d8c0eb2bf93cae03c807f01da0ecc1d38d7f1af2424c6bd4dbd832a359c8a78d689a13168c66349998bae35fa121c5a3048525866398d768487331c7e18d6b032e35dc0cc8d830486342479b42439ad6065c6bb81951ad236f45f881bf038e35b46b882f511ba068c4d0899909b6061436586c90c961c8412189612782099a6dec5a31b0a331c06d8221044635b46b991711ad6438412995729a1336046848d83033235aa684d1831af6102c6b3818701b6082410391830ace0b0c6bd8d8502860e8c659c6b10e6e0df2653c0111ae20dfc2b391a2991357b404b8d70988b0b0c103471980de1fc40708f6704de0a4c1448d711ade35cc0dc8f2b03f61b7438c8dbc98870a0410d83fb083e104c20c8d831afe35f41dc80ed188a310a636ce1f1ae51e6e161807100d20ffc076879b0d0a463c396914918da359c0fe8d6f05aa468c6bb8bdb1ae107f61d3821b0ade07f23cdc3a101da051cb0780812c1a35cc10d8d6d1ade06fc88d879b1acd31b61ff8cc70ace47fa3cdc0ed050e0e7c3f8806d028e0ffc16182d505ae0b4c1048d770ace063c34e8d7918da35b4b0686850e5a457c3cd8015027931b60c78bf318b2017c0f4810704a611f46b84bdb831e32d22d1c04b1ad502461fe832f07ad012e048804b1af62f6c6c287f100d632246bf90911af20cb46ba923b214a00846368ca716f6168c6c34ca7840a549a636cd75214a00846c2804b1af632246bf909124765a6c0ae8bdb2bda34241059499196502466ba804b1af62f6c6c287f100d648ec6b6821f194e35cc6bf82872a4d012e5ed8d85009635d40ae923b1ada087c6b98d0905ae36ba025cd751b0a2f6c03580f90096360c0cc87f1083e038414a921b02ba02441e085de8097012c6364f378cbe361a649c3c12c2a4232025cbdb0842012c8c14c6d9b0e2f6c79b865f1aed2f6e6b78d8501f22f6c6c38fb11ae6324c36d8091228e35b41c98053042a31b27d8cc931f6235ec6c2821901f202448148393077e35b4636d69b25c52f6e6b78d8501f22f6c6b98fb11af631b4649809120520efcb4d856519653ec66498d85043236046448d7f212235e419683a30ade09cc8148d6d036a4a925edcd6f00d636143f8828b1ace43842eb82391afe32246bd842118da42c465d8d711aee06540dc82c517b635a279bcd7505260b5497590a4997f0e4c1d98391066635e2636c42101f201ac04f92bf052235dc070827f032a359c6b482c50d4e) (ReplayFast.packedGroup 6 0x36f46bf824300e207fc3d18d7b074e02ec05b80b90506360c91a841500da35bc903856f198633041bc42839f86359c3f88fd11ae636f46bf824300e207fc3d18d7b074e02ec05b829f05060df4036856f1add0a7e1d387330e6e42ec3478143199a0b0c0028c7483ff331c6b38fc31fa235cc1438d6f051235dc10d828b1b0e15b405b81fe8507090c0718dbd1afe1fc47e88d73224a361c3d180e11af6104410083311af9083e39695c484030e9c79941fb848601b434686f50d0a018c3f880e124360a541498d731b0e35dc7e882231a820c3414f414582064492025cbfb041100468e98d76800f001c6bd82011ad20044205840507fe360c6be8d7f0982423c6b54011804a00ac12180111b0605141078d87084603846238d6b000e35ec0fd8d6f0f0e00ac012820f1b0e00446c188a71ae60a0c0258cc70d9a4cf2141c20f1b0e07ec6b780111b0600940158d6b0096229c66382171ae5083e0a280111b0600941008d69041e35cc9288d7f03f635bc14180071af615c43c392a9227d083e0038d7b03f635bc0088d83028a00940158d6b0096321c6638c631afd05160fd8d6f000e35ec6b38283041e051416c8d870ae239b46bb8289051e35cc6b88c6718ca45746bf86dd0e6e452c6088d7d211235e20a2c0df03f635bc0088d83000e35ec6b38107016e36f47e88d7f1ae60c5c1458285028a361c6b886af0ae2433216cc1fb1ade359c1418107052e0a446bb8d71031e0b14918420f83f635bc0088d83040235a46b38283020e13046be8099041e0b646c382971aee063c90742d9840235a40088d83098235f425281fb1ade001c6bd857122b5083e06f80111b06359c08380b71b7a3f446bf8d73062e0514354873b05b107ee6b5804b198e083c2b38d6700ca07ec1438d731fa20a0c1468d71012e0a4c6bb818f0e6245ec0038c251af50b661008d69000e35ec25284c10f7235f2107c1fb050e35cc7e88d67052635dc0c7828d1ae2025c92641fb83f6001c6bd8d67020e00c42d18cc7074246fc2b3837d0e6642ec10382c325a625820fdc0111b0600940158c551afd004601883151ade10b41498c45062a35bc21682931ace06440038d7b040235a408b81150506041c0188bf32b861ac439b81fb22ca025c04c80111ae235f41bf8567041e16b416c860a83f700c40fd442d862a35bc018842d0a1e3f446b9828703f707ec2b382088a1f35dc28780071af6041c6b3842d2b861ac439b9169062a35bc0c882011ad2045403282830062459465a80111ae20dfc14685671d9e083a287c0071af6041c6b3842d2b861ac439b9169062a35bc0c880650506143c8b28cb5194d143e1008d69022e2fcc7e88d73050e582c2b381fa885b0c546b782c3000e13ac1008d69022e00c4978820a862b359c18a82c50d5635da18ac3151ae6001c6bd842d1b0e15c42878d6703220a0c08381fb1ca64592355c3151ae6001c6bd842d1b0e15c4355850f9ace041c14282891ae235dc16287152b8510b6287842c8db3051c2d4d2231ad5143e04b80991ae216ac6be442d862a35cc14591ff1ace0644141810722ca0b0c16291671aed0c5618a8d0883e715c463381f2862b3f446b38191000e35ec14182170d9a07ce6aa81f306fd08060b3958f000e57620fdc0071af6359c08380250056090c0718dbd01c235fc20a84111b061ecc6be413b882635fa003c5a3198e08042b380070586359c141802500560c546b782c51aee10b405b8191031204ec6c18d6b1ad2107c6ac90b11ae235cc0dc821703f64524342850e885b0c546b78d67000e0b146bb82830402159c21685a3198e16a4355c2c3225916a6144828f1ae635c47e8821718dd0c562d18cc7085a001c1618d6700ca00c48e195ed040e36146b98d7105263f441118d77031e0c548bb83030dea57c2216cd090b523f0c21645a987f6001c161802b0062090c2d480cb1b0a088c10d8d73243635ba2d4c2071e5510b621680bb0a1f484c040442d817e359c08386aa862f359c012802b0486143a100cd67020e00cc1008391062e35fc1e08cc71f8610b405f80bb231a44bc38b442d806608041c883171afe0f0466383bd1af200fc7e18d850726359c08380250056090c2168d830322463436c90bb01c603ac34580e11ae601fc143821b1add10b618b8d7f0402001c6b380250056090c2168d730a1f3e9c0818d7724360b146b7442d806608041c883171afe0f046638d851ace009401582431fa2088c36c818f1ad635dc6678f790e32361a18bc03304020e4400382c31ace0a0c012802b1c26360c2d18cc71f8616a405f818f1ad635dc8588d73062e35c46638d811b7a0e4c5f88d852c1e088c346868f0dea1d1cb1b829d085e10b42de850f246d16a601982010b46331c7e18dbd07220e4c6b38283020e463436c8f91217635f434585a901023cae7958d6e9c2736f46b381910802342436cc03304020e441c98d670506041c7e1918d1e7a42ec00191bc8403001c1618d670506041c01880df019a0fec20f84190826083c6c18d7d1afe35bc0c880991b7a0b146bb8d751e7a051c7df8d6a800f359c1418107000e0fec20f84190826360c6be8d7f032202646de9164800f007c79b80071afe08049e38cc6840308046b98fd11b023f0c70990bb0d1636141dd960e8403001c6bf80331e6e0e4401282430206)))) (q (q (ReplayFast.packedGroup 6 0x5bc6b44005810235ec0f98005083e37b46c1400583f635dc0f9813b010235ec03785a3198e00140448d6f042e090c6b38189032235a46c1809d1ef206bc6c341fb83f607ce0f98d7f027602046bd806f000a02246b782730b46331c10b8fd1048608046b881ff1af200fc1d681fd0d3e1a1404c800f229235f40fc84191ece35dc1628d6683ff08046b8809f03e635fc09d80811af601bc00280891ade09cc2d18cc71fa2018c121833303fe1cc404c8d7d08323d9c0708d770522361c61480891ade344c3fa41ff840235c404f81f31afe02046bd806f000a090c0ff820f07223d9c0708d77052230a2107c2011ae2090c10791531aed083e04086c11af508060f98d7f027602046bd8005011235bc13985a3198e085c7e880630486025c0dc8c6f22ee1cc42b391eb231e07f46bc833303fe4b841c88d8701be1bbc117830722c635da0ffc5a3198e00140448d6f07260a7a0fec03f075a32920f9c13b010235ec0378005011235bc13985a3198e085c7e880630486104c0f98d850fe203841488d71012e07f43988c6f231e159c37890931af107f60f980811af601bc20982431b0a1fc407082971aee07ee0c78d6683e7361c00280891ade09cc2d18cc7042e3f440f982831aed07ce0408d7b082604ec2d18cc7000a02246b78217048606be38c8d84827702046bd806f000a02246b782730b46331c10b8fd104860fec1418fc31aee3d9c6b8813b1afe06bc0f98d87212635e401f80790d0a36148a4856d22b904ee09d8d83000a02246b782731fa2168c6638217050635dc0408d7b00de100c1fe8d871afa02847bc41f3848602046bd806f07f600140448d6f04e63f442d18cc7042e0a0c6bb8f672ae506be09d8d83000a02246b782731fa2168c6638217050635dc0408d7b00de318209dc005011235bc1398fd10b46331c10b82831aee02046bd806f0486100420784071afe361c6be829722d9020609d80bf010104ee2d18cc7000a3f440448d6f04e6085c366842d1b09020600280891ade09cc7e880811b0e10340f94081800a02246b782730b46331c10b8fd11b0a15bc1d386751afa16ac6b8915d22920202044c13b052a0014a10813b000a168c6638089244209bc14a8d87051a35c41498d770726037c7e885a3198e06bc0fd80818d0a02020fdc0971fa2168c663806304861b8439287770326062c6b583131b0635a42908509045e3e5c252801707b235f20d7c2951b0e103c7248d82811304ec1468d71000a3f442d18cc71b0a088c0d780891ad906be002813b052a361c6c285a3198e088c146806d000e06fc0d795d31af20eccab988c9138215ac6bd41af837e00142d18cc702760a3414a826f01be034403680071afa07ec3788d7900be00dc19c85b6827701b4121813b1afe45b46be81fd035e35ea0fec13b1afe01b4121841303f906be09d8d7f00da090c0d78d83082a07f662f80e0835f04ec6bf806d1b0a00142d18cc704861fc407084171b0e15ac13b8ded0ce904ee03680050532090c6c287f101c20de46c28005084a0a6409d8d7b0afe177a09dc56707f6168c66383b9000a3f441218c2d1b0e10746be920322f61cdc3a2868f18fa583c28581af1ad500166b980051b0902e6142881680cf01bc070802f072100162d18cc70fe200142b381fd00ce35bc16c9197074235b401e80b91af615ac1d38d8700fa1074342820f1af902e62d18cc7062e04ea033c0050fe2090c2b6856f1b0e35ec1459276800b168c663800500da35bc10d87f3000a019c05c82430b5102e6319806f00da4d0416f85871af6168c663879b1331019e002806701ae44b2033c5a3198e01b46b7821b017235dc13f8282800b1fc42d18cc7000e090c5f98067000a086c1108d6f1ada35d490d911b037e0b5c8ac83fb05a602e462c8d7903fe35ec36c869c83ff35dc6c3841f184100160338d870fe2168c6638243000a35bc287922501c235c40ff915d22921a1404085a32416331a002c66f00ce361c3f8824324360e3c6bd9435059e35fc20884151afa360c2d18cc70662080439b868f074e090c00286d900fd0b3e2d18cc7074e1fc40038bf31b7a0b3c6b6911b037e18cc62c8d7906fe00fc39b868f194919be3f885a3198e090c3378d6f05b20a1c8cb8d6d07420b3c6bd87a3062e35fa355c1c904110b3e2d18cc7074e00f41fd82ce8cdf019c6c387f10b46331c12182810a1e48940708d7103fe45748a486850cde35ec206842c8cdf168c6638cbf0b460204663450f8502168c66383fb074210b46bd8c43037235c482981b51ad910b61d3866e8743168c05c8cc680cf1fc4121828b00ce03820fec5a3198e086c1108d6f232e35b2033c2430fe205146bf85a3198e10746be84211af6480c39b868f0e6a44ac8bd80990846360c1fd83b91b7a0a2c0338d6f000a1b6403d40058b46331c002803d1ada472c88d40678b46331c121806703fa48346bb439581fa324a1bfc3ff072a49aa1bccd731fa208240df81c71ada35c410f8088862f0c546c184011b7a465c6b6803d1b0a0ee4110807d0d1e1d1c217850d1b010c56121841f062a0a1c70f92cc862b36041db8bf31ae62fec6b38fc3218a1a148af820b04120b0c1498143031e35da16cc2430ed90a7e10b8fd1231e02067e180808507359c0c78c3e81770a1c96640b99f86359c3f88fd11ae6) (q (ReplayFast.packedGroup 6 0x13947374d55812636426a0c4492c51344e07b8d229a13553492a4cef80d64a1a667d3232a552bd68858af4998f0adc16f4cc38cd23ee2660c403299d32fe2dd934a994f052caa744878c6a121a652c4d123e1324e15a946a9913137ca074c758b364f725b0d0391a8d06f622481bd16c2390c239882718de374c0bc8edf032a05ca5b0c1591fe106f60de8157025a05640a38b6098db16bc2da842126992d86275844916c20c3c83a4b619cea13ac24284cf213233cc7668d331d0a3fb46e0927d080e039435890bb0ede1a2c27d95f50a1a0ec47f790951fd106f62758449090218b431895dd215612147da962b1dc611cc32784cd212a31d4413909908e60ccc1a380cf01ba0654860811906ba30e401b85db0bc616fc2da8233053231b40de83fb15aa53845a441bda10e2d845b181bd16bd31d6224847309d63b8c996909525da193c2f14c7381ba06b2637c0f31a4531b63078615152d319e1de8fe498cb016c87f4c63850e422a630c13102660174a2c4c5f81ce49d262ac6012675311e1999154988712646214c45aa82471c3cd4c43ab6e18fa61fcec5222130e6097835f08e5145e24c8e930fca1e9c2df87750bbe109428b4c2d89aa05ac87a44178c1e4dfa006c417001930a6310863a984b112451488d28687186c1a14c21a38e5502608d4452515300e09484df02fd1bb6318848284a302a427086ed04a12fce30b862d18052fc62de9680951b591c2f14a6f812e4652514d0950a5115ce2df8572938b0aac15f46458c5e19124ccc40327391aae16e82df05261aaa4b0c3191e2d0c5629a831492af1124771846f00ba0da41998482929f43dc164490b8c1e47023f9c1dd0aab18543ca864b0efe1c042aa47b98b76077c3bd86f90aab50cc2aa47b78a6617a494985b082a7019403181528f67195c238811b29751e6e24c8e928f2f1c8caa04787a4be3a4a3b6cb5b0c8624ba3a0c7c70cc91cd624a8e928e331ba42da47178f1e0ba238ac5d50cb11bbe11083b30a9e1692370c607056e0ad4a5446dd8b1e18848c246d9a2161f04386875f29ae0be2360c16f02ea067426246af8d5e1b044e4467b819619ea366ca6d06a229ba360c9c50d5e0d2c4df46afa596271234fc69f024204a4482469f929e047c546469d81e602c233ac4df26e916de84c85b7078d19be110854f00fe4c5c1aa45b788220f7a2d4c1b91c3208a22d1c5010a56104c2424543ab46473a287cea51fc1133e087819502ed10b6336865887f716f42dc8a2887b3133c277917d095d0e8620e92dc86ff2c6c542967d16a10de6028808e868719b476043398c2a421a18bd6212ae6426497440c38b96030a18ac3510f2d0c4e229838d09050b6632886572cd10b5e2a1838d0b050b3e02d805102c50a7e16982032a5e3162142c11f21d90a0e0198f4c8487048408f8a86848302840368295282108be4ab9656841f028420d9082800b00146df8dab047636ea0a7d5a1041e37bc0a78cee841f05340a58cdc84032dec2d841ff9ac2359432f8d4283fb3adcb0085ae827701b409d41fb855243a20fcc5bd068507ce2de80a909c21d020e5c5ff1d3904f608d881c820b43c487e40c1a1221b6c2f1408989be136c5d940818c2653ca008c0d92a91003614b90ac800f242c1848311123100160028fab04823d62002c245047a3d4a001cd6b0006001407f8d7304ea35dc1388d7104ee361c1398d6f0182168c66380071bae1a12003c00501fe35cc0038d7b000609d46bb82731ade072c6e74007800609d46bb82711ae209dc6c382731ade31cc83e4003800a038c2d18cc7000602040038d6b199e1004201800d1b06361c6b782830021001e0448d730b46331c10b8d6f011235cc00185a3198e001c61c4081800a387c00182c3010235bc05f8d67000a038c2d18cc71ae6085c7e1913081030014623800d801a35ec2d18cc70802100c6c18d870afe0c52006c00507fe311a003c1bf000a032c2d18cc70412001c9108d72800f001406582430206467c6bf8d8707fe15fc6bd40038006001406591b88007001463680030b46331c003821d042e04146b681bf1add001e00280e30b46331c0318d671aee063c0038731232645a40068d6f058a06bc00992d2801b000c2d18cc7001a00f46b681bf000a003e0658206801b000c6b38d77031e168c6638063000a038c00387770d0a032c6b58ccf269204f46b64007800635dc6b380050196031c00380970132003c6b88d7d001a35b40e095d31af204140408685229206bc9a48d6e835f0b140fc4105800a032c2d18cc7042e081c6b74081800a168c66381fd188d00360018d671aee168c663821d001a35bc16287e6801b3224001cd77000a02046b781af020a35e46238007012e35c40e380991afa001406395d31ada003400182c31ace02246b9813d0d0a457c969413d8b46331c10e800501c640dc03e4105800a31b40d7800d1ace063c0028c4705320b0c6b380050b46331c21283ad020a07cc8af813d028e07ec347874718fa142c0d541fb8b4648e20f9c5a3198e1a1491541af9ace063c00280e30b46331c03187770d0a07cc04481af224635ca0f9cc47000906be6b3818f0b46331c00280e3018e03140038bf3011235cc6ba82d305ae04ec6b6803d043a40dc34f413b837e3162044ce1f000902060028d671aee038c00382430f6e) (ReplayFast.packedGroup 6 0x181c3554d9188a2364268dc4df28551c3e589848b162d0cf630382b72951009e013870f1b61009e013863508a2120c32b8db1067a473c46484fd0d82141c282959d0ca23994946457ba2420c7219ec5070c6a114432a86511a360cf4aa28dab0af645042ee4dbfa61e0bc26ddce650bb936c69ad80269b5719548ee82e29b4f32244e94d09881e2d82569c45126c653fc0d6494598423a4a45fd0dd180522ce094892e822304a408f891e804f009c0888ad311662be452788bf162522ce56989450cae009c08888b306222d1c52f8d09025213ac082c1052359364623f84c49a1339a40b3918b2156515a459cad3128a31844594ad3804e04445694c438782057a569cad315712d2e15483032979251608880270cae251455c8b4714be2be4154812906220af437b9073231243f48d284eb27f525160888027128a2d2c569cad3147a2aa409494ba9697044432b862706122d2c52782b1118e13ac73481672ad642ac38993d11b7d2d2e18482a91696507415e854d1886318627588c69887009c0888451090242ac3168dbf0b7e1c240948b9696970c2431386510dee1be4839871d0cc646c4191494595ae2a045ca88bf82524e9a430d1dd05bd20762288ee3180a58cc2a18c9311911a0e1db8c3c804f195c6c88827023619444438e8706be0d5c3c786830222207460280270222114432b959d0caa342443088bf15f24e9c6dd8aa8917f044443088bf29762d3245fd1ad0dee41cc013811108a2195cace86550a9208ccab285b1276a16fc2a6861f0cc64eac1888ab890c3297c527861f2d0a1524119954a903b209c08d8c612c4613ac6848945103a297c6d38a4e903b187c40e8861235a0aac37b9073263e2d2c45f892c90c3247424c8b16903b187c43093db103a15346218b169b231a0c32b945f1b21369e53f8c4511f525164a28b4d163231145d04d9188a2150c6c295f308e9347622896309a132a1458d94bb16a11a0e32b865128b20d6c34194551809243e13f827b1edd1a0e328865711aa51641b1878f02221954413888718c206acb1184eb0a76548c1758683011e2fe2430c92d123a2e1c4a34683925a231c48741118cae1944341886128aa5634602811128b13016228959d1dc6221c6bf868981b24c2a088c68310c2209c1b1958d0ca2195c46a84512b3a1954098931d110e04440d5853b267e35f4ab28e4d04ba096467182e7258636647878f091e0234145fc868897e70fcc0c2447f88a211fa430d30f10c12bd6168831890c31a0c4308af511662fcc27e952095eb218434188b317e6141422886572b3a13f436085071cca1954328853b251a13f4a4584eb08a22bd431a95230906361419d954495eb0c1cade8af497e71c3c459c4510ca242ac99f855f04ba42542f1482b90564c7a430c68310c2194432b853b116613f428285070ac20974b55964f09931b042644b87860e4092459c65708a239a424086310c6a0ba418c85610abe09740f38ce326de12141df8d0890c314ec2b088c111711d0631684828d071d04459850508a2195cace850709fa1b047328683239e218432883dd170e120c1c885c72ae6178412c825b1b4d2e1e3608e6509d616e432886310c5a11ec31a85dd06ca19442df80c30b56178c07e80f704ce0744a628d511b2229d45c68c89170d1d06459870f8a0a114432b959d0a0e13f43608e6508a2195cace86510bba19446d546c181b24c1a341c8b30a0e141427e84eb10c216e422886572b3a19440b38f97209a1b0468d80251cca5a9466886831b624b3c32895310bc6040407e815e8d0716e43878a9914ce5884183946f153e1b0c31286828e1f1c3c5b29621060e55dc5e387130c4a1d02387c2ab17e6588438791a505f237cc5608301044e18d476782e30b660a5468e85bf16d630143f24bf3a8de3804abb48b390c2114432b959d1cd2131424290ab2bba1204751833b08322fcc31890c1116616e46e78fb51ba206546e985b904c2175c1748161259e38d41f780029ba71214953908d02be4b3c1758e069ba319447328daa9b9f42ac6dfc6510b6209542ee48b38cae39a485584512bba3a8c24284c508322fcc9b78133009e0cac45948618cae209c228854328be11bc6de84eb0a0a141c4304dbd8cae19447349623065631849ad8485077e1c5c0b24887aaf213f49e948618b72114432b88270a86517c228865708de209c2a1805d0236221c6de8861261e2a826ded30f16d536ee2a49564910f221c52b8a671b6f0c1c9f3488788a2195cace865110c2221c7328db18bba36ae2f1843b0185218619a84510cae567432a8651118e52ec55888612aca39942d385dc9b4f171c6d381032ada09b26d3d57304620e3cb1090991e220e2403780e11fca141c336957909c645ac2964d9196fa2d5c5da8b21176e0c1c88a4cd194ae2c845968c8916690b862de85b900e60fa41f18db71ba233446d88da704fe0b826c3d13505ee49fc899915c9b0b1b042654d83822a05d26c0c31121f935fe096812f006d30962738c24801b040400641af84fe06ba6bec61b27c135ee2ce963e9a4b08746924d79812e58d26bbc0eb2c1d35d60cc92449ae7137c7054d7189b606026b7c217226d02461f08090884f0ffc21342d78c620b5a63cc0fb18f135b607295f49ad700e4a634d698c6257926b3c14b2b99359603695c69ab3))) (q (ReplayFast.packedGroup 6 0x3ae404a810b1ce23cb479f8eff1e263cd47838065065e011c16282110cf105ee09987cd1c19048609980270cae1954328817b0a5214b43d980dd032e048432e8095038e3a448fc8065021a49fcae0825b04c6344c85d90271f6e3d8481081b70031071e32a817b0ca2195c294852d0f6603740cb80270242197485595dd090a04cc00382c30c6a0b8ca5581c7103a396c0bc8de52b8216ba40ec0270cbe397c756817902124bd46f486a92b82096c35d905b1f960bd496c465da15657742428ef51dbe197c0038ef90c6a0b8ca5581c78afe10dc1c841218cae194429687b3032e04cc0e38ef51dbe380c32e865f023e0484434968514c1071e32b86510a5a1eccaee8485032e061c099881d02d6090c7218e5b060e0c4417a865f157a388472f863505c6071c8c1481d90d2390c6fa881d021a2bf40b68309253921a608f812114a1207672d84a9213239523edc3fd0da51ef626a817f0d8e1b0c86d90e526cd1eceb0c81a70a591b06224909511a50bce0aa807713b90a16192871d0e3e1be43d08e7a837b4bcc670417b8cae1944b0c93830a5904f61798121023e2a3a013c6510cae009c27e837308a2120429484850c6210dc4644089910e3b9a013d30f004e195c044861d0c6218d414281bd027a05ec30784db25365a9c20b8ac320ce163c46a8bfe82f704f4013930f011218d414281bd0c1e1874228865702f6292c51c84db25360c448778a5d104e11bc2758dbc82f7114432b87bd154a136ca6e413d804e022431a82850d8205ec57f944b02791b06013930f011218d414281bd0c622a6c52a8a430d0225fa0bdc65708a205ec5578ec129b905ee09e94bb02f659f20dec657296606f454e8b3116ce2bbca8095bf09d639a477181670236428a0ded4b30632129432b81bd0d825a9c58284db055651c487646c1ad4e29aa0dec615193a29ac52482eb118e06f46294285811218d430e930f004e0a149c286c10cae136c3c587af0e3a46243d987db21de13ac73481671bda230c9b2848b15f51f6ea598bf726c91b069c286c10f675a9ca598bf71bad1b065358dd709162982142c027261e022431a9385050a29945448f4909be48da142c0890c6a009ca80828525be2c7a142c0890c6a540401392df011218d4987863117662ec456f868113a104f615594db104d022632b84511c9a131c27591cf261e009c11c813d01121f6c14286c1126621a440e8c6114921ecc55a4869904e046c22884830cae136c4e28a5b10d221ac4948615092e1e2c33b90f3162248dc38e87c121b623541c4830d0652333c1608b3503ba33024e2c4db0cae0c1c3d98907092e29e446a838927aa53045514933904e046c54e94bb1661207641384510cae11bc02e83352b3a1954ab286510a923012142c0890cae114426384eb239e4c3c01386550ca2373c183881d08de0cd449982850f1643bc60287710c4e18948888aef19262f2a499c65708a20224013930f098e13ac6e788270236136ca5d8a9c903b179430a8665187e2a72142d0ef0bda3e6c54e828512b11f6e5b38b0514d61ef630a84db0cee436c9e288268113195c22884c7261e009c9c280890cee436c3de8e1916091ef6013930f09d64e1404486510fb61ef4a9a881c8f7b114432b959d004e4c3c27587bd0d821f6c9c280890f161f043b885070a0a194424489331c262c4421287f7199e16fc9dc4933a70a0224183881da94a16fc044938521e6441484347dba70a022433b90db17662a74ad68b308f7b4e140448dcf0f7a0c1c87785eb1f362ecc74a8a9c8f7b4e14044867708d3436c70c413d8cae114472684c709d6009c3078ea5027a346c3c587c1264616fc28385052b3a1b046e9413d827a3a9432b84511c9a131c283850509d6009cace84690c1e136c3c587c1264616fc4228dd288d3513409e8ea50cae114472684c7239e009c32a865108d21264360882708de0cd402e87bd0556136c01390ec8f7b114426384eb2b3a23dc26d8c0522fe0c442a49565147111a609e8ea50c1e195c2288e4d098e141c28284eb004e56743ed880f09b63b1209ecea50c3e195c0138aff14ca1ef4234813d1dc511a63078d1b16aa19dca42812921b61d3423489c5068e153c0e8856516c91ef67528a6515fe0aac32b8e4d004e195432887bd25be2d523decaff0f96114426384eb239e5674413846f02360cd402e87bd1a3a559440e83bd0b4e176a40ecb3f103a126c49947bd94ca0aac55f82bd06221ef437b4f118392430a752cea509b6195c2288e4d098e13ac6db8ea51d83138458b4ea58c1e195c2288e4d098e141c28284eb004e56743c587c126461b047604e4d804e114432b959d02ce097c27585050a0e41340b780251c9a183c7528ec58f161f049918ec18b7e374a752c4db09be3b04752882716a93b064138a889d4b3a9441396909d4b4c7c8e895769cdf028c14c82669c9b097c82684eb02ce4c3c0138e4c9cdb4744ab54e53860e1ebc87791890bda55aa726c8271c99373e5988dcf14b539369c280890f1619dc3d787b50f82436c8c486c91c922cc452d947b1649392670c8e1f860e55c4ab54e19937a46b45354e138a2a2cc2705c4db162d37be8a982668f571eac05548618caa21826f6cded156a52cc4614deda34a4ac45824dd789b64d926e9c6511b75374668d83072d21373e30a95ea9b63) (q (ReplayFast.packedGroup 6 0x8a4201824104fa05e46c5427da4fe05e435491f91b7236a48b0830b04f706dc8ec42419dbe399c6cb830d061604240748f3c845337a40bc8ef8839319442f041b1a2864f8c18e4143828e380c6fa8e57012a062493f91692176050c8a1831d1c5209bc14b80ef2276100c72f41439bea01940a38e430286339c0ae8e3682871a2c076800922e6393c72f806f1cba1fc41dc88a71aee38a200cc047001a009c33580188243231c056ca3702522aaa017c3072a823b7c8168e911a861c7438d809502161194076870d20e6199c33284030bda3cf413e82f68033194416c83190cae14c429484eb02e600640568aa514962c141548623005e4092056c8c7156a187c3f29443277d006600c95bf00322e1c1838aeb02d63b7a00cc019158a28e430f9025055600be940811b02523b9ca8640198032056477383111e1626f4721401986223fc2006c027008e0b640b9800d1da60064013804705b205cc0068eb922860034023802705b205cc00c82551d8e3b7c13d82611aaa365c0a38cff02b2057477a8e031cce12146798d032cda019484c80e522d200bc7744073826e058a00cc027008e0b640b9800d00323b2c769807304ea09cc76f82d51d8501ce013804705b205cc00680731a06057475c4073804e011c16c8173001a006473382c31d96051c07580731dbe0b5476182171d7244c467f81911de901ce013804705b205cc00680191cce019431a82c3028e0c040c78eb90286069467f91691dea1214aee841305c642646b28ee91d8e101c65a4019808e009c16c8173001a0064769402f880e1cc200cc6510e2d0036056800d008e194432b80192a0614b4b0c81470a16009c242909900e60484150848521563ed420980e1005e00ac00e802d252e10dc2eb94f1216d0486242841302ce33ccaee81470c6a5664171815924361fc48318e5d1d564164254840716c102b600680470ca2195c00c852d028e142c01384852132450c039cfe71fc60724741400d808e194432b80192a063ed4296961902ce04842858027015a1214006841321324afc18e829300e500367da8147090a104c95f8229001a3aa40c6840703621dac6bc82b8801b051c7da848508264afc1148271004e08e40c4927f0d521ac48b0876f036200340b5822c801b09042049065001a007401588ad103604dc0948e5a848349fc85d818904e244ec6bc80e71ac244346f242299f8e39fc0e4c18d079102b602386570ca2006429681470a16009c11c80ad2b82096c13181c90316090433c82291f8e0f2473f46799ed639dc1e4c4a9080e40e493f4229828e06dc11486e5231e45a47d8927f057333dc0ae8e8884833f047b28e9f036e0f2493f41c9a062409c0c684a9080e13ec3b4916924fe3a42056c0470032051c2858027015a40c40c68e91090a49fc84c86b1204e1dbc0d8c4a9080e13ea056c0470ca2195c00c95030a5a58640a381b101ce02b40e48e8904ea44ec2039016839302b400c8027090a426480840ad81ce09d40c58299008e194432b80192a0614b4b0c81470a16009c0ac815d090a104c056824103924264aac8e9f1aae33f47ce42419d5235846748fa4815b039c13a818b0532359413381bf2306426405681c902f2396a0e4c0950952101c350913b00c633da056ce9f015a44ea0d8c275028e37946e5815902ba000c6c58cd324fe03ac85d913b0d16101c2078da51bba37a41208db280330ae400c8dcb008e148400c910d02c9006615c8521012a04840238147004e006403181b11b423834ae0825b04c609845f58d131e7e3c3477f8f13020e3cd40db803d1ea23ec200cc0470a420ae400c811b0a42011c0af910d039100660a380270cf249fc85d80190d26056c669825b04c634a40db8d188d27000c12d82631c4206dc70a40198cf2043403280950032056c349401999a657041318d131aae346400c8d4a8d2702540b391af2b82098c6898e551c2a006472542b98a420484023802704720ae479046799bea056c67b42b9814614840b391af028e056c7388d0d24fe1aa485d86930d161e646b6839305723cd41f3839b1e7e426479c42b9a1a6305a0e4c167235d071e31a914d0dcd04860238239209235047738651184a148409086511dce056c61285211e410486224865502ca071c090812d089201bc23d909306660724a6c87f11e8907260b2812d028e2bd415c8d7f0392073433c42b9805a027c15c82d30cf339c47968f0d0b523c1a0e3d04d1d7104863a0963305d1011e01380471dce4c7409086510cae350409881c70a5200ac54644658316062474841c7a11e1b02090cee71a8204c482486570caa19442968531024211ec84995050a72311a090c4490e824c2431a82eb1e4102d61218949025223fa023c0270242140c0b981330cae19440239117063a454c0d382970a6246bcae085b2808f009c090850302e6140409986570ca208e40238531034e038c07c80f301fe47e42328e031bea38a467381c704ea386c1628217016a1a9a232c65d060e119408f88b288cb298c47b846514c11976434811111e9071e32a8e031bea38a472b8ce70006062c0328275007205ec72a81c7208a1b4c3cc8e5f07fe1a54727916917f6489a0e3c3eb25ba392a0bdc3e50fb5011e01381730266423c8d7809b2b82096c13182611a2603dc0bd80e1008e0a542d940479c1a) (ReplayFast.packedGroup 6 0xf2424f859d0b7226aa24fcfe116bd111e223844488cb2cf45a0816b27ea37cc5a1845d844e55ca223c59d0b422d02222d46113650f2613e86510cae009c00c90490892158412c8a292c0616d213ec1db003219ac77383c904f9102626a84e116910f2608d87f110924ed4447427d8a8200642ff930b04f90bdeaa2933283b7009c5318a4b02d6135432880190cd629ac409880f2092076c13e8813101e350461284eb0db20c4451c82cfac6655a4963427d8bfe4124224865109024ccc2818501212639942f141db8ca2195401380190cd629ac5258813101e298c82484490c62076c24093330a0614042ba8dd283b705ac26a8813101e35042248c2509d61b641888a392a1604161999632805f195499a853906b6541463240198cd60064242802f16b6006432886570a52009c5a98a61086e2cec57d816b08260414a8d8b592a1a1efc55d4105805e003400c8fb50cae1944296887f0a52104c5ad84371676126c49782d92b5236ea017c66b004e003400c802f020a076c5828a6b137a3f8436390db2b59076e2478af714ba074e0b58129117d06f60b581291bfd041600c86570ca25022040ce7d03ce1592023d455295100be32b86510a5219ac0408b628033003401384eb003200bc4988b53092619ac5b1402f805e2bec530892f02d6047c3de402f805e2464249866b160900be22184d102d612bc3b090db0cd6386424995ad11ed006600680470ca2190c00c8027005e2d8c5a98081891e10dc59e402f89aa020432880470c8618d42758105088217cc221848316b605ac36c8301037a12c41e8887f0ca2011c3218b5b0102140c0a1801909d600bc17e87130f8e4c8c2df85b30b5e1b8c118833f086238fa017c3d110fe140c113802f1b2906f65308651008e190c5ad80810c6a009c28084eb0eca1d8c38987c51be64c8c11385bf04b616ca082c0810ca2011c321938509d604145ad8a610c3e0aac0b584af0ec21d943b1878d0e261f142998df32646089caa54105810219440238643270a003400c84eb086e05ac61684af0ec21d943a686cb020a123c4de8b510696119a082ca5d167204a46b983f308cd020632880470c8600340408018808f00640a3802709d6003402382e904fa142c0828a39157a06f455d41058c6e0c440828b5310fa298443c89ad093e13540b58757059e462c223844503b6074c338410586220ae4531812902090ae626f816b08860b3a023c4eb0ca2140c18c81732142011c040cb0515f6123c21b8af6808f011c5b18b53157a298c18881290be9011e26a816b1d9a54341888443147212bc0948ee10ec100663288503008e195c29881a5028e13ac01380190572191c0ac815d010209f65258afd2d1a2bec13e812908861bdc37f90e50d921d44256818508ce0f9c57c40818472009c0068503063205cc275850b01010b3eae8913481030204a868b5314c2127c167816b0eb2049476e8cfb0d163d6a040c08114722af40dec1290379020618882cf08ba04a4531816b01021d7476e8cfb07de1a0a167cdff1c8237c466f927f076e324435842b9960a29ac5b18b5b158a05ac6018e01234909f655288cd1495006600c865104fa01ac857427d803219440e390ae84c718dc17441c780de0f3443740478ca2009c2758643008e071a0e4c16b09aa1b620e3cb0514d62d8c4de81bd82d61ef2023c6570ca214c42818501034a050c00c80e10ca2478a017c5b50b66181c14a90c280331fc44098849276e21fa006c0270cae194402382d9001a14a42988501034a00643218143005e07240de8b051496071c8cc8afa838f03446a08ee7209258cc0ac8333038d06f6013804705b2003432886570a5214c428081a50032190c0a1802f039213ac0b9814704c606f43f285bf0542178212dd0990682120a0dec76d14d62d8c4de81bc839305cc070820f0fe22124440888f114205aca4288771de20f8c77441438c6a01b403780d709060c7474c402f808e0b643288657001a14a42988501034a006401381730286098c0d884eb028e096c0ae81c9063a0c1c0178e428393194400681c904aa4db20e4c04705b2003432b86510a52140429881a50032050c013817304c606c412d827d054209bc32b86510a62057416c81730586051c0e4922f059e0c1417b83c905ea388473f8d291f8a0ae47b943c99cce340c7618d01042e44c217bcecb05ea3ea2167cedf205a390c7488fd91a863e4c15cc0ed0076085c908427d8ca20a54904425b808e0b643288657001a14a42988501034a0064013817304c606c431a816304b609ec24195970526315213dc27b00460e0c046427b84520b3c042804d2a8a081416d91431bdd096e0d2825a84c718d40d28d411dce4124985963302b20ccc114825b863a038404f87f11ded050e02380190ca2190c31a8657001a14c40d285290a020b640a1811b02b253e40d88d41209258cc1998229063a038416e880d290221b2114c0d1038f54440e341b182b253e40d89143063a454c1499321056e2fac99882668363056432a958905b6548c6b2813717d64cc400e8c6304cd050e02380190ca2190c0138657001a14c429484eb05b205cc0a382391dce050c0d8827d0b7e08a47538ef1205a49fc0bc830b0d5237848b0825b04c63f1413d8f6884fb1f94120ca5b02522c92114c23903920954130825d1aaa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28ea0d8c3072976290452484d502d63f8430f86c320e643948c4866305f222642df85f3044e12cc1e885b282871c4438987630f8e4f64257406780960064013801b004a14bc18c8067261a04dc0a18833100e20fc41e83070379050e6308fb480cf3ed4275804b0032050c0d8804b01aa0c64063806b1dce058c3e681a700cd050e08d88c7028506c602582e8828720cc403882b1085019e1759305000e38b2025c04b00ce10d431a802704b6588206bc5031d4502ee10285cf29e1019e02586510cae14a4275862b02860064013827d0fb2050c00c86570ca214a4275804b0c56009c13e95410e3a1c6c37c870d20e64c7c2fa8e48809718d432880670a06140402590492612424c2f182e104a9019e20984848097194432b806700961ecc13f81a719fe01bc0628a8c80cf18d432b86510a5a14c42d18503087a035c033831d090618241718d6501760a8206bc5a30c6a195c3288531087a14b4281804b0362050c00c80d101ae0c1416884830c120b8c7bc8dd285a3195c32885310a5a3bbc32a8e3f0046407c35f813302ce0c6c168860c86370c1c704430581ae03442d186570ca214b4281867880970b64182804b086a10f421b8d650176546c15080d1060a012c21a84372a360b6421e8d65017601b433c82a080970b6432b86510a5214c428081a504fe02ecb3d804a860b194432182d90362050c31a8019004e0c1413f841309d609f43288643028600640138db70be909fe31a84850906140467f827e860b0b6431a86570ca214c4777831b09061824182922f05c50c6e71f83950ce2057a182c2d90ca218d4304857b05c506c631a81b1090a120c28185010c120c14171831d01a2035c14b8dd2860b06c424285030a0218d4241827f087a02ec6b2806d0d060a860368d9522e2026c133427f8c12195c328853104fe0b8c15082e1850e0a8c96642a180da19442f0829522e234e48d1826684ff0c7414493e2836318d432b865100de104c34986c10a6209540d887f11519095632b86510a623b9c3c785e32286477c16d41b18cae194436085310d2618d4209850309d606c412a81a7222e0b8c153866b0db1095636086930c6a104c18d806f04aa1b0495342558ca2190c9c286570a620694013850302e613ac0a1801904aa098412e91430542399416d820f003a227c85283070b6e394c170837e8363003432b86510d8214c434980270c6a104c28181730636050c161801904fe06940d88e0484ff069c8c8813301c6445c07f8cd71bd637ec6fc8dff029a085c13f830522611b0601386350826140c0b985210d811b660a18019027a39b498f46c1a126412421b8e3f0ce20e540af8eb10cd60bc2349c6350826140c18d806f00961a0e0688679852a374a025c6550c6a012c2094067887a10dc03344138cae19442948481086e114c71f431b8cae1944209831a8beb05ac5d68129152d16de19291c723750206040855e84fb0c1ca5d83250e3a1c6c3629073221609ee7f08a9683b705ac05a41438cd6050a0a4cbef19b1050e013814310da216c26a814902f75a2443285b910a505263f88416828b16e458d414384fa05ec0ed81430cae194413d85310a0205140af80fd01c2195c32885310c6a009c118814904b616d20a4c6550c0e4ccc2a092e6828b05ec0a186570ca209ec29881451a824124b1982cf0a82424a0a2c6550cae194413d853102f6076c0a1827d0a0205242fa815b0c6a009c338814500621154a9182b72686120c2a08391212610c42db9355046219e42d941458cae076c13d814904fa1944298817b02861404338815b0c6a009c09b8beb182e4cc401081450c0e4ccc2a08679072210c42db82310b65051628080270d06051413382311b291a0e12d85ae8cf305145bd826722a6430a32eca51091e29322fac53b0bea548c32e93310ac919c60198023026d197631a8c1708aa548caff84828beb3504824812d079339f4167427d85e2052213dc17b0286052413d81a505e109ee0ed817b19fe194485741db82f618d432b86550ca214a4b0c8fb52bba42ac242841301c252ac0ed82e3052e10dca78839083b7081421b8e3e82f7052432b86510a06540c17841498cae19440a485030a5a5774aa14149829218d432a94f902f611246a08ee720920a0c167951126662184355417b8ca2195c0a4800d0f66009c0b98239026619746fe809503b63374031827b0a6238d40d380ed076e445c07980ff1c5a000c712818b04ea00e40bd8e3304fa096470e822d0dca463c0a7807a84fb389403182391c22099c10e85ab198238f213dc65d0266148470341db826619748c88e06829318d432a82d90792076c039827d0c120adcaee8483029214040d880e104f6058a039c01b004a01ac039414982c205240b243c98cae19440d2853101fa059213ececf22a24c820edc635089235047739049261604b41678fdf1b61006600c81db04fa14cc013866b1dce046c8248d4107920af437b870123121ea43388d4f16c6223c2fa4671a3762c12299c2a705520aac33843c984fa076c00c853307920a9c1548671a58e2a921e4c027003214cc773811b03b6102487683c9160216e457c45338fe2009c00c8ee7023619ac0ed827d209235048d686f7231214cc5b185f5911a05ac46182cf296514ce00c8ee70236009c0ed8409055646b437f86c921da) (ReplayFast.packedGroup 6 0x17b41dc80ed09e213b425982f905fa02641f18438809703e425540198826049c006802705b2044431b801926be096402581ab03b63ae2025c0190826009c12c800d0c6e049c16c935f0222012c256812b276509660ba811700660e52095c16b028e3ae4733815d0212050468186a900761a940958443128a0f645324019824e003401382d90222096400c84f79522122c543401989ee122c53083070032072227bca6512fe0c1c0e484eb090a0e2454d85970b6d096600682d9022209644a28a6484b30b64088802704b212b64a28a6284b3009c08882d9024e09640b58d9f19490966543825914c1104e093800d004e0b64088804b148628fc520848b088605ac1ec43958c6a360c0b980dd033a3c140cd8dab07210c16a8880370a924b1a16cc11b0cae3b8c182800d004e0b64b4581110556012c31b812916aa2d4c43d887f157605ac1ca948b04fe26b45ac85970c4218ec3cf870d0ebe0c6e17e831b1d2d0e5608882d9001a009cb45830502522d545a9839502d613bc8be84b0872b0f441bfc8b9267d0c6e1e882270d590c16094812705b204445ab82e19af626b216cc0270236044432b8ee302520b644e7816b2cfe443a16cc0270236044432b8ee302520b6412a8d7b17550b66088933f05a30744aca42b98c42165c31d42a1860e16da13fc65528aa4af429c952484b313bc5c341118236195c77181108287047c4914121804e00345938a5514a623d42778e9b0532145a088c111004e0034593812114aa294c528844302860d1c231874b0ee222920a1c121001a29540138a5302222c9c31b814319a24af44ba8a590c42165c27790d68287009c0068b270222048452a8a5314a2050c2dc8a4e8287183c8f286771f360d3c3d084eb149a4b24242838914b10486094899f0222009c58e800d163e09645848121164216740a1863e84b341bc0a1c7a70eea2292090c85910aa012c056865528aa496429d95248223195c0888027001a2c9c08d860f0ca23b8c13f8b1f163a04843c587fb0f820a642ee85bf2c590486006827f0236195c7718121164216e438741218096046c32b8ee3015a18d4013853b0ac2096445c85b1083a096a025c00d009604840a1827f891604a452a41438cae012c9e581108243195c025811b001a009c7718b1f163a13bc32b804b02220b0c09041118236292c0948ee315f5012e006802700960b0c08d865702223b8c4f28b5516a654340de4111804e012c088812914c605ac0a141bd89de07220a1c62321d646dc3cf4111801a009c02586570221049e32b94708223046c31190eb0f4e1dd47718b55114a2d4a025c303271e0c0c15886230472012c386906b226a0c948f7871f029649fc38386a90592458413c81b90455019e174816080970c0c7a04019951213bc543400d804e08e4285800d0032012c335814302220c0c033811b1dce06f4093427b8e1644d20decf410e1a06f489a4243883a0f7a0dec2b10c4643e40b582432d0a231c68491ee824f046c77393850606194432b8319027a0b640b981b1152e20a45478627024e13540b582b908c2469427584f909ee3b64389870d0a52422468987c70c961c7476d8d932a120c9c1f480e704ee1b4a0d8c5f52cf9019e0a18019022219ac013806729762a5c0b591a50e221b2413d40678286006408880270ca2195c335817b00ce09f4275940882f70c0c73140678fe200640a1811116960c0c02583190cd6019c32a817b036216742d082e914ea29dc7169455257a18c429c805d2a1e589a0d8c00d0032050c0888b4b02f6188c18182b10362126caa091ef0e3a1c7c38687071b0e0b220d8c019028604445a5897882f7165ca8f41118286194432b8019022211248248c611451044600c81430ca2195c33581110362009c033830902f604cc16c81bd09d65864731848521561fc484c8c6c837b0064463814283634e9c52d417b8032050c184866b0222012c18c82e91c59044600c800d0cd6050c013806702363b9cb4693850612189c120811127ca198a088c3090ca216fc08884eb280e4bf2088d23702f6195c32885290b7e10dc21a8dd30cba540c08841438cd6012c00c800d004e050c0d8811b1dce02b20d8c0190096009c00680670cd6050c51b8ab50ca2195c30f8aad09aa20dc0de8529036209fc2db86630b7e10dc21a8dd3154e540c2d0849b11b909fe013804b001a00643358143155a194432b8a37156a06f413f84f909ee14a426a82a10ff60ca438e871f0df21e8416091bb03a215345fe8565266a158484993ac85432ad415087a9237610dc83385a1130d0a8651b8ab5155a13543658701030a0b04150879f2376087c4c342a19062010c185823901ce1b4c0e88a370c2a1e2c2dc933f17f909fe26a81b104fe4c8a0d8c7c7036248b213fc5bf04fe1c74a12427f8c2a135436286f90ebe1e2c0c282bd0be612b41f48aa8837b00640258027001a019c3358143146e2ad455684d50cae13ac281850127ce06c499185bf106e374a0d8c6150f821f0c37c874b0f161e8415e82c1237617cc0e8854d17fa159499a83471566119c2ca8aab11aa2a9a0a1c307036213ac0de827f10562bac26a816b028655da13fc307037a046c773827e837b29040e48a48836306c408d8ee7037a09fe0948add04ab05acb3e41bd82363b9c32b86510a52292451f848f086e)) (q (ReplayFast.packedGroup 6 0x2660888019001646b438087a90dee462400680272d160aac87686570caa3a1c1af8ee306ae1a2413f827d03962d7c445809902d624d417c83010255072e2dc93f510ee072c5a7427fa35a1c043d486ff0d920aac8768623202a1fc424f90850b7209fc6bf892c84ff16e49fa8b4f046655ca13ecac10b722ae20e9c00d004e5a2c021811100160aac00c8657235a1bdc8c481d3089223544378873167a05ac04c82f912563b8c096812f1cfa11bc1678311156d074e9fe91ad0dee462487282ab16a605ac18d40438222002c00680270cae010c13e8b3f16ba23540e98b5484fb010c00687cb0222002c00c8027235a1c043d4827d02d62e0445b8b4b15ca09fc5de82b913b109f6088801904fa002a021c11100160064006802700862d945dd816b04fb46b412cc6f7231255da021c1110032003402196951361010e0888019001646b437b9189008616e400680272aee05ac5cc40438222002c1558019001a009c6a7859d299243b2005c1110032183c00680270cae2c9c005804308920964a6e90ed0cee084455782a721b611bc96382c1068e074413e8b0d11aa2c5c59693f3165e0e24999427d8b2a166c597933516590966005800d04b22c3413e85a113410966021800b02220064006865711aa0964596427d801a002c13e8b2d0b722c5a13ec04308920444006800b0f96217c00c865708de0d8c29d82cf2a02353a108c60f19b5010e00680190222002c0138b27163e4ea4328821104b22cb43878043267e496412e955484b35a544d042118c1e1e2c33b879f21b61d3416093ff282e07441a385651659010e2dc837f1659002e013800d164e044400c804304b2002c2458211274e2aaa108c2590086009c00c8111001a2c9c005848b0ca209f45918621133e0ae42cb879f0f4a40549cd86f90f0a17c414c82c1042215cc2ee427d8086009c00c8111001a2c9c12c800b0916215442c95370c6e09fc4cf969519a109660218027001a2c9c088801927fa2bea090c3332a89010e013800d164e044400c86570caa010c0908259117a2a9212cc027001a2c9c00c81110caa195c021812127122124422823905860964581862127b643ac940879f0f4e14cc36286b70eea09f448c8549030509f60aa815102fe061428c80ed007a1a9c1f787aa84b3195c021884510921124771846f00ba072e2a082ce8307112477196331afe0ccc2374121909221142248499092a3b8c237891915ee0d1c46a835715f22c046bf85b927e653745818c931549010e013800d164e044400c81210017002c19493bf0e3a17b497b400b8ca20a64021800b05821bfc3ba92190a31002e9c4828504ea153410f818321d617b415e86ff0d921dd40bf81851baa444428c818b08020fbc62f800b0da1060e3cf87a70d8a1be43ba81852c7214641f786d080870a1413a9389047218fca3a879f0f4e1b143ba817f030a444428c818b0086039c20083ef109e1b4a090c027001a2c9c0888657092a0484426818311aa0a6442988650b721fea090c6571dc6126424a81cb025a0034344844908de01740138b2702220064307812105324e7c194871d0e3e1be43d082bd058217b43c5863b0a9a096446a8357060a4f7a12cc05d04f9048632b8ee3093212540e5812d001a1a24224846f00ba009c59381110032183c32a8121064a1c7438f86c50df21e840c29267057a0b0405185ed03a25a9c31d82670a9a096413ecaa707922c3a12cc8d506ae4f7c6bf962b2b9e58ca0e5c44908de0d1c48d88d5123a24949f987f7124d060e013800d164e195c04f809b0fe2213413388d503a2214c43285b90aa9048618084490cae11bc77186550256419c32b8ee3089211bc096805d004e0d5c6bf86512aaa08cc38c41118032183c00680270cae1954a31811102422954525880914a620340c18a5108923b8c096846f068e072c24a8a4d11aa0d5c5278a571afe16e49f9878b0c96296438e86cb0c620ca40c28c65039a39ba0e5c259064a4e3c3908a370eea072cb154259901a2024180812b2b01072e27591108307122c74788a48243003401394630032183c0908a9102d6072c544844304b21b0c3a487af0306119c1f98a7e84b3009c00680190242072c5488a89088605aca31860f21ca362425784eb04fa1e7c36282590f1509f616c827d09090b6631b935f1d2509f61c48a9b057225fa12cc18307d229fa0e5c00d004e0484548816b104229943e5811128c6195c32a84491dc604b4237812f03960964382871d0f3e09f41678a43056246d44bf427d90421f2c73e8fdf15324fd454d42598e1a1d7c89a82f9148617cc9198ea283b7440c7f041cb90421f2c18083030256290a090c0270c6e00640908a6303b6072c275827c83971124b158a4106064e3c19284950e3e120453887a10c62072c54a93f51525076e013812114c6003427b894482430034013946300320482095c12f089218d4b1982cf0666181c7888d7e824305ac3078fe10a1e1b0c36586c921ca1de4390954109de12c428a83e314bd044600680270032044447a88ff120223dc0b5812b28dd0446006811114aa12640908a4a822300340138019022229945488fe102571b243909540822300340139463003202646228a6281331264307816b1fc2143c36386c30d961e8435a90e523121de4875863f02a6055488885190bd6) (q (ReplayFast.packedGroup 6 0x6fc03581170fe20cf41df837d08264ad42bb813f2a450df60df90cb03dd0cf61df81bf00d641c4376411780a206fc0f78445022e0cf404e809b1bee39ac0bc8d8c867b0cf414a9349037e014409f806b256a2dec2bb9522867b014409f81bf00d60cf41f4820901a207bc2ae9524867b06fc67183bf00a207bc2ae8d0e8283100c2174117888a0efc8488393037e045caf6911b040e578488e8ce3052a051c0a08f3b2476402a0a0c56700ca0cf41ff814106fa45ec1bf8e231c560f24722437facda3cbc91d8ff4867b396481790612cda10346594117888a0efc848839300a204fc0df806b0586045c72c905f2096052c97a81ef0d621cdcae290550142555c19e837f072a56e208bc1bf00a2045c8d18b7b2b7207ba1e4c0ef17b5045e1c985670792045c0a0c6b10e6e4a6208bc3e90aee0b0c2228051027e06fc03586a7028240a40a381ef25ea045c70241419c1e3d14084814b02810f261f48577040a159c1618445077e0e4c028813f037e01ac79d904f1ca203e491d814b03de0d6423481171dca0f240c4914f0d621d1c39b904707fa108a1e4c0a1083a0f7c19e83c888470424827814b00d6411c2329051084611f40cc8d3908ba03a46ec447d9a5e5a646ec44658296119208bc359013a4ad408b950a88d30d640a58633013e16ac19e92b52a16411c16e811707fa3de47728eaf20a21196254850d16c1117694c8fbd2046411c1fe847c888b45e4222815b1e4911161df91791e7642447a183ff00a204fc0df806b0db657848a391f51e2a0b0c06280cb01c6368c8b88093088a041c15b810f022639cc75d857d03123d1c13b9164888b4ad40f743e987d2104a21cc05103dd104e028924887d3432c1df92bc87c716e443343d98a9208cc2d843c980da00dc104820708b248121cac41d16f64b7422c857c86ff57b48d1863325d10c9e85594f08637027c9a742fd81d6088c37986f085f303949a942f78a8e15246bf427f85ee42aa007c00f011909f6029836c84cf137ca064259812e09c439842419322265c245898e81030204a2a92b4836312fc826958508e1051630186070b0904460888ba70b7a28ca088c5bb0b72288204cc5bb0b72259a013c5910a6a586a00cc1d10df5003615b8118801700340058027261e044413f80191662195c04c8241023609f204ccbbf02d60964ad640198016009c987811104fe00640948099024f52ec59540998032110c04c816b04fe04a4006800b004e4c3ca338615024e1bfc38086c90ea2192c0c2846707e62c6a093c27f022202640b5800b261e269c00c812908b600340139467024e499c15e82c1156a0a9c0e881dd19a205143a987230d960c94194818506020a6405182672346430a0a2c44308ce0d1c2b2409984fe00640058027261e300c36386c321b6439465295ad16550066006800b004e4c3ca33827f024e195c32a82f905fa269c04c892905e2047c0d882bd21da1bfc35b8019162223540a28b348363112415382a9156a18d435540998cae3b8c08d8027261e002c4368111001a09fc09386550ca202640d842fd8caa195c0068127261e0444005802704fe194415582fd178a22ec4ee831b12a60264575862903ee0c0c16c431b823e52ea04cc44901310bf613f8255022102660908ee3013211ba17cc1110016009c987827f175a095459242d9929e0c92088c00b001a1944088878f16cd044608880270ca2002c3c78b628223002cb5282d916b6195c17c88d5168a0bf45a8842906b60d8c0938b0502d62db4446888f04fe009c4db8111126e04847718ac505d235fc09681f703ca05d475f8ed120d24d1435f826685fb002cb5282d916b6195c74342f980165a945b582f90b722d4217cc00b2d4a0b645ad812700162db429a844904fe2c14155800d004e5a2c30a86570cee1e0ca2842d98ca21e3c22d800b001a009c582816b2a0e5254234876084ff4c3c093800b0ca2009c006946314d6296c54b816b04fe2a5c54e8307059e1c743b887c1064e145414c84250bc216fc606427f801a002c0138a9709de2a72093c00b001a009cb528127153a2a5c277800b2d4a049c52d8027152e05ac535800d153a09fc7a082cf8e1a1d7c17c85f320f509fe52d830714d5049e00596a5024e2c140138b6302d600345b385c72c821b8c11383d11be6439c9ac41b1a74e2ad2093c0272d4a002c13f8b2b001a2cc40d881270c2a519c16786ff0e021b243ba864b030a429c1f78b1a859f0af415382bf8a8235f213fc12729750906ad38bbe8363049c006800b004e5a94a3394bb16622cac59281b10e3a1dc419482991656194490c90a68363110c30a86f90e961e2c1608467068e154495e8b34824f002c01396a5024e06c4120427d9dc62eca13dc3d12c4104ae181827a8223047c8d694b90033125ca32400b804e04ac02181110016006413e849504fe33e2090c449024109fe1c982ab0b2a16844da89af02d61944222933503a2097415f85dd0dee16fc330427d8256010c0058111003200349da85a11361074e3119014839744248d6412188de58cc090962a8257006408894bb0015026634484492c663a8c09583bd266e176a021c1110032002ca5d80430222002c00c800d004e5a2c0e991ad27fa1bdc38091890f52072c04c8b5316ae05ac9fa8df308ba2d620e5d1ad0e021ea437b918908c9) (ReplayFast.packedGroup 6 0x51c3b047578de21d5c158876b0eda2cec26f87058e0a16e459c47058c1e105c2c7870516851db6285840f8562188c19285b7118e5a148f7812b05b21c742c7859d081e1eec0b5870d09f658943b4919322b91dae5a082b10c4616dc463968505b215b427585bf03ea0c9c5c547618562188c19285b723de0b6438e858f0b3a1d763868d868eaf183c5878b0915ee137c3a4d2370e8316e458342cb959a2b2426f8ac70b72105c2ce898a85931bc43a086230eae43ac3cf879d0e1a1c0c3b081470e920ac48d2962505960b240dc82790eba251431190eb0f3e346ca20822b236649fa3b0c6f1063255723abc7570e811d769e58b408eaf3a4c3cf870d0e9246949e5816702d655e459e4749a7962bda3a0caa7128a2ada398cad1168a1c66463812b09d61c460b390748e1705ac26a870a8e1f57b4a78470b8f5e46248d247058c4e1e2c87787050f8213ac16486630de707d42df83268de3419c55b906706222bda374c4b10cf11b9e1a3811b1b691b8e0b58b828dc3165c5c546d988921972369c82717051b0626a84e116e11ad626a8b0a8d57138426d8b728d4b032c84f41a7819a03740d346998d321a941f283e11b851a967fd83eb1b8d1a666e4900f07ce3ff209fd45f1ab10046008813e85270044149431b80220c6a1bfc01106fd11160088444872b00441ca44138022104a1f4c01107d10f2600883c885ef004417b41838022060a182c01106091a4e0088c648d1300446e94683802235fa017c011005d020600880808453004411440478022011a33cc0111519198600887188cbf0044370420f8022083a14fc011053d197600894d8818700440614629802245b22fac01118b117b600895d28bc3004437345a38022542a2c8c0111cf91626008965a8b0b0044b03458180223af22bec011129915ee00888a68ae70044aab453380225592297c0112a21145e00893d68a1f004495a44f98022489227bc011211513c600890b089db004473244bf802234e225ec0111b2912c60088c86895b00447bc44ab80223e9a254c011215d038600880e0886300442184037802200da227c011089d127e2dd8a1485f3047c98c42e58f3e4fd2140c59d0b1e2702059c0b3255e015423a426396fe537c5c641d38c16071e00886e8818f04a45bf40738cda504a037c103243501b614082f880d70cb41a940298efa56ba00dc4e30859004600d8dbf005201bc03594e7002100a600d807305ca00a49e687eb102a031c01481dd112a07440e3806d00d634942b093350c0e17fc44b82e30b2e1884a3940c7803601cc40a82e5279a00a43f580c7112e0ae43cf86f92356212a063c06f00da1504a4840738052031c039930f1135036615481d2816f02dc03d40d59fae35b2063c01b00de01ac1748641079a10dc06c407384c6006e24f87b1018e006c03987e10fae03542739049265223543ea83470fba1f7a06ac0c7003601cc34487d680e701ac24f816500de01ac2428cff079900962dc890a803701ac00d811b02c6116c3e6401b8f62031c22d801b00e61f8200dcfb509d601bc999845b00e601bc0368025003604d47188e1725fe1f7c2b8856f2715031e0358bf901aa031c934449f893e01bcb1984a900e6127c0379632893f00a441d81c700d6127c3e9814f02364e9c40a44a980d61f4c980814e893f00a441d806b02c6046c3d893cd0c46071c036806b102a0aa480a939f29ee41da23fc4e70a51071e008886f00d610dc0e3447d88fa11fc5e6859f171d11fe2cc8593171911f64e189e70b2227a223bc6070c0618242c492db286911762d785b5052258120e2c1c5057a17cc458437d8b7e530a149c61b2a0a11ac63241178a7e06fc2b04083810611dc07e8117040f013c0464117810611dc07e838f0b0215fc23e8117005a0074068845c822f020c23e838f08ee11fc07e806b022e04fe10290ad2b31045e041847701fa023401092d1001e045ca4c90a908fa15fc23f85810902115412f8db5040e036c1498177027e46a471c837d200111fe23b80fd0332415a23ec08302c111de1c7857f00d6177c07d8287011a007402784772116058223bc57f0bbe31e407d808d009e56648a1816088d325aca2944658c9a176a22ec06b0f1200dc070845524850dfe04e9380827f11e409f4083810615e42bf837f0b5d0e465e184ef17910dfe20c8d308107020c1bf95ed05a647721bfc5790afe16c21bec3af0d5e11845be859d16fd020e1bf8083003e0074968815d02b6003c08b865507221174135909902ea30ec1be445da5a2420432a800f017a09b21c8c6530c9a15fc6c2841908fe141c90d85dc86ff15fc04680fd01f6177a1becc13184e307c0018c1b2c3a303a08bc00f00a60efc199808d019a045c1c8413fa0363fd432f901c822f4cd41b4400f80d601440df813f022e023400780c5019645c4319837d0af20dfc199829f222e1b9a1bec051022e023406591710b8e014408b808d019645c40df837d001d115e25e841b0681111631a848326661824209442f87fa0f9421586990155108e2738476882752ac7a74117822e06fc20983c1266657ba209c117037e0f148c185df06fe465a1f4cd7f08e50d56230804906a90e5622c839487931fdc22993ae872b115c01b437f80a207bc29c95ee867b12142288508822f42440df811719e22dec2ef411780a2)))) (q (q (ReplayFast.packedGroup 6 0x1c3418387872ade4752255d2af23360f3a223c00f079510ce413870b28b104e624c90eb0f521c8c3d38775027105d62dc95ba82e7209c83a84e52c460c3c0b240438fe2010a09cc4db2222376c28c93bf064a13d427980ef06161a6c2de9180808713b42f14011808616fc008861f027205cc2cb8b692d0a2cca0b9c1390c3e010c2df89a32d0a26ca09cc61f008616fc008858f0b3a2694b4289b48087004414080730086177c14c8011027215d431a843302e6165c5b48db7166505ce4d18db7136504e6307858f0b3a53344da86af2d3d010e021830100220a0421287f10c3e05cc2ba8635086604e4b15817509561d5a219c4eb09de097c4ed8597178105ce307858f0b3a533435796a71369010e0088425008605cc21985870aea160c3cd84d9272d10ce2c7859d299a26944748c45136905ce0b9858f0b3a533424c88e882e7161c24c8574827304e40b994cd04b64362218c48b0b9e4c4212dc58f0b3a533424589d4827315e435a857481332da42cb89b280870044140843b008606b43f884330c6a026434484ed0bba193409c850908a21b84b04837504d904e675190ab1a6216ba04cc011050218d42c0861f0866109409c84eb0a12114424183bd28b210c404c81738aea14b486c848b0b9d04e6008828108663a8c85595dd1a62430c8d185b4808704e40088281087610cc63a87f101b605cc31a84470086145c283825b09d2145486186070b5d13a605e85d909d258cc22483832c1630e429790c28a2f18d406d81a12c56097caee914509d2430c2ec8515a34645c41324447802218d406d84470a2d10c6307878b0cee1dc486d85150a9905d6468963282e7036c008843082730044140843b26c605d40b9813902de1164370c6351886120a0bac19d02e91abe2c7859d0b72272a0bac6351d46097c22a81748bc313845ca45cf8b2e274a2bac57513bd161e473859712b5160e5d2859713911606a2485798b1e16742bbc4e1139515d62cb8bc68a9b11a4a668a9923562cb228bc2e30c1217f430396050b6108be11785970b1e302447344478412468c2a485b088631fc416d8209004200d42f0428198ea0a0463a86e1137d0f2622584e50a850e3e2e6838f0b050e1e2e385da828b186c225860a8023051413e8010864f186c22785a284fb0e2422486ec840b10cc21d80e0828b00440a281ff8c661fc41c48431090a1fdc999845508a207fca48919d040606641e4808502be305c1e54145802218cc0a284330b9a0e1c2c383270b0505160088389028a1824376414580220e2413e81450c6608142c186330c6e0bc416e933708a21bb2102c447040a0c9c00842058022111c102827d0c6618dc3f8843b01c2067c90a44478c66004431b8389268253a2193c5790aee0f349f490cf0bbd09f613e801085ab002c13542b18c9a178a13ec3890909051600884370fe20e241e683c50b024fa413e80350889020eacd851680df5aa40af4011802201bc2df85750fca13acb15406f802218dc16b87410eba58aa008c01109d615d403785bf0fc901be00884eb056215d422386370c3e3a4c8128b870f3e1be403782a70e323744668808327d501be008863303fe01bc0a241ff8c0a11e42c1406f8dda0e3c2bc806f0c15051600885750c660512008c5c70021020e2a682ba80df11943f8864d0bba2f5c0374011864e0b5c3f885cf2c8a121404181ff05aa059400884f12bb507fe2e782d7064e1214041857505625914223836503fe057c8ba85df053247820ffcd0b03fd173e2ba85ce83ff40140ff91a11ed905160a287308b9f0d9431b82f11ffe1abc2ce85a1127a2dd45be874914e915d631b87f105621dac224876f0eba173c3bc8d690eda58cc2ba877d233a54640cc82b50a5e0fa4341805302bd1df630d8827025e14ca3b6c4490ef20bc43b647798afe1bb23b6d58305b51d763f882d70eba58cc1c7876d040a080c04181830d06057c27b87568edb112431987f10eda53c40cf854503061394a5a475d85ae11243f882f10eba1bb41c785790ef2193c272957f0bb51de630d959b0b451dbe158876b089218cc240476b8c6e1dacb32859d13751db60a290c28ed716842cd848f13a51d868708530856318cc15883168ebb051499047578c9e17723a4c4dd286d1d066a0836920911cc6275903488eb1a4c23a4719949a166c52b46e389be50da2c3c5cd070e161a280c44b0dc510c63f887f70712181424294910a06140410280e10862021ca4e42518b7a0942385c3570d051c1610194908dc7186c60846b589b2135c5ca465d871258ca296cbb519122a7a268d3bb28865392207c4530cb90b3e26f84e116dd0b2e188959f09de05ac16787c08593134422192412359031e09f8b11168a2b445c6861114f2031c16485b916f1031e06393a685932b443858731170902262738088856313f412f41c98c620c5a09fc6f105920b2c09f81c90562103c5a08b3f09b61c12207c6b50562188c19285b723de103c16c871d0b1e1674622875c8393183c5878af7161a1d04b53413f85961bc4307866d09ce04fc3718b410a5a13ac0e48089167914b6273866d0a5a14a459c92c10b721c2c59e46e38a16103c35ac12b0e321b8a09fcaf7161e231c3a484eb027e1ad2165cacd154e2adcaa0860f0e3a2b1c2dc969285931bc416482cb0eae54dc49d948b2cca) (q (ReplayFast.packedGroup 6 0x82a33cccff0cf115d62c88574909b0a649fb483f852e210a3fdc5ff0c0220fc42142638ff6098a425c61124dd212651380a9172d21161198806901f030c2d8449f901e127a421d3c92b06131a41fc297051e16c20e3d23f038d20f62f487e08d731ae40b6483b8b72192a41bc91d0b722492419cf4917e920c62e38541292d0f26a2f83c890572f245798b6b178613bc46343fb87f62e6a414c5b90b7628220e3c1c7028920765a2940515a1206eaa096850e3a16fc38690092b71205646492850b5d1fae68287eb1e3115ae2b6856b1f1d204eb32966126f5203e088848f101b20342dc85bb1435127e24f8b750b7a285a403d68704c91fee3fd8807176d203651185bd1729202626f84d517592016a86830706122aaa401c8a3100a200a403c34b069e2e9a3fdc34d069e2e5a3f5c39b1e351f8630890b2873f3fac1cf8fee87bb00cc27283dd1b091f7e0c88ed48fbb4a1428d4741a0920ccc3a047db9fb612123ecc40b0b111f5e19990c08fab146c94183ad8faa0eb41dd83af076a35223dfcd5119ca34ec3df440f8a824df4207803689ff0424ae48d4687e30fc427f8e468fab0eb43ea83b10752357a3eacd4d076e40f23e9c1992339125e24b87cb91d6125447244978936125c4f143ad8f961f4c1d583ad1ac51f4e6ae83b320bd1c3e2e3870f2ae51ef63de90188f9b3e1c0a68e788f7734d43dd456f8f9a15b42b7900c8f9b3e042b58f8c8f97410481d83b91a951efe6728d528f7b4cac69f47bb9ffe34f41cd90068f67551c16f45198b2214623b5c4e10ed51ebe24791988edf18ec3d0876e8f574b44136478d892a521a3c4c48b2acd09ae04f809b04d51e0e33693bb236253923bec0ed00f51de647e848b12011c660ee941c8d9f047c160821d02a9145629c8d7c88fb085c38c41d992c65ac40ec89ec83c71b3c0f142818a7214520a0c28108f903be077814084af06fc12b4433a47e10ca281c5032d65154e06685528ee304046ba424b8c2a092a3b7c6110ced19be3168956807b00f433741f989c207e23b6c277133116261d395fa83f7188c0fd458588a2150a12bc02104ad15f63f8857c8aa7034c2c44537ad1216121a4c3490a6e154a3b5c4d514f91d8602e836c8ebb173ca4f94a28db31b64245849912211d2626f84e114f51cc61ae85648e3309cc50e470b9532122c54546ed8c46188457844778bfa11da2f0c4df0bc11b863118a468db3244c2498ade8aeb143c2af44318862268c2c789a4886316742cb8b32813302642c7859d1369096e12d8637086215d235ac507212915d6a6685748d5f529c54484dd14fd1a6e26f940a8d13138426d89c68b9f18c495145cd89c22d32255d3390955160e079826887930f24413413f8c6e04fa2c0c503184915e64c48f168a9b186c36c452da00e0e9c69e44f58d063b8a243c4e109aa2b5223ac61f0cc5111e37b870321a90e3e2968264864f03d41ba40bba34602ea16ec44725dd035e22486190fe2324c06b413b88aa15e206bd2bd01730d6c05c40bb84120a1c13240b98a720d8c1934047870a0202008c01101721fc432f8047267d02e609d866d002218dc3f880b909ce563406b852f071e515422784750176178c1788343240a0b7205dc011027602e405d858085bb097416e856088eb1a0c996438f827619b41c791e30bc602e4273876081af007c1b180d709e910d626a84e117390e3e09d8011084a02e427380bb071e0d1c2b28d2701ad0e3e30785cf071e4ae4a9c8964871f26e42cb8b7681af563430c87f10abe18142ff8474817710d421e87f10a7202ec070844901ad02e6008813b0cda160ca2a838f0bc60a8c24381e701721a2486985730d59121e99f8010871f04ec2c18011071e19b419b87f1087a15342ee9259250a121c061454d827610f400885d70a9a02e4adc454d827610d43f8858309da00441c783370aca424c243438f80220cdc33685390a9a17341c785e28b9b004495e8333219617343f8848709d9173e30785a10b2a25bc95c89ca8b0700442e786350b05173e99a91130a7215321c7c539017618d41c787f1087a0cdc2a680e1071a121a1c2c6190a76548a14fcb470b7a282a100ca55060e29920ffd1a30401011e31a86190fe214ec92c9523008e182c1b0952923ce34c420e85b0827704ec14f80110c6a07fc9238385252907fe09d8011053e1fc432f86190c6a4cfc344836106b2157429981ff010251542e784551d46430c0cf94b48d134964008438581be1fc432f838522e21214ac190c28b9f45c48d18b7b232e032cab6852c8b0f08245bd92ba83ff0d641b087f10c324cfc2ae853325ba54a209dc1ff00220a7c95e93350fe2197c31b813a83ff0a7c00895b303fd160e19b85150906157c199854d8abe3a042b0429f853e00442a68581ab1a11242bccea32a8a58c20cdc19b245d153614f80110a2a004419b855f0ac2017c1b3853f866658c229ed4b1220d14b668b82688a3314bc96342dd8c0e0b7227ac7f10aca15841b1859085bb17fc16f84f505b9145e29f86828a2b14f413f44f5822e551a16bc0cd18e50a7e31980110a724af499a805f0c321fc416b958d089258ac299852f296a067c14f42d780224af499a805f05ad04ee29c86330c321fc4a91813b29d10a7e3198ecf053e0b8a16bc367066e35a43bc82d689d33a4c3d487230f3e) (ReplayFast.packedGroup 6 0x231c9d384ef023604944138b28842351b40bd933f165a2554165849f177506f60bd933f15da2ac462281bd122a0b2c57341e3945a27e49d388c7023613bc41383fa836b05ec99f91bb0f521c8c5ff832482d3060408e81b502d200440bd933f2892105a0b4c17b267e51240b441b582f64cfc0c0811d01b216f44f98a57036a076e00882a0836b4cfc0bd8a57148a04ac9e7816b117a0b2c549418181b21a241a140d9a67e05ec2f080d9125e060406c933f02f604742f082110ede0b320c0c0d9267e05ec08e81810bc224bc0da41d5aa82295a06cc0d9023a075408e801102f64cfc2f091bb0f3e1ea436286f90e961c8caa08b2102522fcc9f741d580224cfc0bd81d4836b105c3f881690ede19b43078ae1233204a4247864b0cee2b34380874d086e01cc93d93ef0a06478c2e48cbb26ad05a63b78a4481b306040a3811d02f64cfc2de81db01b2084416683d316422d2c092c1250552188c181812b23de0b6437d81691a8e06d410a81e30d510f4e31b9199102620c412d42cd95c2322457640d984220b34644812901b22bb2166d66b15c10846522870b2795076e10883d3001605ec99f8637059a076c9ef86f70e021be48c487a90e3a129cb1e8b21284e10c406344a78c6e2b848cc848f018e218457885971325076e5228a570606129c0ed8a92894f19b400d888706323062166c4a702522b845908303059a127c5d544a7948a295c18182cd1526127e0b5812a87a705ec99f8637114e27cc51189f90dee1be4336919920e61c7424f843709a10b3600d831900c232ba108c17b267e178410882cd116e04a406c8acd10c21bb480a82ab15610b360bd933f101a2b8400586230c761e7c3d4870d0e4658f4590421182f64cfc52289f30c46002c31d879f0f521c34391963d14ad060699f817b259e04cc31b821100220bac0c0811c8423047499f817b116607561508a5683032ff418c8e2c823b1a6c2f4933f02f608445b2811d03aa00440c082cb80161124272882728b21614acd812d108a15ca0c0cac103022c020ead33f02f617a4580821116ca1a6c533888b03aa58ccb1581b1001a046c096812f19f20c1424a838316810036b159633089236d4413800d0666580c182962106be55120eacb0114ce2b043118eb50236209c0c0c2cb16bd047699f817b04222d9434d8a670bd2173450785bd2baa0044560949b14ce004456082a90c4602a42de81471112183c08d8125023a36d4413834716be56bc325929b03f2436c38386cb16820f4ca0e818103aa20c425382cd0ad22da2108d33f02f6299c2f4861b1dce139c08d82108d374cfc0bd8a67126a047c34d8b65093207ec560801119f22c0234dd33f02f6299c49a811f0bd2186c273821191864cfc0bd85cd141e16f4108801129362b022f4d33f02f617342f48b008d13002c17f45e994ce2d5c09493a92b5a123c3808b410f5220c45b482b9136510261a8846682f724b4204869b02f61db400888291ef61a242f448298022511c53f890b290a18844368a828edb102434d892d02f600448dd879d0f4e1ea483987750e4620a4498883709ca1db4aa08d7b13551db630f8af9109e214458b8b1527360c94b1688a5214e0c3424a876c906f004441b9471276920de429801123761e7c362861f267e2be49cd82990c92002c132826d0466028c0c18185023e20da498c79114bd10260bd8011125a1a6c4988417081246ec3d4872312665a3caa0899c8813102452f8af9289a4ed2498c92d0d3605ec00891bb0f521c8c273861b1052230e005842c8f235504527469b925a05ec00887910d3646ec3d4872309be5504589455182520b042a893ee8f2305ec00891bb0f3e105c49688c312620a843a586f9149e1e445894931a3761e7c37c8551054224c2499c2a1149d24c652793791625230e5a38a5f276e2be2414c5bb118620a22d1c5410b4524be0088416925b05ec00888b08bd317a4373821082f705ec497892d0b3a46ec3d48723256205ec51e8d7b155124be496817b1572188c2ce8a5f23b61c62496c4e10b7205ec2ce84169233089ca89417b923205ec2c7859b139620c44dc417b923226344d5817b1339246699f85b91162166c489858f09c224463b789109227026441889a89223262c418899491d32a0c4188a6c91a32b644188ac6919b297cb358a3c8edf183ca0245e98c1e1dbc2f4921e918755044ff486d90da122c32e8a7a917f036c147880e917b240c24c8a98917704a410843dd88960f7209dc0330275228633688a0805f00bc95e42498c920922443c4e3110d00f61d9803c91730774ac548b7891e21ca459c5e1259e4ed44929437164120f641e890a916316e4aea470f8a821c3a456c3510ab5229e51189f3119a27e2451c0fd2a61228621b84e3268d227e31a8455296910be074842e913716fcada489788920fa244ac53b0b6a0e84adc488f8b7e1c22446c20305c522061b1835b0a3121ee140856090f318642994877957228f48718aa890e704a492b93690c7121be24a89f090db29fc24a8a6c90d3067407041a38346069406148678cda0222218c8310861219658c85bd140921862e380728fc713847054005813e1fc404d80051a221f8a34ed1f50db609a2298c69d267214c242dc8c925c216ca42cccbb02bd215624c955289ab124c491420b89c213545cf4117822e))) (q (ReplayFast.packedGroup 6 0x158495381610866349a0b0c5610bc619a49538d2705d209a40b0910d04b905be74e85e30cd215842af82e9061e017c0b38c1702de0584064914704bb4c0c7ea86ae8327079c0f2803681070b9c31782f0800f4cfc041933f20a6001c25d86190e2a56e2003c53b0ac214ec00386510cae064c73442359a663df410d8ff483431d3436c8ae3091a2bba07dc311036a301c11a400780da09742ea841d070e465cb1788c10c321c5425c80f70326157c82980a1000e08e427680fb030f0efc24240fb834206ac07d81871d461c5c7428d331fe63eb47be8fef00ca03b4200827881f7051c751930f0e2e2fdc7698f871f6616a4744400784ba17549d8962f051647242af82a521c203ec693805f0c32305c050815f0a660b9c98180071d65097629d955e832712d499f8083264d03de036866d0bb6169c20e855f25ba19b42f185610c32006c041c25d05fd01b629d925900da10dc336843d2c765aac2c0862880db020c92c806d077a1212041d259267e017c19a841125ba14ec05086fb010621e49a44083a67e104492c92dd0a76020c30c805f01420cd42994083a4b20cd420886190a764cfc96e963b089601b483a81cf218210fc08180fd01ee038c8ba862d010606cc0e082e91faa09cc7928f23121e064c1498d2b1f9e1f647ba42938d260a4c205849901260fd48c044999b5a162466543f5847a3c22149cfaf25223712139cff31a663fac7e68f7d1fea102c13940838a76496420892dd2c76112c036907509ca020a11ac3111251073e30581c3022a17b2036c411014214ec4068235039e10fc07e9259267e017c30c841125ba028419a853b101a073c29982350df658ec41382930c06145467a853b0142203403681cf8cda5aac25e406d8822496496e853b046a58ec413806d066a028499f82930c3a046c987880d0a6e017c0e89479068e13ac30c91750a660fd40e785bf0ba64c9c005849909561f944fb4499895621bc4fb41cf8a7616c40e7868305d62fe47ea87cb1e410fd637d811b03a208e424c956d07ea16fc2558a8514fe12543f244998cb2174c81585b087eb046c0e8842507a255b42df84990582511c1fa8eed0e7901b692c83350a7608d4b1d80a1267e0a4c30e811b261e20340e89479068e13ac1e8806d0b7e174c993800b051a12ae16084999dda1bda146ca7914da27bc30781f880db496419a841101424cfc29d829321824c3c68985370b62073c2f68683070a0bac3788fd500d908d640685370822496496e84c1267e017c19a83470a7613ac21280a10c320e4c1de83c31d3a10dc21d82050186203c146823525764c3c29985ed095606b45c995d92b1e046c24c880510662fdc2884499900e1262406c41124b2141c96e48079a8a201c111821b1eed201e69682191a411f7e4db8307134d085610a89cc83b30764b588a6703ae283a3dfc483090a114486342a385460dfa3dbc011107901b67be8d331fd637040368ff68f074b8471f85da8ef30eb471f87be8edf17c448c87b68edb1854a0d474d8db2245a23cc47b08f2070a2bcc3190af109663cf879d0ebe41cc0b440e781ce0962139c0eb04e61622385d15f0e5a102cb5a8ccc829355445f78149194e33b237dc0cb1ee11bb622784728d5f236c46f812b11b91a6e33685e28d27018c0348d368bd3476c16045e19f02102c7c445d180221c22128c29b04a108a61b083590452143a13cc1b904f229ba2c1c52f082508a62e68229041110ce2c1838e839b10cc2258021038607322e6c635198d17261ae88d28a2f3a74775958d0a2d16161ae86ae8aef40ac4074183885243ca090c183024107fe0df81fe8ae3157c2b0805f082515a613183651ec505d630881748a0704a45dc44d58252275a268c129144d060e2248c930305124e24988d703ba23b21edc16b152d0e061ed83570701129e1a78a7a893f0da4239427f8a8e09fa24ccd071b363c0c794806d1e6107360e688068927077ca5f41d98a960762035d67100d510c60b2820702c10fee0cc94b487a74d0c9984303ac8216d42e88340859b182420942cb8e1e05020c6c18d0fbe39820c6c189031a3a2a108c1bd0d25078e3bc849309322a220dec035273106d642a84d5163d06061a3855682f7408c2b88f9482d358b444d92b6827f16fca8e41258a9604940b4817b0b1e166c46881810b3620c409f418181b20744a0e86f90e3a4ac45a7417b81b20744ac5817b15b255cc113887682f703640e886dd05562aa20b4c12502d2163c2cd88e882d32334092c0d903a204940b485b920fe166c8d38f7b0e1e15dc4884169916216742dc80d903a2469c3878982824b22c42ce859b1225047606c81d112d10366006933f02f62a0406c8011267e05ec006811d1699036699f817b001a2d3406c8ba115ae32245ca93a7118e046c277882717350366006933f02f62a0499f817b001a2d3499f80d915ae004408ed1bb18422c6206cc0d924ce1bdc37c90730e3a1e0a06cc11b02523b9c5ca40a387a2089c2da400d82f64cfc0c09449001a24bc08e817b267e5124307864b0e4655045ff96a71659003608e80d902d24cfc0bd81810b7a04940da800b002205ec99f94490c3e46ec939879f0f521b143919541165a4e6c14c826d014635c40c28167023600320dac01105422192092c1b502f64cfc0f18bff02f64cfc0de946d0422) (q (ReplayFast.packedGroup 6 0x8ac00b87ed0516039a077cf8d070e024c03482731f0a100417580e304ee03bc3a187770517064473c40f59f120b9c07a8f83070e09dc138828b1f1903d61398f85080203d43a2918f06de0e1e7ba80ff1e010dbe175830f1b5a0d2c68f836781f23c021a5cd6f1ad503d617582731f0a038c21583e51b5a03d463e8f7485cf0b9c191cdad061f03cc78042e784e63e147c4840105d6038c0498e7900ca064417342ff9a3e00e47ba82731f0a100417580cb07ca10bc9448239047a3d548158f6e85cf1ddc3508743094a10ac1f282e685d709cc7c28f87076a3e2a173d0991f050b261d98f8a857b0eec7c54291987a08f4145c5ab1edd09ce0808f0084c7309c32c423b83ae40fa0d3c1d1267d04660d3867b06fe04620e2c1c5166d085639186cb065221340c241c5954607148d586f9042907165b68307038a3f7438682158e3a08520e2c1d104c6089c11d81c51469098e5b6830706461c8c13141c596da07143cb86572806098e30a8b6d060e0c8cb50871d03a21be438691ad1fba089c131864b175216e45e68565038a140c272889484c713340e24215aa822db20e2cb6d154652ec08d8ee30a05069630981c483470c244c54043a3460832013c4850346009c06c804324b2171c0de92e0834719b401380d9008611fc02f836706661212013c66b004d00a63ee83ac804f06940e880430cda14a427184cd08fe09cc2a582630346009c5cf8215172d009e0d1866d08fe010c139854b04c64e140d281d10a52138c266828b025216e45bf8bad0052009a145c5b906de0a2c20485ef0f021562145cb7f0dfa009e01385c71771068e13980430cda14a427184cd08fe2a5c5428a8f14f2068c22184090e9e1dfc2e38027154509ce0d280430cda14a4271847f0a5609cc5508a97150a2a3c53c84430696068c959829113ed068e336847f105e14ac0d1813c84e719b423f81a503a2010c29484e3099a14ac13982e7034a0744021866d0a52133423f852b057a19b423f852900860b240d281d1099a0a2c5bc82eb02660b0437f86c9030a0fac1788e3485d722740d1852a851719b423f852909c6010c16482eb034a14ac1a588ab05161d4c67084910346251a175cbad173e0d2c5c242c9834a19b429484e3099a11fc1648bad02520a2c3a9846708823a8c57593a716c50b26336847f034a010c294852b05920b9e094813d116a068a164c1d1099a0a2c3a99587057b2dfc16086ff0d920614424829183ce012c3ea428b83a23fe2139c26317862edc10ac44302524dc20d2c0430cda14a427184cd08fe06943358263042a2a845e18bb7088604a423387530d963f8459a42158a5619b423f8043034a19ac10a882f03460bc413942158cda11fc2948043034a19ac10a826309c60a2c2cf81dd0ad10a2e4eb89dd02520b244d3421594f22e344e18b7916fe16e40ee9428834b010c99a85650ac24a149d640438a5608540d2828b0a5619b4294829118de0854b5980430cae09ac136948909d90a4629582152d6619b429480430cae0f140d28421057a09ac27680e1052210ca15ec1a505173e8c93d4215a4f619b429484e308fe010c14583c5213204cc06c8299264a0f3c038910d228e00848c1878f027a0bc41f888af1c76085470b428ba4f619b423f81330086036499294ef077e1e3c09e82f1029e384471d8cdd044223aa021c66d0a52138c23f927b05d60e8402186db079a0ccc60e90530d59010eb59852b05d649ec992866d08fe142c0a391c9051643842428239072610841df837f01c2010c015933105ce000c6ef8de31bce33541fe82bc85cf0bfc1738e5902f23bca173c42f20b241746ad82e7179d0bfe01c804119d50bae93d93250cda4724145852b078a0f3c21086db00a242940ab837f2d6643840218e3b1dae05e46e642e78802101c82a42bd80762f3a149c4c12bbd0a363028607023109e6008812484e704cc1b280d904c604f4717425d89a227da11fd611047e496ca3489f6847f279c92d8a32839f56e475b90990b1906e629d8412836706847a041618df21d2c0b041a18e961be4b0b816f89be15420b0c2bd0be650ea07dc6090c02223207bc51f2afd02ce5a283071621001e03693b1000e0f7c92c933f01be033420e8895102e177a003c06d000e177c2d385610b8e07fc03680070bc6193c33492a70bbe169c2af80fb06ba4ec42d585c710b605840b785610b7e03dc059843304d20ba49688fd50af102ce83a84eb06ba112c0e8834701420f4405981a1036600c433387c10f8e1be439181b90e12209c08d868305820bac1cf828c83731be419294d114d506863788ac31066136c44194b281f705bc03680070bc619a407b81a117ee01b400385df0b4e158495393b10b56178c2af805f06ce03dc2df866903a205bc07d81b92846349c0d9c05f0ae60ba40d98fcd1f5a3df47f78ff51b82086411e9270837310cc1c782e9010e05920d0c06d000e178c334816f05d2068207dc2eb01f606867f890191f0e3f4c10c898881f74e140d0862701f6198c7e68fad1efa3fbc7fa87c10372086437c9271047e50742c2878a82df028403680070bbe169c2b0855f00be4ec443c416180da001c2ef85a70ac2157c30c84c3039e180c96280f700da001c2f1864f02c24ec47cb8d9082c301b400385df0bc6169c07b8f9702ce16ac327816f2c46) (ReplayFast.packedGroup 6 0x1ac7c08f87073a0e940048f8480d700bc236806b182d035600b80d5002e348c6d680c59f0e03bc0a5402f818a3e140178f811f0e424468f83a5018a3e148488d1f1a2636b402e80ef1ada1a14345915f0eb2038422d8137021e08b473c40e19f0e000428580ef093903560708d1e818b00bc7c080c501aa109413b83cd2b55038610886d481ab3e1c1ce83ff066a4f0c7c180e10e8a0bfc000850b01da03540d4842a81c33e1c1ce969c818b3e047c3839d07fe00042858017018a0cd47c18d231b5a03a407340c588b63e047c3839d0002142c077849d0eaa1cb4ae28f83090a13f4aef402f805e038468f402f81ea3e140358c1708d6424c318805d0002311c3369327018a00ba07ac0d51b5a00e47c380010a1603bc07a83e51f0642645e7840109fa3e2207ac0ef1f0e0edc6b6868f0e8e0394000850b0856100c1fe8f8d1f0602841488f7501963c02070c05d002e0efc046406b802e01ac16d40d5802e0dd2035ce79021e3afc077806b07260efc06a8d1e80d739e40878ebf0312041c7c380ef231a42ec3458f01217e347c15e8d6c8013424468f4001802e0dd400082771a3d00066d68001021e3afc0cb839301de35b4342915f00d50006038800900024cc47ae400180023dfc0cb800926623e2c1c98dad1e96153c06c85a480db347c077807f1ada08f2000c001032e0e4c00480ef00ba0f0c1de8d1f1f0201b40708f8280db3e2c19a841106da01b4a99828a81c3344c07a8dac818b1fc47c54001830e3e247c280171e0239e4000840307fa3e347c185cb041d000678080c51efe017400480e11f0200040c482f483530f946d640e1830e3e240cc80c51efe3e140cb80ef002e0efc20f8f8b1a3e1fc407680e104de0baa000cf871f0a065c1c980ef0002005434282770efa347a00ac72d22be0ddc00a918c830f3e142008f870a1a13ac0628f7f032e3c0473c822f0352061c68f41a9872606a2117c19101de457c3b3927f09f63afc25284ce835303b4200850d243903167808f85018a3e242008f870a1a03bc00b8e79045e064475f84cf032a12940d484fb02ae1da468f918f28ed08be0628f891f0e3e1473c850d068e065c1c9800901de49fc35890bb0eb61a2c25194771a3e055c7c594d324b208ba062cf0122f23c0473c8f8501de347ca3b868522be1c94062822c85b70dd46d6423d9b5a3f548e48f5c832f00247c387b1047a3dfc1918d1f0762065c448889d0916224a0cbcf8700121ec408d948b032e2b2c9af82a9088e499a0cbc0090f623e1c49d801708620b6c0cb87ef117e0c72103c2071a3d08f611e8009182d0bd69b78ebe85cf35b45f58dac847b434c004c11b01de116c11e8f851f0e0b9c73c82f50696347c076800914e612743aa875922be1a2c93f8d6d2c1a4ddc0be400980123e04187833308da08f47c2834b1a3e03b47c382e71cf20bd40778017190614347808f890332413475f927f21761a2c6b6960d1b5a3d2c04d847909ea06a2187c34b1a3e08f47c28e7901de3dfca2c94770d0a457c187434b85ce0c8a17ac01707520edc7bf8d1f00ba0232004c2f5047a3e141738e790012347c191d0bf1e010026077800921760c3e780927f099e3afa17ac23d1f0a0ffc1b882e701de005c91f8e79090a141c28280e104de3c0485f8d1f01da0bae89d93631d7d01ae93f8e78808b109c02283eb00d50b9e1c98f87047a3e1422d80ef002e3e2c3f882e706ea36b417583830d060bd43ac868b1ada0bfe1088d1e85eb03bc641849d0942143406c84791f110bae10883cc85cf08f41738f871f0a116c00b94ef002e348c6d6839301de0efc68f8d6d0d161d6424e850d1e02425c7c442e79f0e3e140778f7f079e51641e290991f060f844a1850d1e023e240cc9400847b005c11e8fe50fb508f611e82e71f060e4c7bf832f08b603bc9aa8dad008a0f9c1a987270e561cb434795c51ada3e041e08d1e85cf005c208843f047a516484c83cb04ef45e4780423d802e11ac633823d07263e2c13b908908221ad4145c7f11f02005c07080c304de3e342b7840d2ce909de11e83c31a3e005c6338f811f0e01747c180ef02961afc6d64273a6ba128211ec01718ce3e047c3805d01de52c437d86291f061afc6d6814b011a347a116d27f1d7d08460ab8f0083170e8c7c5414b874a03d61988405262a35b2077c0f51e0203bc8bc8e16822704cc098811308dd03be7c3814b1cf1039e1f2909a81c7480410840cb880610047c6857b1f11031626784a509823e647c140178646038c06280cd002e032c78084f71eea0d9c68f8f8705d609cc7c2822d1ada30f4347823d0e8e3dbc8fb8f8d0b56039c1fe8f8281c70314066801701963c0427b8f7506ce347c049806309d60bac1398f8501c632041f283ed07de0fac7c18f7f066a0a4c75f80ef1f1a100c13b822d1ada1a1439c87770b8a062ca60422d86ce03d63e68d1e81df005c1398f8507ca3e0c1f58f7f066a0a4c75f960308ae51e406280cd01963c0427b8f7506ce347c17585ab1ede09c411e80f5045a03bc37240f585ea20fc7be40efa31e0d2a073c2eb04e63e140718f9f0695005e00b82731f0a3e242868f86802f3e2407a8f81061e36b478080f901fe005c17f8f82802f03bc07f8f75012609cc7c2840105d6038c2d58f6f04e2005c8f586a31cf1005e11e827100d2))))) (q (q (q (ReplayFast.packedGroup 6 0x2ecc4e880870b2e2ec4b1080918632001a043cbb3267e07440358adf2b162a2203dcbb300d60492036c3070ba101ae5d98b5500220a8458f406991de240c0eb88e680c75a9c4f1404d809a5a2431a865f05bd013699f8393037e01342b383890eba0b0c031809d01421fc4809900b1dae57dc39990bb0d4e3a32031c619009a14e499f81bf0eba548c28792bc809b4cfc671917101a206fc114855f267e338c88c9588809304a40d24041808215942b083bf26650106b44802f00a216442af8575038200d430c80410a662252020c1c10632001c330403d838a52cc01e403b805600c4222402f8c3249641df855d06ba0f0c00785cf00a24c3c01791470db6030406480cd0d36193ca91911f000e1214177925d021e00ec01e8041296500ee561869f1c5900be92c83bf0aba0d7422a80330056003c2e7930f010e58c424295d90076563c0ad81570632001c2da905324f600bc0208ac31e2d010618c803d106620144c4848b0b2e406201ed61f1fe900be01781c48077067414980c31d6d00be00785cd00823c942b68f2723a6005ea598f16802b033c0ce828d006d00067808001002e3dfc026802f077a3e1400a80691f05000607780411a3e00bc1c980011c2e00ec02680171efe0ef47c280ed00f61a3c3a38015143e3e0a00bc02f0726000470b80411a3e00ec00b868700d9005e0008e171f0e118407780411a3e00547c1832f005e00ec1c98f8b007a3d2c00b872906a60f9c68b8dac805f010468f802f1efe0b240178f7f0082000470b80ef1f0e36d42308163127100be0208d1f002e3e2c0178f851cf2348c6d680630002385c08480411a3e3c0407780171ada1a148af918d032201e47c4402f9cf203bc0208d1f1f160ee40008e17007603b403d868522be463c21287f1009a0ccc78080171a8e49fc0c88ebf1f12107caa2802f06fd010602680411f0e01ac7c280151f06000470b8f7f00920cbc1d483e108c20d4c3938725012101ae8488e790002385c7c38f7f08c200547c1832f009201341e08f011f160ebc9688dad07ce0d4c393915f1ace33fc7c4406987ca31bc6d6404d809a00547c18f8100d257140c58f8680d300547c18331080a1cbc39d83d6809b000470b8e79002a3e0c7c0840501de01347bf83e71b5a443468f92ad00923b24399873721761a3c05b8d46809b01a47c28f811e02005c0268dad00d6347c1e1848500f314847ed406b802a03147c1404d809a01a600a8f831e020f941f08dad18de3dfa031c3bb1f0d01366898f84805f036c7c28d1f01da018c00b802f1efa063cac880cb09f232d47b7402f852e13c42ef4015802a36b4017804d015d00be0178f89002a36b47c383d11a3e01e403480eb1f0a3dd407091c91f020e940008e1701de344c06c8f7f08c209ccae5402f802a36b400b80b10002385c0358f7f009200bc75f810b012a00546d68f8701de005c11c80bf009a015c68f8f4b00c60ec4780820f04de08c47b781b704561b948c7867328ee01ec1968f8501c23e0205fc0151b5a02be00b80ae80d700540358dac805f00546d68017005e3e243e4801f015d00be00a8dad07a200bc7c2910d00d3347c0768078805f00546d683d1002e320c0178f89221a4ce468f807901d63dd478082610a4e4d8a017c4c12b81005678083d1002a03947c48199002e00040178ebf098205c40bb811502c60462017c00102f2385a00ac017002a00bc1e080e6805f005420c80011c2e3e140bc8ebf1cf200bc96b8f88805f03a4200802e808b0cec20c90c1008a1f2412f8176808b23240508031003e04542074041802e31c200acf8700023e040208f7f002a3e141ce80f480833e047c38e790002385c2308397008a3e2c7c0832d0002385c23080690082024c0778017190204240838f89033204dc972837b017e15bc6a384ff25560c6c35486b1055a3dbc394875b036e0d5436e84a0826f1184020872f0e661ca43ac8353093a13641f990f2820f359c85e95ca81eb3e047c380011c2e03bc7c280e902f23afc73c8107026e3e2428680f4826f130420d90b8820f03bc28580f51f1213043e480332bbd03d61ff870b2439039668f80e500f1039e19d8419213210fc27e84e31b2103867c38f010002385c00b8c832132209c07083bd07823dfc7c592591a3e11840758f7523923d2c68a854f13a5038684c8419087e1494336801b001614c203ccf871f06000470b8d1f007603bc03c8bdf1f0901e67c380011c2e347c01d80ef002e104403c843f072601ec342915f1ace39e203cc50b1f0e000470b8d1f007603bc07080790d161d640738f571efd039e0009089104e10dcb1d853b06c9038668f800101ce422441380e081cf142c7c380011c2e00ec0778f7f07621184afc40e1886e58ec1b2855d1eb9035619a9139213101ae00b8d22805f024c0008e1701de005c08481911e7a09bc1bf8f00802b0cd402983c3251d00262f1909d0ac1000673c80091efe03bc000810f1d7e005413b8d1f007e3f5c036401580123dfc7c383af1f1500060048f7f1f0e005c00083930762081a000cf01002a3afc7c380010a1603bc00b927f0d6242ec3ad868b093a116c01786d71a3d00be07782e6802b0cac78040098002142c0778017005e348c2718dad00d63e0400480d51f064224a3c8f850a56178407484cf031a39e400a921c8013) (ReplayFast.packedGroup 6 0x7da0fcc92b03d204ac99f81d1040107a649581e903f22504100c669123602bc18396a1235619fc14c86f7044e41ccab9893f21f643220fcc20103f207a60f480ae840316740e441f9815e07dea7e891a83eb185419c92610c960a640e887132a7e09920f4c1dd0391078e5fc8f5503934c3c061c8eb0392239c13c88eb0186192405781c911ce039483f40c3a61e23ac0e488e711c216e409280c301b10726044930f0392078c24b8113030d078e99f88eb015e07443c388dc839323ac47188e5191202ba0e3c12f025a0f7429781c68077007c01d41bb889a0e020dcc54104fd01e60808078836f151438241a98c4e206a0d2c2dd2931068e26d8245048e50ba090c64f0241061e98789c301ca061a0c5c3070edd061e4bc89c3030e53f44cd4187938600444c5941d0df21c744e180111352068c19289a8828b074410a40e9968a03a40e2404b82564c3c55b898b15a20ba430f933f0e1e2b3c671859700024e6c7928217009634fa095cb0f14ea05145a0830705f224f43228acd168204ac9d3816b02361b4c2c54145971a031c00880e529f902e60c581871536171c1ec8821034a051454c92bd01721c3a0a2c187153629fc0a19573044e18442dc8145148606a4b124145830e2a6c3198317030e2a6c3198a7f0b7218440d281432ae6089c2a08a65028a0a9ca8981a98e26511c32541a594fe062c0c38a9b10422e4c03d80b715320d442dc8613030e2a6c0a1962107a255cc1138a6504021e5432587b50e7e1c4c3a883f705f6544c2f9817908cd02deab982310b8e0f64b108541257a0384460850f0c9e02dc0e44187834a061c2cb897e831b1ea4391818c834b4c3c54e91bb0f521c8c532818daa82050a0c5c171030f4c3c54e4171830e2a6c31089f102e22a642c785bb288e242a0b8c17124b1061e0c38a99024a061c234897f002227c454c85bb23761e7c3759573044e09345324187a57a05c61a389f10c1e14ec53f933f03a2028e0f980a303f1055e29d953d03760f7c06f80cd01ba15da0a1c157134205c49878b31030e2cb40a195b300f5050e0b889a1261e2cc40c38b2d257a14e40ab814308b61d7412b94a0830f050c5578a550b3a22e20b8c9a102862954597930f0315050e0a181868297065c0d0879e8287050c41881568287004459786210c761e7c3bd814300f605c40e88b17267e052a0b8c0110c761e7c37c814300f64de452a414394aa44045988143031a2cb40b88197802246ea0c6c15722022cc40088a552b661cc459781d10c4217a20a1ca5502ae217c0c68b2d0a2e050a0c6d1011662004452a811d162d055e9878b3102ae54dc586818d165e16545c9819700f506360ab930f166254dc0d2807b031a4af41a3867514a906960e8933f0319065e4398a5482af06340d3818d267e06a452a930f16622c344d085a1032e069459786210c721e7c37c82bb054e06340f281e702ae186442f81b8835329549878b31161a26840cb8157034a2cbc50181a905362bfa0d4c5a10c4218e450187a50dbe08940fa8aff0b42188431c879f0df251f4153957c834b4c3c5988b0d134216840cb863f0f3e1be452a818d0a724cfc0e881570c660aec1538145062d055e9878b31161a26842d08197031a2abc31186390f3e1be40ab933e832f061c0c68b0d10be126c4918449162e4cfc3f181971dc611bc096835b0326280c4d085bd0b42105a0cbc4e50392065c31b8b2f14aa062c4d04197831a4cfc0e884490c32217c00886352c660a0496381c32a46295415388810576225c380838d0f5230a459741718f3e05c4997418d961a2cb452a89a1162e16e41a6859f03ba156c3bf86110fc61e520c5cb310b2e2abc0fb856705d2562c00081dd022e2cb20c3d30f166105c60ee89a082af0744a0e8a5482970c54596413785d2000208cccbd073632e208ac2f10f6503065e181dd13b902c60ee88ea815f4c3c06088fd11f6241c05889030112240405788f90852236483787a70eea1e22060c8fb015e0304480808909ce240c058866f120d030608a80c111f2187c7509486822b02bc47c80c1016212544818089120102be98789070162240c04480af0226078a057d30f120e02c448180af11fa044e1ae9258815f4c3c48380b11206022448084d70c321f3c749879f0f3a1d2c38188f7015e14ec92c80c5120a03bc1a3835911fe118c29985f311e653ec46c40838c82020c32340b191ee02c42db858f015e2412087c35d09ce3bf402d811282171e5c325410988960cda056c0ad058103d64a98bad09222e12077d55b0ac103b6a598eb2804f19b401385da81cf38fc84980e681d3189497d40e7867e158a064c5bd0ced022629d855f0a761584073866d0a7603a427e808908a20322074c66d0a765aac07080e7102a186444a905321a2178c28f848481cf14ec99f927b0abe2284829889481cb074406c40e1aac24a3206dc9eb12e6257c0ef899280d3124c03440d189be21ca065c06118ed032627188c1098903162218258818707443db40c1a61e241a05fc1f7000102c618388f4815f171cb109573015e070405892bd00be15cc0f492bb04a61d5c2ef9089016f001c22c88428163236447b89030b3a0a8447a40af91b2187c47b93351206167431d87a90e46550447a4087936e5a144d3407b80f619a43c7807b810e01ec5d7408780d6)) (q (ReplayFast.packedGroup 6 0x23146ea86c32312027c43540e3905a02244678095012e21ac45484e107c5037642393511021031e0cf84c88177024c6b9409fa6a220b204dc6370071023e2a581ea80b30394092801129da16eca23883c80ab4204106404d811200e604f805900720134224800100be1214a2e846d05ae150c85c404d8002016401c90bf023601540148449209214f40d5812f02b251640f4804d024a04ac04790790d3212545d0403980520ba401c404da7aa20ac04d80bb0099026e05c8aef01362e8a05dc0bb09de541c57593a7152d02ee05d8adb0b72060a05dc8c716a229ac04dc5b9293500ce01981ee811f42643dd8485218e023201cc059000200a4627803928ba412404d812b0d56023c09285b91039026e000945d1e32412404d8411087e03f468283b31e49026e04d8f1e807301546cc8059000200a478e80391e3e0f94047809b81363c6c1ce8f2081373c7c02f8f1907563c9202fc33328b500e602a8059000200a4005823900723c6c3a08fe50206447c07e8f0f04da3c5c682827500b6311c78c82fd1e4900e678e80551b3201640008029001608e41b8809f00be00e404d8d04813f002c1a1405f86e252c437d831f1e2e017c04dc0fd0fb5017e1b8861b1a0a017c2368f190fd60f9c047c12b024a2de202fc5d91e1e3c9413a83a70446287202ccee700aa000401484491b6a209caf98059011e05dc242806f230e0b5c199836900be0364076408f81ba01be24287d7090101664138db51dce01540008029218e01640cc819d0c1a01bc17740599dce209c22484711b6a51e4284919d083e4ccc2d7405580aa00a49aa910d000201641d680c680b30dd4000800b28b60ccc1a1848500020f248634055a21a026c00080291b6a57cc8948d1300b200dc199851b018d01365a28ad1274e29e201ec3db14b5005e8f4826c8003002c1a1803d006a00a4177800106ba005c0d58bff12c1005e01e804d006a00a417781ab0632005a026c029024900f601a80290c5a330a000c035000236d408987ac80033a1c327803500523eec014803504fa36d4026832705aa41a482494590506000484c95df0909000619380d9007a000408186d4809b002c7438db50c9e00a401a827d04ca09b4834910d1cea078c7dd82ee807b0ba40e28699139a02fc56d403588920154a2c8db5187200a400580331062044c987927305ee225c1c181bb006a4d1427682e903de54cc06c803c806b01546da94590066044c005927305ee225ca578383006a16ac134838f26aa013201ac0550eae3a1a019c0350065015602a84e509ce023c06780d32d2e14242ff8c0a811f4c3c02a846d0052019c1ab8449187201542728033006e11b4273864f05ae1a9496e808f0b5e1f4c84a8c0b0bc60a8cac7408fa156561414640338a9200ca02ac35706ba00a4005861b1dc64c3c93982f709ea08cc1ec808f0e2a073413482e9221a232c23d8172806708cc047402b80ba083c098402980560ad415b80550052028401b833b2c6500a60158607056a0adc02a84490b6a027c01b853f00560adc30380330892186c014855f0c6a038a014c0bb0056181c2da809f00aa0ad415b8037295e186c09086430c6a00cc0e3962b068a0e2c1c690490b5e16fc00580d9218e03dc1ba826d0532023401480b301d102ee01582b7006604c402ac03300ba18d4108803300b6036402e8055025e350402782f103563bec78c8d991a0a1bbc7924033904e58cc01580330c0e42646da835f2c422052047c5b1048616d2019c02b056a0adc005803304d600dc082802b056a002c019826b0dd900ce01586072d2e00ac15a82b7006622040f7403380560ad4376402b805611246da92c70a7618d4005861b037208541af927303a500ae31a92c70a92151c015853b057e002c224861b01c602ec135868303a6017402780552b36350416a864f0b5a437c000c0d903560bc40008f191df6341478e8d9904260f9c4e6402ba58e14ec019802b0062112431a808f042a0fa43fb86410229023e31a8225011e0846b518e86811f007c018802b0066089444b808f209206ac9a1861b022a0bc41088f190fd63c9477d854f02550896019801f0892083c24f421588aa083c91486350902067410a8ee7104e227a10ad253267e00cc00f802b006218642ae8582822b0adc0188635022a5b0a107c215041e18d401884550fee0adc11286410229089631a82b71b5e3b3a031c063136d08561c295f28423115415b91dd0b99083e1c28031003e07bc015803100661a0c99f9252823b047405c41a5835604f4703404d81e20f1a01dc6350c320e240d285cf0a72528c01d81b7009a143c16980cf258a46742424207a9ea29620f4c4cd08de2e4a0e4c129148906d6325884b0e0250ca08ed1ab02850316494811d124a031400880910b8e249c2cb81c8818b03140f482070f4e1dd448e811d124a24a4044878d0285031610387a50f0a1e7c3a5811d124a24a448e86190fa202240a184d90a76044c418925901de247c0da8927068e0d640628463124217bc2998909012216fca5b81c88123024475b4207a37624a208ec929040e02bc08e891c840f163c2cd8927106207a2100c2bb054e4b1a0fcd0db034e50720fbc5350e3207742c9926c83d307e44a0892b039207a448683091cc6165c387893e83d302bc0f4812b267e07e44a0801103a2) (q (ReplayFast.packedGroup 6 0x1ba46264005807e194c0a4841f00ba04d421d843700d219342ee8055072603ac016800500f9015614b80c6805b088c0c340058d1a1bd4342915f01d604d40388005005a09d402a814d186500b6016829c80ab01a4326805d026a177414a843b029209d41388cb11866323c3f8907d01620b0c8a78c40805b01a4326805d0bba0a541de95d70876052420f823900aa4b32002c64d0292001464687f10cf2312a002c5fd0bee0b8c01f805d072601a430c847d0472032405e802d003a07c400240c9828e05348938c30817b03ac2fe85f705c619340a480bd19fa19e461540bd8c2e0ba464f407180d219342ee805d0876052464c8c37198a03ac3f88223095a32bc62e84b10ee20a540a38cfd1915017602e8071017901760d28019017a04d41dd805c817b00640648be3017a2fb2064c1a50c3217dc30d85fb00c2120c0648bd0834b2fa430c861b034a0d9465b41a5ac920062038c0190c32186c1b28070830f085c10e8c8d08be31ea0a4c5f70bf6120209ac069056104ae0e48ae0817b0ebc1d98be880bb194c32a864d003204ac05e805d00c2098a08cc069043608645ee40bd8c32186c1de926480e301c405e811882570eec1d88cb8817b02f46ce8be4817b0e641d38be280d301a405e8bd70c2e0ba430c81eb18d6076406d83210612327a034cbd70bfa01a41448287218501a605e921721c2410c65d8bd5017a505487085fb00d21fdc00c861903d60a6430b8c4918b608fc0ec83b723c101a62fc969700d217e45eb812b2ac632ea095c0df0aa604ac3b94103847e303a034c069020504ae3d1842108c9040e30b80bd05e2040c07f8c50820717e4ab182a480d317e408185d7025601a4ab185f90bee17ec10284810906141c1c195df0b5d01a603486190c2e0504a65412b8bf25a5a081c069017a19348f186190c2e186c0f594cb05d243846359677047e096c5f340c980ba4992034c0bd0bfa01a48618289282a1864326861b0bf658c40d286710f061d841e74069817a507c8cb8287017a186430d8209004200c487080c9026a05240348c488193186c14390e110b902ce37c82a728f9006698780188097069c8d54019809604ac00c81250096006430781970f4202cc33b812b0b721ea459c8797160d02ce16783c90d81012e00c860f0096065c3d487a10e4602cc04481870d5603248eb8b388167006402581970f521c8c0598a5d2a822932059c01900960044059933f03a2040a059c0190096065c3cf86f90a765a2430c94550ac2074415d82a70ae1012e2a5801900964cfc0e880b303720aa40fc941d0e3e1bdc38087030f521bc48da81868373152c02581a9149902ce52e80190a96012c31181f90f861bc494980908093137c024401994f22c4415581b9267e2d14059801883732de42708b110256038c3cb8b44834b47f490b90e1208621620cfc1d1023905862478160833b02244f18997130a4e9c463811b017613bc41389dc832b165c2d08a1883071fec003417b860e002c0fa4179932e2614a6189b6816302c40ce84a882ef15ac0bd40ed83be03b20b9d30f16b605cc5ac89ad05721e7c37c8afb02f2074499f817716ad05e68d58a6082ef077453041738c5629845ad817301122d5c4d68d7b15f505ce3158afb14c22e4c43f8b5b05c22d5c99a81d1016e0a7c93041719ebe54c2004c56101124274451800881a303445894161892a01ea09dc1e7267d04e6229833b2c6104be30d81c329aa07b42394093812604e2090c0931e79041e0498672820b024c8c0410393de53f44fe40fd808a3f5207cc6cd069a129a07bc631039d03b62dd855481d307ac06c40dd82524e92046c12302c1011602280f91e49011604696a9009e400c71d80dd203601148059019020e3a32022c0dd20360234027801f2d524b448018e3b203237346558f251d1a359c354873b02f23b5c0ca8177008a129480983e7065e101c1ea40dd811a013c00f92d11c763734792817903323b5c0bb87c9096e0dcc56940c5802e10e205dc4d5130902c620a8868815324dc06280a929d6251c05780bb12ba16e40589260817702a44a9816b034e471405740a9818a23ac4a380af060e0aac4a588f105e202ec2dc895d011202a409981a481530c1c05440bb815e0c1c155894b11e2037426e80bb0c36254206ec0af0c2a042a05dc4d912b2002c00d40a98052013418c82ef03563c5a04fc6131c4d025e54280a913ed0256099855d00b604c430d950506ba18c409d82ec8127027c049879f032e02543f380dd0612024c7a080dc812b024c3cf80ec8127025405d86eb0d8a027c04980970ffa03a404488230b76039412740e9813e37540b8409581760254362881f013e18dc02640bb8e1a4d4404a86f910a202ec3ff80e9283a00a441a40e98e1a4d440e8933f01d207743f440bb8e1a1bac0498097197e03dc0d380e8812b02ec38680dd012a025c44c880a817702ec386881926a2215a07bc093012e5aba076c09f032e027c15c870f0fe902ee3628095017503a6411935110c5037604f80dd110a02244448125002222c443a40dd90ea138404f80ed1002037443e848b27da204206ec09f01b2074406e879f102203a424a800110e103a604f931b01d103b604f80d903a221d4307809703e5037638680dc81d318fc008883881c7184441d409f813e19a43c7809f81c6) (ReplayFast.packedGroup 6 0x9632781b1099500360218089004a00349878bc2801b010c01a802d001a0094308803f152e56c452083090ed648da01fc025007e4c3c4ee403f805a00940ee803f00a6071429a859304161f82029c04300a6218400c4053807e0094016859f04161fca01fc611006a00b400680432b6218ac01f8ae9086a501201fc043001a56c401681f70b26121c3f94035804a4c3c5b1402d804a4c3c02e8bc30b722e7a006c025001a010c33580a8804b00d401f8197005a3084b468035125e017401a8011004a00b406c81d101ba2eac2dc8b90807f0044012802d02e6039406e40358086022401f40258086009402c402d808600b4092819700221e7c06c81d1006a1dac53e85b90f6d00d637c877b265e0aec08d85f10302108a016c04300b2010c044803f032e1e7c37c804301b207448d58034801b010c0a3800d003200b4029805501b20744087803f152650c40cb405580c2014c021805500590186029804300b30224549405380a600b4012c1250022187c3b5802514f9014e0168125032e1e7c37c811f01ca0b02016c043005a051c041402d952e2d8c08f8126801b010c0298059009a014c006805d178600b408f8a2b03be0b0437f86c9041650645cf405d8112010a006c02d023e187c24d806100ca4f6c14293bf21d607ecad290e903a21e7c3d382ad055e003436286f90d6e1b3c0a886d1031e01740be4065808602245af40618936187c016811f024a166c0cb81cb0f3e1e9c3bd86c50df21ee499786b72d0658e40e881e1001a054c0aa815100ea018408383490c9206140bf80ab03121ae434840618d2a1af43cc817d031205b2016c059005a046c7738042805b014c54b861f093643ac3d386b7005a055202cc053028e02d402c8a63152e50fc30f849b21d61e7c3d3894527961b1435b817f02a20624086805c80ab022402a405da53a05b202cc147016a014c1c9805901ea20245d6808d0d660bca02cc147016a187c24d80e527b501563718baa80a719ac021d30f0086298c5ae8b63191205cc02a8b5f007e0164029405594c632240b98113267e00640e884950f0e2bf2029c0291419010e0218bbf0172014c02e80190c3e015499f81d100c2065c31d8ae50b2a530c5de85bf01ed0186021818c80bb044c02ac03f031a065a029c07b2332123c00c8831177a014c5dd81a105c9014e99f81d128720372021c0431656010c0298055007e2ca46448059163a00a4500405580a6010c29d8c89163a044c99f801903a2125439a931b0f3e2ab437c820080a7294c021c053152e010c15081a900222902029c2d12b2a014c0609335038a1e5c18394bb0c4a1f1c332812909d62eb4b1581a915d5014e99f804383b600fe00b812515cd00d60448b28805b01dc4be40178586049406c81d10026299ca0e86f716021c0c8398623062253f46c0948f0cc6026427586f28027004cb3592b10612188c38d94ad0e3e1e84836871d0586049431b860f002e05040398ba5178e096c5f8879b146200d44ad401785861c3a009c3090586004c01682990cda005c87d8708805b0b0c00983090c4619f400bc5670c6e050403985bf0b2a0064184862325f60a6493d40138c460494b3583090b2e165406c81d12796231c958871d0e3e1c6c36286f90e0e41cca0e86630ada170c2e082d9058e210415980650322277c049848b09de04848c686a90d7605b46b8946f014a13fa007c6151309001600985fb0bee1204002802d0caa00fc30c81eb00a21e4c0e0869d02b601a400b80f1240248ec00785f70bfa12b41718054807f00fc0308cc5007e010c016800500d2185c30d8053193231dc10f89d7130a048c054815d18b9014e030803f8c3600fc09980690caa014c13680430c32185c0814053807e47d4002403f807e010c016800500d2194c30c85f70caa193430b85fb02b6303c60a8263043e279c2a79679183500fe00280690caa014c3d5803e80a759cc002403f800a4b44002802d007e056c021805300ba032c02186190c2e08fa02ec069181e3054122800280a7006400286190bee185c30d85fb1466289c12e834f1836014c9328482807f010c016800500d2186432a86170c360de4045826d027a00fc0814043805a0014021815d0c2e0bc2021c36b0085015630b8066808700b400286530caa1934021801900aa056c611848f04c6186430d859b0b2a171c5da4055800a0de406c404380aa00b401f8c230bf6010c3fb857c80ab00b401f8617008600440334043805a00fc32986550c9a098a01fc0050c36056c099402d805a001403485f70bf6120c1e082b0805b32ac00c802d19460e8c654402d803200b465083af195100b600286190c36597a009c0690c9a1772002d64b00d200140a4841f00ba194c2fb85fd0c9a185c30d85e30bba2fb493d843b00aa2fa45e98be100262f641718119058a0902009c00517da1fc402e80690c9a178c2ee80132bae0a5402182048027017403483bd056100160a4841f00ba01a4329864d026a10ec21b83bd0bba01c402a8005195a325c61a966f01d600b40a687f119fa321414a86e918ad0016034864d0bba001464d80130442086c634845f18fd004e09a805d00e201a40028c2f029a194c0a4841f087610dc32685dd00aa325401f839300fe1a148af914900fa31fc34b8013035d01f60348c9b0fe219342ee8149052a)))) (q (q (ReplayFast.packedGroup 6 0x18f402880af000b00140af4035804e012c008d33f24b2515409d968900220e140148035010217b49418f05027e07f2025c04b008a1b84009805900d6024453485bf2d0901ae15c86810f521c8caa08a3880b3011406c8ce3002618dc10381368097007c00b8a44804f03a499f853b004e03bc035402780960114009801f0c1e165c54f89f5267e14ec92c81d1004e2a0a025c0e92d1203640ab91131a4e012c0899445060a0092025c0d92d12055ca9e80130096075c29d8059000e024418085bf00ca1bdc839847480cb50748d580ac80b3065c03280b30f3d012e0228013011201640088597032a044c025405981b2444c02c806d1d024962036c53b0abe0d84035d52923ce001cadc8301111d01660e891bb0f3e1be415d82a70a76044c9638024809727ec5088a2f144a0c249c840458e1e012c15381970f521c8c3cf86f9008a036400f81d105760754533404b80961504032800d0c66010c22081970f3a41cc3cf875f0df203640b4819e80971504032863300860c0c06c90532c4219b49fc8340808b150499a957301de479c016d2bd2c424cd4ab981c10b8e08c412980e10bbe42240168006806f1de400c40138026007c01b80451b4e004c022801f09b600dc4d1860f1366005c4c981970f3e1ea437c878b0e4646ac1948247005225b2022c03700b200940cb879f0df2004c02587a70eea006402294871339016602280370226016499f81d10f0d016601b80131912267a022c013092a00640898013091600dc2858637133e0114008824103f20c4438f832502e501160d394fc806f25d40228037002625dc0898019092a2512022c01f130100de4ba801312f6122c74987a90e4655044bb4013806e004c0cb879f0df2011405c804b028501160448037803e260400981970f3e1be406c81d12356268a009c013006e02244d840378026022499f80b9132207441be8090804f0d1c0514013803e26cc0098992803f04940228125003e065c3cf80d903a21be40368011032e1e7c30785b912d200da00fc1970f3e03640e880110ef6009c00f806b0cda1e74839870d0296293c0c580590aae10dc07c406b8342297a013c011032e1e7c3bd80d903a21d2c37c806b003e01c40138a5e80e303640e88011032e1e7c3bd806b003e065c3d487230f3e1be408e848b0f22065c3cf86f9002246ac068406b8c6e065c3cf80d903a201ac0ba81970f3e1be4036ca7b23562c4a022c029008901660cb87a90e464754a21806c808b023c06c40378e921e2a013c16f09be22ea00fc5b9115900561e980d8800b005400f851d0a4603640f5800b0009007e00a8689008a009a00ac0150126023402c80110d4a44f4acb87f70032058480c40158126023402c863502ba0564352913d002a55cc11b80fb00e1005631a82d70d4a1a2497c8b93032e1e9c3ba879f0df2005412f84eb033213dc25f808b04da144c0cf40158c6a005430483fb2bb9005697c86a5227a18d400a801f00421a240089643006e06b40cc8485071215fc00c8161206500de07980ff02021efc136838900e60eb400c40158c6a0c4c29780152c86080c01b409381361a9410486a5227a016416b809901d2002c0468b93032e1ea439187a70eea1e7c37c90c31d320a9c75184eb033213dc25f826d03a2047415d809314a25504530409b8d4a016415a80d9037e44f4861409981d2002c93940938916144a046c0590c6a00a4b158449033252d428080d880b3049400b8ac100b2264c046883115e1023615c8c211561022e0b080190fee0e2419e407d96d62a8459a807d04aa003203fc08b049650ba03ecc01166a11440468a3300fa2f24abc8167154201fc5c495e9176d01f6aa0807d174d023659a8aa1297604a401c8bb68117192412481850d8e1b2486d87210582068c1944083864a48dcaba871a80ff04a45c4407d8e3641cc38e870d0e462dac183850b0b7a136404f878b176e17942f386652ad613ac3888390800b001432c407b800a168a00dc005003501d6002845c80e700142fa4071800a5812034c00519dd019e002952280cb00149624061800a14ca02ec00503850116002852680870014305403f8eda526c06d4035800a18141664015800a00c4a91889f002a42aa012c70f00b218dc01a933f0a76496407791e7112a54a4003808905d2447c0128170806b016431b82e90a76496499f870f0c3e045c40a83190122001c2df86ad04a600fc01a804301f900fe00c8045007d0166092805580aa005c5604055802e016402a801913f200145228ab109d2125457684e70d1210b202cc09b00ab006400b8a450f5e2b82022c019092a015431b82e90089015631b80190b4200442ca870f13c2014e044814080874cfc0e88019008616542cc8985136e56544d34043a67e074400c81c5002216844ca931b130500fe3de852d07460eec69b403593123f2404340258a7600942d78007267e14ec01285b103820a3c016d6890a7603bc1ca864f10850096012864f08a220fa012d259004a4c3c327853b01de4cfcb4480070baa172c35681c1072a143c11b85430b0e00bc7ea814f02c6030a012c005004a4cfca2a95290212070c3278182804b0424012864f0a7603bc92c85731b090096084864f004a13142638385000e066c0484025a67e349c084925921a6009401885870c9e001c3fd8cc70631) (q (ReplayFast.packedGroup 6 0x3e9878007007100369878007015d0026003930f0072027a003c0071b6a001c7738001261e0064771864f001a003c43d855d0012005c31895931816594402c4017800e3b8c32780011dce563400c930f001e21ec2ae80090f06057c242807903324bb42f1400f85de003a003c001261e006422480170042001c044846f012a003e0d58f251e42003c041801c800f008400b8e8706b604b4000930f00320ba400380d301be03340c99349054a5aa47ea80a4800f006498782e90112008400b8e8706b60004224806f0036008c341911f0382001c3564023ad5247340b24021800221ea00ec2ef03563c7a00bc001050211b42af4001822611243fb930f01620064000809f00fa02bc04c801700621b9c01f4017815e01f429a809f002e164c3f0401b813a028400d4019a61e006200dc0cf24b9006600d80250042007401183631a82225c0548027009e016c0d5802900320bc405580771a0900a600d8025004e016c398401983560d8c95e82f11e323c7c68280e700323c6a013c02500360d8c6da4025804a006c0148027041e00ac29c8d270ac500ae0138115004a04b401340258c6a1124012801b050258cc0148db501aa01d2013c02500360a04224863500860a9c08d80990052009c28c813900e9009e40190ed011d009600d84490b923bac46a800d004a58acb19812d083e0e0c02c80cf0a310096224801b0b9200ec77581150261006e00d864f0f1e00a431a8449025e006c01295852c5500960148025255e498c6da4025805202bc00d8029013e01f400684cd004a007c3b686e7006100969ea8025006e009c128808c804b027c0b58d8f24c2025a00dcee300363a1c322802a80373b8c00d8e8700be58ca00dc07d1d0e19740588535068e00a404f809901890056094802e801f0d1c007805300360d7c1ab83bd002a424401240318c2206d2012c7f1004a06dc227807a804b0ba401281ef1eba57b4ab9402588ee1fc4018854c802b01f4012843700aa109402880148037014c03e806100c610941a3804d0035018e03e8025002a10941a3805100a9014e00780d70e1d003e98780b100a6003c031835d00fa164c02a4063801e4c3c058805300ca0152007d30f0162003c03180650029006e012801b2d5a005a031c35d001e4c3c058807d0b260052007d30f016218940299093084a0d1c031814100ca0094a5886fb001e4ae400d94550b0e02b4043831d02ed018e98780b100a610941a3835d00fa164c01280518b721364028861100c64ae4186830b07f205d487980a70e3a13cc082832880a710dc9878052817701c40768072814b4c3c05d402d814a00f400f8099011201f4a20802c814b00f400f80b9000a028eb40802d8e3a00b200cc39b0031020e1da801880ef01dc00c40658b320062030c59f00310176244801880b31294284400d89ca003201ec065013201a4002803d27aa042a01ec071007a016426e938500ca00143c5871d2a8201a201ec03d00ca023c034853b07ba06a49c6806100b900f6038800d09a60194002808900d202e418384ef01050016002801f0b7a01c2016d1d7002d001603480710b7201f429d802d01de02c4312853b011e019401e9685035216fc002805c807b003401e806500d2028c3cb87648147019403483070146089cab980b10c4a02942df94e2814b56e42d9807d07a216ec6c49359003e016402680b881470194183864905f61c4c3e380a50146199427780b9011201f40718070814719242f5865b01450296183864926d643242f580b104f612ca051c4af0eca1d8c38987c51c3d01ae038806b013201fc03640998146026443380a4818f0d3400c40c5815e212a05dc0bb0029030e0d9806c818316e403e40038006599a03ec00300f9003e001800e817b000c0bc40bb80060672043c003010d025e0018096816b000c05d40a9800602a2031c00300c500f6001803c8167000c12e40b180060712057c003047d02b600187de8157000ca9640a58006082a051c00304cd027e00181108137000ca5940998006513a049c0031155023e001882e811b000c582408b80062d9a042c003172d01ce0018a2080e3000c542406d80062d42035c003174501a60018a6a80cb000c52d405d8006292202cc003151d015e0018ac480ab000c4f1405180061fe2025c003144d01160018a12806f000c58d40358006281a019c003156900be0018b24804f000c4d340258006273200fc00313ed006e0018970802f000c4c24015800626da009c003132d004600189d6800b54ec0304003800a000c0124005800a00440134003800a009c06c81e503a204ecb4480030026044c2ba8017002a0ae200bc0052d12009c06c81e50a7604ec2ba804503fe004c31b838505d20c64561802f046900563cf86f9070a0192002c003008a004c00f8005002a005c5788597276a2ac200ac01f004e001402a8001002e04aa002c027001649cc001801f032e00a431a879f0df2006c06c801503a24d0c0de82c1259e0014042806908a200ca00dc045004e00a400580d906ca06f401b92d1213a0312001c027003e012c0cb879f0f4e1d2c3ba8035104a03649a181bd0052002c31a8a8b002a0144228801b00ba01a405c81ef0916015c0028a8b150202bc9678cc92bce0fac0014051804e012c01a801f0052005454580d9008a2a7c310800d0066) (ReplayFast.packedGroup 3 0x1f4002800f011214ec99f803324b2050c0e883470cea01740338080802f024cb4480c08027005c009933f0031004e00b8013003301f42dc8085000a0c1c0614013802e14ec05b925903fe0014007801921a60e14020809b06320ba411a8012803349640f2853b03a217b42da82270cfd005e03681730b7201f40028089001e4cfc92c808b00ae07441a38675008e0172007c2c32d1202dc99f8091022e02c40e882e90b7e02fc05e400d802a08ec05a4009806a011405994ba800f04a40424001a61e001c000800900320b2a004d30f000e01f40008099001e002406380ba8013003c006930f000e01f404c80092169))) (q (ReplayFast.packedGroup 2 0x22403e835100e202240578099025200143b6400381720264002800323e6050a005c00701324e1402580050f161c748eb8010800f4e1401e8099000a19dc32590db000e0054160800b0289001e01e809902f6001600780070b7a00240024007801e027c0448073000a001c035400f802e004c01b802f0b72) (q (ReplayFast.packedGroup 1 0xc00280488007000c003c06902e64e1400280990c961c04ad6808c80074e140028099000e002c001800f0012003403f400f8146007a005c00b000e) (ReplayFast.packedGroup 0 0x261e00040039385000a000c01780990215000e0039385005a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36352 : (runProg 6 (evenMask 217) (s36352,get4 s36352 0) p36352).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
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
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h16 h28 h30 h63 h64 h75 h78 h84 h90 h93 h96 h102 h107 h108 h116 h117 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36352 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4203 u96 96),(R Z7745 u28 28),(R u1 Z3 1)⟩,⟨Z943,(R Z5227 u93 93),Z943,Z943⟩,⟨(R u7 Z1986 7),Z6074,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2956 121),Z7062,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z166,(R Z4440 u96 96),Z166,Z166⟩,⟨(R u7 Z1148 7),(R (R Z5367 u90 90) u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R u107 (R Z2238 u75 75) 107) u108 108),(R Z6409 u28 28),(R (R u107 (R Z2238 u75 75) 107) u108 108),(R (R u107 (R Z2238 u75 75) 107) u108 108)⟩,⟨Z3339,(R Z7242 u75 75),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z369 71),(R Z4792 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1553,(R (R Z5515 u93 93) u96 96),Z1553,Z1553⟩,⟨(R u107 Z2432 107),Z6774,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3570,(R (R Z7413 u16 16) u28 28),Z3570,Z3570⟩⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),(R (R Z5082 u84 84) u90 90),(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨Z1792,Z5680,Z1792,Z1792⟩,⟨Z2659,(R Z6897 u108 108),Z2659,Z2659⟩,⟨Z3782,(R Z7590 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4288 u90 90),(R Z7772 u108 108),(R u65 Z22 65)⟩,⟨Z986,(R Z5266 u102 102),Z986,Z986⟩,⟨(R u71 Z2022 71),Z6150,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3020 57),(R Z7114 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4524 u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u120 Z1212 120),(R Z5406 u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2266 u43 43),(R Z6538 u28 28),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3386,(R Z7280 u75 75),Z3386,Z3386⟩⟩,⟨⟨(R u14 Z453 14),(R Z4818 u93 93),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5545 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2489,Z6809,Z2489,Z2489⟩,⟨Z3618,(R (R (R Z7449 u16 16) u28 28) u108 108),Z3618,Z3618⟩⟩,⟨⟨(R Z754 u75 75),(R (R Z5108 u84 84) u93 93),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨Z1825,(R Z5732 u102 102),Z1825,Z1825⟩,⟨Z2686,(R (R Z6942 u16 16) u108 108),Z2686,Z2686⟩,⟨Z3860,(R Z7621 u116 116),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4342,(R (R Z7813 u108 108) u116 116),(R u1 Z40 1)⟩,⟨Z1082,(R Z5319 u90 90),Z1082,Z1082⟩,⟨Z2083,Z6258,Z2083,Z2083⟩,⟨(R (R Z3118 u108 108) u116 116),Z7140,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u7 Z316 7),Z4655,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5437 u96 96),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2336,(R Z6674 u108 108),Z2336,Z2336⟩,⟨Z3447,Z7326,Z3447,Z3447⟩⟩,⟨⟨(R Z517 u43 43),Z4847,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u65 Z1703 65),(R Z5592 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6850,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3677,(R (R Z7477 u16 16) u116 116),Z3677,Z3677⟩⟩,⟨⟨(R u65 Z843 65),(R Z5133 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1851,Z5823,Z1851,Z1851⟩,⟨(R u63 Z2842 63),(R Z6992 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3882,(R Z7674 u108 108),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z88,(R Z4398 u93 93),(R Z7848 u116 116),Z88⟩,⟨Z1116,(R (R Z5342 u90 90) u96 96),Z1116,Z1116⟩,⟨Z2151,(R (R Z6342 u16 16) u116 116),Z2151,Z2151⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7178 u28 28) u75 75),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4757 u84 84) u102 102),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1392 u75 75),Z5467,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6741,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3517,Z7367,Z3517,Z3517⟩⟩,⟨⟨(R (R Z595 u75 75) u108 108),(R (R Z5059 u84 84) u93 93),(R (R Z595 u75 75) u108 108),(R (R Z595 u75 75) u108 108)⟩,⟨Z1754,(R Z5627 u96 96),Z1754,Z1754⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z6878 u108 108),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3737,(R Z7535 u108 108),Z3737,Z3737⟩⟩,⟨⟨Z884,(R Z5173 u84 84),Z884,Z884⟩,⟨Z1925,Z5994,Z1925,Z1925⟩,⟨(R u120 (R Z2928 u118 118) 120),(R Z7027 u108 108),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩,⟨Z4042,(R Z7716 u116 116),Z4042,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4258 u90 90) u93 93),(R Z7751 u28 28),(R u1 Z7 1)⟩,⟨(R Z966 u84 84),(R (R Z5236 u96 96) u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1993 7),(R Z6102 u75 75),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2963 121),(R Z7073 u16 16),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4447 u96 96),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u71 Z1163 71),(R Z5375 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2253,Z6430,Z2253,Z2253⟩,⟨Z3353,(R (R (R Z7253 u28 28) u75 75) u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z389 1),(R Z4799 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u63 Z1560 63),(R Z5522 u93 93),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2451 u127 127),(R Z6786 u16 16),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3579,(R (R Z7424 u16 16) u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5089 u84 84) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u107 Z1799 107),Z5691,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2663 u116 116),(R Z6911 u75 75),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3800,(R Z7594 u28 28),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4305 u90 90),Z7784,(R u65 Z27 65)⟩,⟨Z1044,Z5286,Z1044,Z1044⟩,⟨Z2041,Z6166,Z2041,Z2041⟩,⟨(R u57 Z3033 57),(R Z7124 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u14 Z267 14),(R Z4547 u102 102),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u57 Z1239 57),(R (R Z5420 u93 93) u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2310,(R (R Z6554 u28 28) u108 108),Z2310,Z2310⟩,⟨Z3424,(R (R Z7287 u75 75) u108 108),Z3424,Z3424⟩⟩,⟨⟨(R u14 Z459 14),(R Z4824 u93 93),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5560 u93 93),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2501 u108 108),(R Z6825 u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3633,(R Z7454 u16 16),Z3633,Z3633⟩⟩,⟨⟨(R Z806 u78 78),(R (R Z5115 u84 84) u96 96),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1829,(R Z5745 u102 102),Z1829,Z1829⟩,⟨(R u117 Z2758 117),(R Z6955 u108 108),(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨Z3864,(R Z7639 u108 108),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4372 u93 93) u96 96),(R Z7823 u108 108),(R u1 Z44 1)⟩,⟨Z1092,(R Z5325 u90 90),Z1092,Z1092⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6294 u16 16),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u62 Z3191 62),Z7147,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z320 71),Z4675,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1363 u28 28),Z5444,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2345 u125 125),(R Z6716 u16 16),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3456,Z7347,Z3456,Z3456⟩⟩,⟨⟨Z548,Z4860,Z548,Z548⟩,⟨Z1715,(R (R Z5600 u96 96) u102 102),Z1715,Z1715⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6858,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3707,Z7490,Z3707,Z3707⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5142 u84 84) u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1867 u116 116),Z5841,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z6996 u28 28),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩,⟨Z3895,(R (R Z7683 u108 108) u116 116),Z3895,Z3895⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4413 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1126 u118 118),(R (R Z5347 u90 90) u96 96),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2162,Z6358,Z2162,Z2162⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7185 u75 75),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4763 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z5483,(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R (R Z2396 u78 78) u102 102),Z6745,(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨Z3524,(R Z7384 u108 108),Z3524,Z3524⟩⟩,⟨⟨(R u14 Z602 14),(R Z5063 u84 84),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R Z1761 u102 102),(R Z5638 u96 96),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2617,Z6885,Z2617,Z2617⟩,⟨Z3753,(R Z7557 u108 108),Z3753,Z3753⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5185 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1934,(R Z6014 u108 108),Z1934,Z1934⟩,⟨(R u57 Z2939 57),(R Z7033 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R Z4135 u84 84) u93 93),(R Z7733 u28 28),(R (R Z4135 u84 84) u93 93),(R (R Z4135 u84 84) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4263 u90 90) u96 96),(R (R Z7755 u28 28) u108 108),(R u1 Z14 1)⟩,⟨Z971,(R Z5242 u96 96),Z971,Z971⟩,⟨(R u71 Z2007 71),Z6118,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7085 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z192 u84 84),Z4476,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u71 Z1171 71),(R Z5390 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2257,Z6474,Z2257,Z2257⟩,⟨Z3372,(R (R Z7261 u75 75) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z421 65),Z4803,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u63 Z1566 63),(R Z5530 u93 93),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2475 u64 64),Z6793,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3595,(R Z7438 u16 16),Z3595,Z3595⟩⟩,⟨⟨(R u7 Z723 7),(R Z5095 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1814,(R Z5709 u102 102),Z1814,Z1814⟩,⟨Z2669,Z6920,Z2669,Z2669⟩,⟨Z3825,Z7599,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4313 u93 93),(R Z7791 u108 108),(R u65 Z31 65)⟩,⟨(R u117 Z1053 117),Z5298,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2061,(R (R Z6194 u28 28) u75 75),Z2061,Z2061⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7130 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4571,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u57 Z1248 57),(R Z5425 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2319 u61 61),(R Z6594 u116 116),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3430,(R (R Z7297 u16 16) u28 28),Z3430,Z3430⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4830 u96 96),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u1 Z1672 1),(R Z5570 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2506 u108 108),(R Z6837 u116 116),(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3645,(R Z7460 u16 16),Z3645,Z3645⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z5120 u84 84) u96 96),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1833,Z5769,Z1833,Z1833⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6966,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,⟨Z3874,(R Z7646 u28 28),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4379 u93 93) u102 102),(R Z7830 u116 116),(R u65 Z64 65)⟩,⟨(R Z1102 u30 30),(R (R Z5330 u90 90) u93 93),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z6310 u16 16) u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3203 126),(R Z7156 u116 116),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4688,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1368,Z5452,Z1368,Z1368⟩,⟨(R u62 Z2354 62),Z6726,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3491,(R Z7357 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4866,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1729,(R (R Z5606 u96 96) u102 102),Z1729,Z1729⟩,⟨Z2579,(R Z6865 u108 108),Z2579,Z2579⟩,⟨Z3713,Z7506,Z3713,Z3713⟩⟩,⟨⟨Z864,(R Z5150 u84 84),Z864,Z864⟩,⟨Z1871,Z5958,Z1871,Z1871⟩,⟨(R u117 Z2863 117),Z7004,(R u117 Z2863 117),(R u117 Z2863 117)⟩,⟨(R Z3996 u93 93),(R Z7691 u28 28),(R Z3996 u93 93),(R Z3996 u93 93)⟩⟩⟩,⟨⟨⟨Z141,(R Z4423 u96 96),Z141,Z141⟩,⟨(R u7 Z1132 7),(R Z5355 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2185 u108 108),Z6374,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3319,(R (R (R Z7198 u16 16) u75 75) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z361 71),Z4782,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),Z5494,(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨Z2405,(R Z6756 u75 75),Z2405,Z2405⟩,⟨Z3546,(R Z7388 u108 108),Z3546,Z3546⟩⟩,⟨⟨(R Z647 u78 78),(R Z5071 u84 84),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1765,(R Z5655 u102 102),Z1765,Z1765⟩,⟨Z2632,Z6889,Z2632,Z2632⟩,⟨Z3759,Z7572,Z3759,Z3759⟩⟩,⟨⟨(R Z915 u90 90),(R Z5201 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1942,Z6029,Z1942,Z1942⟩,⟨(R u57 Z2946 57),(R Z7044 u75 75),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4168 u84 84),(R (R Z7737 u28 28) u108 108),(R Z4168 u84 84),(R Z4168 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4275 u90 90),(R (R (R Z7764 u28 28) u108 108) u116 116),(R u1 Z18 1)⟩,⟨Z977,Z5253,Z977,Z977⟩,⟨(R u71 Z2016 71),Z6134,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7101,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4495,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1182,(R Z5397 u90 90),Z1182,Z1182⟩,⟨Z2261,(R Z6518 u108 108),Z2261,Z2261⟩,⟨Z3380,(R (R Z7274 u75 75) u108 108),Z3380,Z3380⟩⟩,⟨⟨(R Z436 u75 75),(R (R Z4813 u93 93) u96 96),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R Z5536 u93 93) u102 102),(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z6802 u108 108),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3613,(R (R Z7445 u16 16) u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5102 u84 84) u93 93) u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1821,(R Z5725 u102 102),Z1821,Z1821⟩,⟨Z2676,(R (R Z6936 u16 16) u28 28),Z2676,Z2676⟩,⟨Z3837,(R Z7616 u116 116),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4319 u96 96),(R Z7801 u116 116),(R u1 Z36 1)⟩,⟨Z1076,(R (R Z5314 u90 90) u96 96),Z1076,Z1076⟩,⟨Z2074,(R (R Z6226 u75 75) u116 116),Z2074,Z2074⟩,⟨(R Z3092 u64 64),(R Z7134 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z305 7),Z4631,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5432 u96 96) u102 102),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2326,(R Z6622 u116 116),Z2326,Z2326⟩,⟨Z3441,(R (R Z7303 u16 16) u108 108),Z3441,Z3441⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4839,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R u65 Z1695 65),(R (R Z5587 u96 96) u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2535 121),(R Z6842 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3661,(R (R Z7470 u16 16) u108 108),Z3661,Z3661⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5127 u84 84) u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1837,Z5781,Z1837,Z1837⟩,⟨(R u62 Z2789 62),(R Z6978 u108 108),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3878,Z7661,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4384 u93 93),(R (R Z7838 u108 108) u116 116),(R u65 Z68 65)⟩,⟨Z1107,(R (R Z5335 u90 90) u93 93),Z1107,Z1107⟩,⟨(R u121 Z2128 121),(R Z6326 u16 16),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z7165 u116 116),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4752 u84 84) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1385,(R Z5459 u102 102),Z1385,Z1385⟩,⟨(R u62 Z2362 62),(R Z6733 u16 16),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3503,Z7362,Z3503,Z3503⟩⟩,⟨⟨Z584,Z4887,Z584,Z584⟩,⟨Z1741,(R Z5612 u96 96),Z1741,Z1741⟩,⟨Z2585,Z6871,Z2585,Z2585⟩,⟨Z3729,(R Z7520 u116 116),Z3729,Z3729⟩⟩,⟨⟨Z877,(R Z5165 u84 84),Z877,Z877⟩,⟨(R Z1897 u53 53),Z5978,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u120 Z2924 120),(R Z7020 u116 116),(R u120 Z2924 120),(R u120 Z2924 120)⟩,⟨Z4018,(R Z7701 u108 108),Z4018,Z4018⟩⟩⟩,⟨⟨⟨Z162,(R Z4429 u96 96),Z162,Z162⟩,⟨(R u7 Z1141 7),(R Z5361 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2226 107),Z6390,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3325,(R (R Z7217 u28 28) u75 75),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z365 71),(R Z4787 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z5510 u93 93) u96 96) u102 102),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u63 Z2417 63),(R Z6764 u16 16),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3564,(R Z7394 u108 108),Z3564,Z3564⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z5076 u84 84) u90 90),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1788,(R Z5661 u102 102),Z1788,Z1788⟩,⟨Z2655,Z6893,Z2655,Z2655⟩,⟨Z3764,Z7582,Z3764,Z3764⟩⟩,⟨⟨Z938,Z5216,Z938,Z938⟩,⟨Z1950,Z6050,Z1950,Z1950⟩,⟨(R u121 Z2951 121),Z7055,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4181 u84 84),(R Z7741 u28 28),(R Z4181 u84 84),(R Z4181 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4212 u102 102),(R (R Z7746 u28 28) u116 116),(R u1 Z4 1)⟩,⟨Z958,(R Z5228 u93 93),Z958,Z958⟩,⟨(R u7 Z1987 7),Z6082,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2957 121),(R Z7064 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z178,(R Z4442 u96 96),Z178,Z178⟩,⟨(R u7 Z1149 7),(R (R Z5368 u90 90) u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R u107 (R Z2239 u75 75) 107) u108 108),(R Z6410 u28 28),(R (R u107 (R Z2239 u75 75) 107) u108 108),(R (R u107 (R Z2239 u75 75) 107) u108 108)⟩,⟨Z3341,(R (R Z7244 u75 75) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z370 71),(R Z4793 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1554,(R (R Z5516 u93 93) u96 96),Z1554,Z1554⟩,⟨(R u107 Z2434 107),(R Z6775 u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3572,(R Z7414 u16 16),Z3572,Z3572⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R (R Z5083 u84 84) u90 90),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R u107 Z1793 107),Z5681,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R Z2660 u116 116),Z6898,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3783,(R Z7591 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4291 u90 90),(R Z7780 u116 116),(R u65 Z23 65)⟩,⟨Z989,Z5271,Z989,Z989⟩,⟨(R u71 Z2023 71),(R Z6154 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3022 57),(R Z7116 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z247,(R Z4532 u102 102),Z247,Z247⟩,⟨(R u120 Z1224 120),(R Z5410 u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2267 u43 43),(R Z6542 u28 28),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3388,(R (R Z7281 u75 75) u116 116),Z3388,Z3388⟩⟩,⟨⟨Z456,(R Z4819 u93 93),Z456,Z456⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5546 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2490,Z6812,Z2490,Z2490⟩,⟨Z3619,(R (R Z7450 u16 16) u28 28),Z3619,Z3619⟩⟩,⟨⟨Z791,(R (R Z5109 u84 84) u93 93),Z791,Z791⟩,⟨Z1826,(R Z5736 u102 102),Z1826,Z1826⟩,⟨(R Z2689 u56 56),(R (R Z6944 u16 16) u116 116),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3861,Z7622,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4362,(R Z7814 u108 108),(R u1 Z41 1)⟩,⟨Z1083,(R Z5320 u90 90),Z1083,Z1083⟩,⟨(R u57 Z2089 57),Z6262,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3120 u108 108),(R Z7141 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u7 Z317 7),Z4666,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1341,(R Z5438 u96 96),Z1341,Z1341⟩,⟨Z2339,(R Z6682 u116 116),Z2339,Z2339⟩,⟨Z3451,(R Z7328 u108 108),Z3451,Z3451⟩⟩,⟨⟨(R Z518 u43 43),(R Z4852 u102 102),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u65 Z1704 65),(R Z5593 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2547 121),(R Z6852 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3689,(R (R Z7481 u16 16) u116 116),Z3689,Z3689⟩⟩,⟨⟨(R u65 Z845 65),(R Z5136 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1857,Z5826,Z1857,Z1857⟩,⟨(R u63 Z2843 63),(R Z6993 u28 28),(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨Z3883,(R Z7676 u116 116),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4399 u93 93),(R (R Z7849 u108 108) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1119,(R (R Z5344 u90 90) u96 96),Z1119,Z1119⟩,⟨Z2157,(R Z6346 u16 16),Z2157,Z2157⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7179 u75 75),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z334,(R Z4758 u84 84),Z334,Z334⟩,⟨(R Z1393 u75 75),Z5471,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u126 Z2377 126),Z6742,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3519,Z7377,Z3519,Z3519⟩⟩,⟨⟨(R (R Z596 u75 75) u108 108),(R (R Z5060 u84 84) u96 96),(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨Z1758,(R Z5630 u96 96),Z1758,Z1758⟩,⟨(R Z2611 u118 118),(R (R Z6879 u108 108) u116 116),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3739,(R Z7544 u116 116),Z3739,Z3739⟩⟩,⟨⟨Z887,(R Z5176 u84 84),Z887,Z887⟩,⟨Z1927,Z5998,Z1927,Z1927⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),(R Z7029 u116 116),(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩,⟨(R Z4124 u84 84),(R Z7719 u108 108),(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4259 u90 90) u93 93),(R (R Z7752 u28 28) u116 116),(R u1 Z10 1)⟩,⟨(R Z967 u84 84),(R Z5237 u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1995 7),Z6106,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7076 u16 16),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z189,(R Z4448 u96 96),Z189,Z189⟩,⟨(R u71 Z1165 71),(R Z5376 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2254,(R Z6434 u108 108),Z2254,Z2254⟩,⟨Z3355,(R (R Z7254 u28 28) u75 75),Z3355,Z3355⟩⟩,⟨⟨(R u1 Z392 1),(R Z4800 u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u63 Z1562 63),(R Z5524 u93 93),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2454,(R Z6787 u16 16),Z2454,Z2454⟩,⟨Z3589,(R Z7428 u16 16),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z719 7),(R Z5090 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u107 Z1802 107),Z5693,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R Z2664 u116 116),(R (R Z6913 u75 75) u108 108),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3818,(R (R Z7595 u28 28) u116 116),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4306 u90 90),(R Z7785 u116 116),(R u65 Z28 65)⟩,⟨(R Z1046 u53 53),Z5290,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2052,(R (R Z6174 u16 16) u75 75),Z2052,Z2052⟩,⟨(R u121 Z3046 121),(R Z7126 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z270,(R Z4548 u102 102),Z270,Z270⟩,⟨(R u57 Z1242 57),(R Z5421 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2313,(R (R Z6562 u28 28) u116 116),Z2313,Z2313⟩,⟨Z3425,(R (R (R Z7288 u75 75) u108 108) u116 116),Z3425,Z3425⟩⟩,⟨⟨Z464,(R Z4826 u96 96),Z464,Z464⟩,⟨Z1659,(R Z5564 u93 93),Z1659,Z1659⟩,⟨(R Z2502 u108 108),(R Z6829 u28 28),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3641,(R Z7455 u16 16),Z3641,Z3641⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R (R (R Z5116 u84 84) u96 96) u102 102),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1830,Z5762,Z1830,Z1830⟩,⟨(R u117 Z2761 117),(R Z6957 u116 116),(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3866,(R Z7641 u116 116),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4374 u93 93),(R Z7825 u116 116),(R u1 Z45 1)⟩,⟨Z1095,(R (R (R Z5327 u90 90) u93 93) u96 96),Z1095,Z1095⟩,⟨(R u121 Z2115 121),(R Z6298 u16 16),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R Z7148 u108 108),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z4676,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1364 u28 28),Z5447,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2346 u125 125),(R Z6721 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3458,(R Z7349 u108 108),Z3458,Z3458⟩⟩,⟨⟨Z550,Z4861,Z550,Z550⟩,⟨Z1723,(R (R Z5601 u96 96) u102 102),Z1723,Z1723⟩,⟨Z2560,(R Z6859 u108 108),Z2560,Z2560⟩,⟨Z3708,(R Z7491 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5143 u84 84) u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5845,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u120 (R u117 Z2855 117) 120),(R (R Z6997 u28 28) u108 108),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩,⟨(R Z3978 u84 84),(R Z7684 u108 108),(R Z3978 u84 84),(R Z3978 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4415 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1127 u118 118),(R (R Z5350 u90 90) u96 96),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2171,(R Z6362 u28 28),Z2171,Z2171⟩,⟨(R u126 Z3302 126),(R (R Z7186 u75 75) u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4766 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1443 u90 90) u96 96),Z5486,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨Z2401,(R Z6746 u116 116),Z2401,Z2401⟩,⟨Z3528,Z7385,Z3528,Z3528⟩⟩,⟨⟨(R u14 Z609 14),(R Z5066 u84 84),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1762,(R Z5641 u96 96),Z1762,Z1762⟩,⟨Z2619,(R Z6886 u16 16),Z2619,Z2619⟩,⟨Z3754,(R Z7561 u108 108),Z3754,Z3754⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5193 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1937,Z6018,Z1937,Z1937⟩,⟨(R u57 Z2940 57),(R Z7037 u75 75),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4142 u84 84),(R Z7734 u28 28),(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4264 u90 90) u96 96),(R (R Z7757 u28 28) u116 116),(R u1 Z15 1)⟩,⟨Z973,(R Z5245 u96 96),Z973,Z973⟩,⟨(R u71 Z2010 71),Z6122,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7089,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4488,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5391 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2258,(R Z6478 u108 108),Z2258,Z2258⟩,⟨Z3373,(R Z7262 u75 75),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z422 65),Z4806,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u63 Z1569 63),(R (R Z5532 u93 93) u102 102),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R Z2477 u16 16) u64 64),Z6795,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3596,(R (R Z7440 u16 16) u108 108),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z725 7),(R Z5096 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1818,(R Z5710 u102 102),Z1818,Z1818⟩,⟨Z2670,Z6923,Z2670,Z2670⟩,⟨Z3830,(R Z7601 u108 108),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4314 u93 93),(R (R Z7792 u108 108) u116 116),(R u65 Z32 65)⟩,⟨(R u117 Z1056 117),Z5301,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u120 Z2062 120),(R Z6198 u75 75),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z3059 121),(R Z7131 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4582,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u57 Z1251 57),(R Z5426 u93 93),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2320 u61 61),Z6602,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3433,(R Z7298 u16 16),Z3433,Z3433⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4831 u96 96),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u65 Z1689 65),(R Z5572 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2507,(R Z6839 u28 28),Z2507,Z2507⟩,⟨Z3647,(R Z7462 u16 16),Z3647,Z3647⟩⟩,⟨⟨Z811,(R (R Z5121 u84 84) u96 96),Z811,Z811⟩,⟨Z1834,Z5772,Z1834,Z1834⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z6967 u108 108),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,⟨Z3875,(R (R Z7648 u28 28) u108 108),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4380 u93 93) u102 102),(R Z7833 u108 108),(R u65 Z65 65)⟩,⟨Z1103,(R (R Z5332 u90 90) u93 93),Z1103,Z1103⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6313 u16 16),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3205 126),Z7158,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4703,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1369,(R Z5454 u102 102),Z1369,Z1369⟩,⟨(R u62 Z2356 62),(R Z6727 u108 108),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3498,(R (R Z7358 u28 28) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),Z4881,(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z1734,(R Z5609 u96 96),Z1734,Z1734⟩,⟨Z2581,(R Z6867 u116 116),Z2581,Z2581⟩,⟨Z3715,(R Z7510 u116 116),Z3715,Z3715⟩⟩,⟨⟨Z866,(R Z5151 u84 84),Z866,Z866⟩,⟨Z1876,(R Z5962 u75 75),Z1876,Z1876⟩,⟨(R u120 Z2912 120),(R Z7005 u108 108),(R u120 Z2912 120),(R u120 Z2912 120)⟩,⟨Z4002,(R (R Z7693 u28 28) u108 108),Z4002,Z4002⟩⟩⟩,⟨⟨⟨Z158,(R Z4424 u96 96),Z158,Z158⟩,⟨(R u7 Z1135 7),(R Z5356 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2186 u108 108),Z6378,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3321,(R (R (R Z7200 u16 16) u75 75) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z362 71),(R Z4784 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1459,Z5497,Z1459,Z1459⟩,⟨(R u63 Z2409 63),(R Z6758 u75 75),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3547,(R Z7390 u116 116),Z3547,Z3547⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z5073 u84 84) u90 90),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1768,(R Z5656 u102 102),Z1768,Z1768⟩,⟨Z2635,Z6890,Z2635,Z2635⟩,⟨Z3760,(R Z7574 u108 108),Z3760,Z3760⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5202 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1943,Z6030,Z1943,Z1943⟩,⟨(R u57 Z2947 57),(R Z7047 u75 75),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4170 u84 84),(R Z7738 u28 28),(R Z4170 u84 84),(R Z4170 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4284 u90 90),(R (R Z7766 u28 28) u116 116),(R u65 Z19 65)⟩,⟨Z980,(R Z5258 u102 102),Z980,Z980⟩,⟨(R u71 Z2018 71),Z6138,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7103 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4506,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1193,(R Z5398 u90 90),Z1193,Z1193⟩,⟨Z2262,(R Z6526 u116 116),Z2262,Z2262⟩,⟨Z3382,(R (R Z7276 u75 75) u116 116),Z3382,Z3382⟩⟩,⟨⟨Z440,(R Z4814 u93 93),Z440,Z440⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R Z5540 u93 93) u102 102),(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨Z2482,(R Z6804 u116 116),Z2482,Z2482⟩,⟨Z3614,(R (R Z7446 u16 16) u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5103 u84 84) u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1822,(R Z5726 u102 102),Z1822,Z1822⟩,⟨Z2680,(R Z6937 u16 16),Z2680,Z2680⟩,⟨Z3854,Z7618,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4322,(R Z7808 u108 108),(R u1 Z37 1)⟩,⟨Z1077,(R Z5315 u90 90),Z1077,Z1077⟩,⟨(R u120 Z2075 120),(R Z6234 u16 16),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z7135 u28 28) u116 116),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),Z4644,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5433 u96 96),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2330,(R Z6638 u108 108),Z2330,Z2330⟩,⟨Z3443,(R (R Z7305 u16 16) u116 116),Z3443,Z3443⟩⟩,⟨⟨Z499,Z4842,Z499,Z499⟩,⟨(R u65 Z1698 65),(R Z5588 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6843 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3663,(R (R Z7472 u16 16) u116 116),Z3663,Z3663⟩⟩,⟨⟨(R u1 Z825 1),(R Z5128 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1838,Z5817,Z1838,Z1838⟩,⟨(R u62 Z2790 62),(R Z6980 u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3879,Z7667,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4392 u93 93),(R Z7839 u108 108),(R u65 Z69 65)⟩,⟨Z1110,(R (R Z5338 u90 90) u93 93),Z1110,Z1110⟩,⟨Z2136,(R Z6330 u16 16),Z2136,Z2136⟩,⟨(R u63 Z3228 63),(R Z7167 u108 108),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4753 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1388 u75 75),(R Z5462 u102 102),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6735,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3505,Z7364,Z3505,Z3505⟩⟩,⟨⟨Z586,Z4889,Z586,Z586⟩,⟨Z1746,(R Z5615 u96 96),Z1746,Z1746⟩,⟨Z2586,(R Z6872 u116 116),Z2586,Z2586⟩,⟨Z3732,(R Z7525 u28 28),Z3732,Z3732⟩⟩,⟨⟨Z878,(R Z5166 u84 84),Z878,Z878⟩,⟨(R u117 Z1909 117),Z5982,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),Z7022,(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩,⟨Z4022,(R Z7703 u116 116),Z4022,Z4022⟩⟩⟩,⟨⟨⟨Z163,(R Z4430 u96 96),Z163,Z163⟩,⟨(R u7 Z1143 7),(R (R Z5363 u90 90) u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2232 107),(R Z6394 u116 116),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3326,(R Z7221 u75 75),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4788 u90 90) u102 102),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5511 u93 93) u96 96),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2423 u43 43),Z6770,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3566,(R (R Z7401 u16 16) u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u14 Z659 14),(R (R Z5078 u84 84) u90 90),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨(R Z1789 u43 43),Z5665,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2656,Z6894,Z2656,Z2656⟩,⟨Z3776,(R Z7586 u116 116),Z3776,Z3776⟩⟩,⟨⟨Z940,Z5217,Z940,Z940⟩,⟨Z1977,Z6054,Z1977,Z1977⟩,⟨(R u121 Z2952 121),Z7057,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4184 u84 84),(R Z7742 u28 28),(R Z4184 u84 84),(R Z4184 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4232,(R Z7747 u28 28),(R u1 Z5 1)⟩,⟨Z961,(R Z5229 u93 93),Z961,Z961⟩,⟨(R u7 Z1990 7),(R Z6086 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2961 121),(R Z7066 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z182,(R Z4443 u96 96),Z182,Z182⟩,⟨(R u71 Z1158 71),(R (R Z5371 u90 90) u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R u107 (R Z2240 u75 75) 107) u108 108),Z6418,(R (R u107 (R Z2240 u75 75) 107) u108 108),(R (R u107 (R Z2240 u75 75) 107) u108 108)⟩,⟨Z3351,(R (R Z7248 u28 28) u75 75),Z3351,Z3351⟩⟩,⟨⟨Z386,(R Z4794 u90 90),Z386,Z386⟩,⟨Z1556,(R (R Z5519 u93 93) u96 96),Z1556,Z1556⟩,⟨(R u107 Z2438 107),(R (R Z6783 u16 16) u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3574,(R Z7417 u16 16),Z3574,Z3574⟩⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),(R (R Z5086 u84 84) u90 90),(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R u14 Z678 14) u16 16) u30 30)⟩,⟨(R u107 Z1796 107),Z5685,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R Z2661 u116 116),(R Z6899 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3789,(R Z7592 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4292 u90 90),Z7782,(R u65 Z25 65)⟩,⟨(R Z992 u28 28),Z5272,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2030,Z6158,Z2030,Z2030⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7118 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u14 Z258 14),(R Z4535 u102 102),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5418 u93 93) u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2295,(R Z6546 u28 28),Z2295,Z2295⟩,⟨Z3413,(R Z7282 u75 75),Z3413,Z3413⟩⟩,⟨⟨(R u14 Z457 14),(R Z4820 u93 93),(R u14 Z457 14),(R u14 Z457 14)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5549 u93 93),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2495,(R Z6816 u116 116),Z2495,Z2495⟩,⟨Z3620,(R (R (R Z7451 u16 16) u28 28) u116 116),Z3620,Z3620⟩⟩,⟨⟨Z802,(R (R Z5110 u84 84) u93 93),Z802,Z802⟩,⟨Z1827,(R Z5738 u102 102),Z1827,Z1827⟩,⟨(R Z2692 u56 56),Z6953,(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3862,(R Z7627 u108 108),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4370 u93 93) u96 96),(R Z7819 u108 108),(R u1 Z42 1)⟩,⟨Z1088,(R Z5321 u90 90),Z1088,Z1088⟩,⟨(R u57 Z2100 57),Z6274,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7143 u116 116),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u71 Z318 71),Z4667,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1358,(R Z5441 u96 96),Z1358,Z1358⟩,⟨(R Z2342 u125 125),(R (R Z6694 u108 108) u116 116),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3452,Z7337,Z3452,Z3452⟩⟩,⟨⟨(R Z519 u43 43),(R Z4853 u102 102),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1706,(R Z5596 u96 96),Z1706,Z1706⟩,⟨(R u121 Z2548 121),(R Z6854 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3691,(R (R (R Z7484 u16 16) u108 108) u116 116),Z3691,Z3691⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5138 u84 84) u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1865 u108 108) u116 116),Z5830,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z6994 u28 28),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,⟨Z3885,(R Z7678 u108 108),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4400 u93 93),(R Z7850 u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1124 u118 118),(R (R Z5345 u90 90) u96 96),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2159,Z6350,Z2159,Z2159⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7182 u75 75),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4761 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1430,Z5481,Z1430,Z1430⟩,⟨(R u126 Z2380 126),Z6743,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3521,(R Z7381 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R (R Z597 u75 75) u108 108),(R Z5061 u84 84),(R (R Z597 u75 75) u108 108),(R (R Z597 u75 75) u108 108)⟩,⟨(R Z1759 u102 102),(R Z5632 u96 96),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6880 u108 108),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3741,(R Z7553 u108 108),Z3741,Z3741⟩⟩,⟨⟨Z897,(R Z5178 u84 84),Z897,Z897⟩,⟨Z1928,Z6002,Z1928,Z1928⟩,⟨(R u57 Z2933 57),(R Z7031 u108 108),(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨(R (R Z4126 u84 84) u90 90),(R Z7721 u116 116),(R (R Z4126 u84 84) u90 90),(R (R Z4126 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4260 u90 90) u93 93),(R Z7753 u28 28),(R u1 Z12 1)⟩,⟨(R Z968 u84 84),(R Z5239 u96 96),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1996 7),(R Z6110 u16 16),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2965,(R (R Z7078 u16 16) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R Z190 u84 84),(R Z4462 u96 96),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1167 71),(R Z5377 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2255,(R Z6442 u116 116),Z2255,Z2255⟩,⟨Z3357,(R (R (R Z7255 u28 28) u75 75) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z398 1),Z4801,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u63 Z1563 63),(R Z5525 u93 93),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2459,(R (R Z6789 u16 16) u108 108),Z2459,Z2459⟩,⟨Z3591,(R (R Z7430 u16 16) u108 108),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5091 u84 84) u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u107 Z1805 107),Z5696,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2665,(R (R Z6915 u75 75) u116 116),Z2665,Z2665⟩,⟨Z3823,(R Z7596 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4307 u90 90),(R Z7787 u108 108),(R u65 Z29 65)⟩,⟨(R Z1047 u53 53),Z5292,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R Z2053 u56 56),(R Z6178 u75 75),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7128 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R Z294 u78 78),Z4560,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u57 Z1244 57),(R Z5423 u93 93),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2316 u61 61),Z6570,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3427,(R (R Z7289 u75 75) u108 108),Z3427,Z3427⟩⟩,⟨⟨Z470,(R (R Z4827 u96 96) u102 102),Z470,Z470⟩,⟨(R u1 Z1663 1),(R Z5566 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2503 u108 108),Z6830,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3642,(R (R Z7457 u16 16) u108 108),Z3642,Z3642⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R (R Z5117 u84 84) u96 96),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1831,Z5766,Z1831,Z1831⟩,⟨(R u117 Z2764 117),(R Z6961 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨Z3868,(R Z7643 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4376 u93 93),(R Z7827 u108 108),(R u65 Z62 65)⟩,⟨(R Z1098 u30 30),(R (R Z5328 u90 90) u93 93),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2117 121),(R Z6306 u16 16),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3200 126),Z7152,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4686,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1365 u28 28),Z5448,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2348,Z6724,Z2348,Z2348⟩,⟨Z3488,(R Z7353 u28 28),Z3488,Z3488⟩⟩,⟨⟨Z555,Z4862,Z555,Z555⟩,⟨Z1724,(R (R Z5602 u96 96) u102 102),Z1724,Z1724⟩,⟨Z2573,(R Z6861 u116 116),Z2573,Z2573⟩,⟨Z3710,Z7495,Z3710,Z3710⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5146 u84 84) u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1869 u108 108) u116 116),Z5855,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u120 Z2857 120),(R (R Z6999 u28 28) u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨(R Z3986 u90 90),(R Z7688 u28 28),(R Z3986 u90 90),(R Z3986 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4416 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1128 u118 118),(R (R Z5352 u90 90) u102 102),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2180,Z6366,Z2180,Z2180⟩,⟨(R u126 (R u120 Z3304 120) 126),(R (R (R Z7192 u16 16) u28 28) u75 75),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4768 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5488,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2403,(R (R Z6749 u16 16) u75 75),Z2403,Z2403⟩,⟨Z3531,(R Z7386 u116 116),Z3531,Z3531⟩⟩,⟨⟨Z625,(R Z5067 u84 84),Z625,Z625⟩,⟨(R Z1763 u102 102),(R Z5645 u96 96),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2620,Z6887,Z2620,Z2620⟩,⟨Z3756,(R Z7563 u108 108),Z3756,Z3756⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5195 u90 90) u96 96),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1939,(R Z6022 u116 116),Z1939,Z1939⟩,⟨(R u57 Z2941 57),(R (R Z7038 u16 16) u75 75),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4150 u84 84),(R Z7735 u28 28),(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4266 u90 90),(R (R Z7759 u28 28) u108 108),(R u1 Z16 1)⟩,⟨Z974,(R Z5247 u102 102),Z974,Z974⟩,⟨(R u71 Z2012 71),Z6126,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7091 u108 108),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4490,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1174 71),(R Z5392 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2259,Z6498,Z2259,Z2259⟩,⟨Z3375,(R Z7266 u75 75),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z430 65),Z4807,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1574,(R (R Z5534 u93 93) u102 102),Z1574,Z1574⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z6796 u28 28),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3609,(R (R Z7442 u16 16) u116 116),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z733 71),(R Z5097 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1819,(R Z5711 u102 102),Z1819,Z1819⟩,⟨Z2674,Z6926,Z2674,Z2674⟩,⟨Z3833,(R Z7603 u116 116),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4315 u93 93),(R Z7799 u108 108),(R u65 Z33 65)⟩,⟨(R u117 Z1062 117),Z5305,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u120 Z2064 120),(R Z6202 u75 75),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7132 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z302 7),Z4584,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 Z1276 121),(R Z5429 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2323,Z6610,Z2323,Z2323⟩,⟨Z3434,(R Z7300 u16 16),Z3434,Z3434⟩⟩,⟨⟨(R Z490 u90 90),(R Z4832 u96 96),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u65 Z1692 65),(R Z5575 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2509 57),(R Z6840 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3649,(R (R Z7464 u16 16) u108 108),Z3649,Z3649⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5122 u84 84) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1835,Z5774,Z1835,Z1835⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6976,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,⟨Z3876,Z7654,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4382 u93 93),(R Z7835 u116 116),(R u65 Z66 65)⟩,⟨Z1104,(R (R Z5333 u90 90) u93 93),Z1104,Z1104⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6314 u16 16),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3206 126),(R Z7159 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4704,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1372,(R Z5456 u102 102),Z1372,Z1372⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z6729 u116 116),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3500,(R Z7359 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4883,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1736,(R Z5610 u96 96),Z1736,Z1736⟩,⟨Z2582,Z6869,Z2582,Z2582⟩,⟨Z3725,(R Z7512 u28 28),Z3725,Z3725⟩⟩,⟨⟨Z869,(R Z5152 u84 84),Z869,Z869⟩,⟨Z1893,(R Z5970 u16 16),Z1893,Z1893⟩,⟨(R u120 Z2913 120),Z7010,(R u120 Z2913 120),(R u120 Z2913 120)⟩,⟨(R Z4006 u102 102),(R (R Z7695 u28 28) u116 116),(R Z4006 u102 102),(R Z4006 u102 102)⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4427 u96 96) u102 102),Z159,Z159⟩,⟨(R u7 Z1137 7),(R Z5357 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2187,Z6382,Z2187,Z2187⟩,⟨Z3322,(R Z7209 u75 75),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4785 u90 90) u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1461,Z5501,Z1461,Z1461⟩,⟨(R u63 Z2411 63),(R Z6759 u75 75),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3550,(R Z7392 u108 108),Z3550,Z3550⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R (R Z5074 u84 84) u90 90) u93 93),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1771,(R Z5657 u102 102),Z1771,Z1771⟩,⟨Z2651,(R Z6891 u28 28),Z2651,Z2651⟩,⟨Z3762,(R Z7578 u28 28),Z3762,Z3762⟩⟩,⟨⟨Z917,(R Z5203 u90 90),Z917,Z917⟩,⟨Z1945,(R Z6042 u16 16),Z1945,Z1945⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z7049 u75 75) u108 108),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨(R Z4171 u84 84),(R (R Z7739 u28 28) u116 116),(R Z4171 u84 84),(R Z4171 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4286 u90 90),(R (R Z7768 u28 28) u116 116),(R u65 Z20 65)⟩,⟨Z982,(R Z5262 u102 102),Z982,Z982⟩,⟨(R u71 Z2019 71),Z6142,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3018,(R Z7108 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4508,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1205 u56 56),(R Z5401 u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2264 u43 43),(R Z6533 u28 28),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3384,(R Z7278 u75 75),Z3384,Z3384⟩⟩,⟨⟨(R u14 Z446 14),(R (R Z4815 u93 93) u102 102),(R u14 Z446 14),(R u14 Z446 14)⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R Z5543 u93 93),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨Z2484,Z6807,Z2484,Z2484⟩,⟨Z3615,(R (R Z7447 u16 16) u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5104 u84 84) u93 93) u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1823,(R Z5727 u102 102),Z1823,Z1823⟩,⟨Z2681,(R Z6939 u16 16),Z2681,Z2681⟩,⟨Z3858,(R Z7619 u108 108),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4330,(R Z7810 u116 116),(R u1 Z38 1)⟩,⟨Z1079,(R (R Z5316 u90 90) u102 102),Z1079,Z1079⟩,⟨(R u120 Z2076 120),Z6238,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7136 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),Z4650,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5435 u96 96),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2332,(R Z6646 u116 116),Z2332,Z2332⟩,⟨Z3445,Z7314,Z3445,Z3445⟩⟩,⟨⟨Z514,Z4843,Z514,Z514⟩,⟨(R u65 Z1700 65),(R Z5590 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2541 121),(R (R Z6844 u28 28) u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3671,(R Z7474 u16 16),Z3671,Z3671⟩⟩,⟨⟨(R u1 Z827 1),(R Z5131 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1845,Z5818,Z1845,Z1845⟩,⟨(R u62 Z2792 62),Z6986,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3880,(R Z7671 u116 116),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4394 u93 93),(R Z7840 u116 116),(R u65 Z70 65)⟩,⟨Z1113,(R (R Z5340 u90 90) u96 96),Z1113,Z1113⟩,⟨Z2140,(R (R Z6334 u16 16) u108 108),Z2140,Z2140⟩,⟨(R u63 Z3230 63),(R (R Z7168 u108 108) u116 116),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4754 u84 84) u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1390 u75 75),Z5465,(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u62 Z2365 62),(R Z6738 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3506,Z7365,Z3506,Z3506⟩⟩,⟨⟨Z589,Z4892,Z589,Z589⟩,⟨Z1752,(R Z5625 u96 96),Z1752,Z1752⟩,⟨Z2596,(R Z6874 u108 108),Z2596,Z2596⟩,⟨Z3733,(R (R Z7529 u28 28) u116 116),Z3733,Z3733⟩⟩,⟨⟨Z879,(R Z5170 u84 84),Z879,Z879⟩,⟨(R u117 Z1914 117),Z5986,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z7023 u108 108),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,⟨Z4026,Z7706,Z4026,Z4026⟩⟩⟩,⟨⟨⟨Z164,(R Z4431 u96 96),Z164,Z164⟩,⟨(R u7 Z1145 7),(R (R Z5365 u90 90) u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R u107 Z2236 107) u108 108),Z6398,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3333,(R Z7232 u75 75),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z367 71),(R Z4789 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5513 u93 93) u96 96),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u107 Z2428 107),Z6772,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3568,(R Z7405 u16 16),Z3568,Z3568⟩⟩,⟨⟨(R (R (R u14 Z673 14) u16 16) u30 30),(R (R Z5080 u84 84) u90 90),(R (R (R u14 Z673 14) u16 16) u30 30),(R (R (R u14 Z673 14) u16 16) u30 30)⟩,⟨(R Z1790 u43 43),Z5666,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2657,Z6895,Z2657,Z2657⟩,⟨Z3778,(R Z7588 u28 28),Z3778,Z3778⟩⟩,⟨⟨Z941,(R Z5223 u93 93),Z941,Z941⟩,⟨(R u7 Z1981 7),(R Z6062 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2953 121),(R Z7058 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4191 u90 90),(R Z7743 u28 28),(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4254 u90 90),(R (R Z7750 u28 28) u108 108),(R u1 Z6 1)⟩,⟨(R Z964 u84 84),(R Z5233 u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1992 7),(R Z6094 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2962 121),(R (R Z7072 u16 16) u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z185,(R Z4446 u96 96),Z185,Z185⟩,⟨(R u71 Z1161 71),(R Z5374 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 (R Z2241 u75 75) 107),Z6426,(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨Z3352,(R (R Z7251 u28 28) u75 75),Z3352,Z3352⟩⟩,⟨⟨Z387,(R Z4797 u90 90),Z387,Z387⟩,⟨(R u63 Z1557 63),(R (R Z5521 u93 93) u102 102),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u107 Z2440 107),(R Z6784 u16 16),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3575,(R (R Z7419 u16 16) u108 108),Z3575,Z3575⟩⟩,⟨⟨Z705,(R (R Z5088 u84 84) u93 93),Z705,Z705⟩,⟨Z1797,Z5687,Z1797,Z1797⟩,⟨(R Z2662 u116 116),Z6900,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3799,(R (R Z7593 u28 28) u108 108),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4295 u90 90),(R Z7783 u108 108),(R u65 Z26 65)⟩,⟨Z1023,Z5275,Z1023,Z1023⟩,⟨Z2031,(R Z6162 u116 116),Z2031,Z2031⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7122,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u14 Z262 14),(R Z4546 u102 102),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1235,(R Z5419 u93 93),Z1235,Z1235⟩,⟨Z2304,(R Z6550 u28 28),Z2304,Z2304⟩,⟨Z3422,(R (R Z7283 u75 75) u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u14 Z458 14),(R Z4821 u93 93),(R u14 Z458 14),(R u14 Z458 14)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z5559 u93 93),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2500,Z6823,Z2500,Z2500⟩,⟨Z3632,(R (R Z7452 u16 16) u28 28),Z3632,Z3632⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z5113 u84 84) u93 93),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1828,(R Z5741 u102 102),Z1828,Z1828⟩,⟨(R u117 Z2757 117),Z6954,(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨Z3863,Z7637,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4371 u93 93) u96 96),(R Z7821 u116 116),(R u1 Z43 1)⟩,⟨Z1089,(R Z5322 u90 90),Z1089,Z1089⟩,⟨(R u57 Z2102 57),(R Z6278 u108 108),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3123 u108 108) u116 116),Z7146,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u71 Z319 71),Z4668,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1362 u28 28),(R Z5443 u102 102),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2344 u125 125),Z6713,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3454,(R Z7339 u108 108),Z3454,Z3454⟩⟩,⟨⟨Z546,(R Z4857 u102 102),Z546,Z546⟩,⟨Z1712,(R (R Z5598 u96 96) u102 102),Z1712,Z1712⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6856,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3696,(R (R Z7488 u16 16) u116 116),Z3696,Z3696⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5141 u84 84) u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1866 u108 108),Z5838,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z6995 u28 28),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩,⟨Z3886,(R Z7682 u108 108),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4403 u93 93),(R (R Z7851 u108 108) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1125 u118 118),(R (R Z5346 u90 90) u96 96),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2161,Z6354,Z2161,Z2161⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7184 u75 75) u108 108),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4762 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),Z5482,(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R u126 Z2386 126),(R Z6744 u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3522,Z7383,Z3522,Z3522⟩⟩,⟨⟨Z599,(R (R Z5062 u84 84) u102 102),Z599,Z599⟩,⟨(R Z1760 u102 102),(R Z5636 u96 96),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2613,(R Z6884 u75 75),Z2613,Z2613⟩,⟨Z3750,(R Z7555 u116 116),Z3750,Z3750⟩⟩,⟨⟨Z909,(R Z5181 u84 84),Z909,Z909⟩,⟨Z1931,Z6010,Z1931,Z1931⟩,⟨(R u57 Z2937 57),(R (R Z7032 u108 108) u116 116),(R u57 Z2937 57),(R u57 Z2937 57)⟩,⟨(R Z4131 u84 84),(R Z7727 u108 108),(R Z4131 u84 84),(R Z4131 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4262 u90 90) u96 96),(R Z7754 u28 28),(R u1 Z13 1)⟩,⟨Z969,(R Z5241 u96 96),Z969,Z969⟩,⟨(R u7 Z1997 7),Z6114,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7080 u16 16) u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4464 u96 96),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u71 Z1169 71),(R Z5380 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2256,Z6458,Z2256,Z2256⟩,⟨Z3359,(R Z7259 u75 75),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z418 65),(R Z4802 u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1565,(R Z5526 u93 93),Z1565,Z1565⟩,⟨Z2465,(R (R Z6791 u16 16) u116 116),Z2465,Z2465⟩,⟨Z3593,(R (R Z7434 u16 16) u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z722 7),(R Z5092 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u107 Z1808 107),Z5700,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2668,Z6918,Z2668,Z2668⟩,⟨Z3824,Z7598,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4308 u90 90),(R Z7789 u116 116),(R u65 Z30 65)⟩,⟨(R Z1049 u53 53),Z5293,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z2055 u56 56),(R Z6190 u75 75),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z3048 121),(R Z7129 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4562,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u57 Z1245 57),(R Z5424 u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2318 u61 61),(R Z6586 u108 108),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3428,(R (R Z7290 u75 75) u116 116),Z3428,Z3428⟩⟩,⟨⟨Z481,(R Z4828 u96 96),Z481,Z481⟩,⟨(R u1 Z1666 1),(R Z5567 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2505 u108 108),Z6833,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3644,(R (R Z7459 u16 16) u116 116),Z3644,Z3644⟩⟩,⟨⟨(R Z809 u96 96),(R (R Z5119 u84 84) u96 96),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1832,Z5768,Z1832,Z1832⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6965,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,⟨Z3873,(R Z7645 u28 28),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4377 u93 93) u102 102),(R (R Z7828 u108 108) u116 116),(R u65 Z63 65)⟩,⟨(R Z1101 u30 30),(R (R (R Z5329 u90 90) u93 93) u102 102),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2119 121),(R (R Z6309 u16 16) u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3202 126),(R Z7154 u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4687,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1366 u28 28),Z5449,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u62 Z2351 62),Z6725,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3489,(R Z7356 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z561,Z4863,Z561,Z561⟩,⟨Z1726,(R (R Z5603 u96 96) u102 102),Z1726,Z1726⟩,⟨Z2576,Z6864,Z2576,Z2576⟩,⟨Z3712,(R Z7499 u116 116),Z3712,Z3712⟩⟩,⟨⟨(R u65 Z856 65),(R Z5149 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1870 u108 108) u116 116),Z5954,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u120 Z2858 120),Z7003,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨(R Z3988 u90 90),(R Z7690 u28 28),(R Z3988 u90 90),(R Z3988 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4422 u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1129,(R Z5353 u90 90),Z1129,Z1129⟩,⟨(R Z2183 u108 108),Z6370,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3318,(R (R Z7196 u16 16) u75 75),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z344 7),Z4778,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1445 u84 84) u96 96),Z5492,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u63 Z2404 63),(R (R Z6754 u28 28) u75 75),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3545,Z7387,Z3545,Z3545⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z5068 u84 84),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R Z1764 u102 102),(R Z5653 u102 102),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2623,Z6888,Z2623,Z2623⟩,⟨Z3757,(R Z7568 u28 28),Z3757,Z3757⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5196 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1940,Z6026,Z1940,Z1940⟩,⟨(R u57 Z2945 57),(R (R Z7043 u28 28) u75 75),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4162 u84 84),(R Z7736 u28 28),(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4274 u90 90),(R (R Z7763 u28 28) u108 108),(R u1 Z17 1)⟩,⟨Z976,Z5252,Z976,Z976⟩,⟨(R u71 Z2013 71),(R Z6130 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7097 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4494,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5395 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2260,Z6502,Z2260,Z2260⟩,⟨Z3378,(R Z7272 u75 75),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z431 65),Z4811,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1600 u93 93) u96 96),(R (R Z5535 u93 93) u102 102),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R (R Z2479 u16 16) u64 64),Z6800,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3611,(R (R Z7444 u16 16) u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u71 Z739 71),(R Z5100 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1820,(R Z5715 u102 102),Z1820,Z1820⟩,⟨Z2675,(R Z6928 u108 108),Z2675,Z2675⟩,⟨Z3835,(R Z7614 u108 108),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4316 u93 93),Z7800,(R u65 Z34 65)⟩,⟨(R Z1070 u93 93),(R (R Z5313 u90 90) u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u120 Z2073 120),(R (R Z6218 u75 75) u108 108),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3071,(R (R Z7133 u28 28) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z304 7),Z4624,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1277 121),(R Z5431 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2325,(R Z6614 u108 108),Z2325,Z2325⟩,⟨Z3437,(R Z7301 u16 16),Z3437,Z3437⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4836 u96 96),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u65 Z1694 65),(R Z5579 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2515 57),(R Z6841 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3651,(R Z7468 u16 16),Z3651,Z3651⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5125 u84 84) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1836,Z5777,Z1836,Z1836⟩,⟨(R (R u117 Z2771 117) u125 125),Z6977,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,⟨Z3877,(R Z7656 u108 108),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4383 u93 93),(R Z7837 u108 108),(R u65 Z67 65)⟩,⟨Z1105,(R (R Z5334 u90 90) u93 93),Z1105,Z1105⟩,⟨(R u121 Z2126 121),(R Z6318 u16 16),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3209 126),(R Z7163 u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4751 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1376,(R Z5458 u102 102),Z1376,Z1376⟩,⟨(R u62 Z2360 62),Z6732,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3501,(R (R Z7360 u28 28) u116 116),Z3501,Z3501⟩⟩,⟨⟨Z583,Z4884,Z583,Z583⟩,⟨Z1740,(R Z5611 u96 96),Z1740,Z1740⟩,⟨Z2584,(R Z6870 u108 108),Z2584,Z2584⟩,⟨Z3726,Z7516,Z3726,Z3726⟩⟩,⟨⟨Z875,(R Z5155 u84 84),Z875,Z875⟩,⟨(R Z1894 u53 53),Z5974,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u120 Z2914 120),Z7016,(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨Z4010,Z7699,Z4010,Z4010⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4428 u96 96) u102 102),Z161,Z161⟩,⟨(R u7 Z1139 7),(R Z5358 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2188 u108 108),(R Z6386 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3323,(R (R Z7211 u75 75) u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4786 u90 90) u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5509 u93 93) u96 96),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u63 Z2415 63),(R (R Z6760 u75 75) u108 108),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3563,(R (R Z7393 u108 108) u116 116),Z3563,Z3563⟩⟩,⟨⟨(R Z651 u93 93),(R (R (R Z5075 u84 84) u90 90) u96 96),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1787 u43 43),(R Z5658 u102 102),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2652,Z6892,Z2652,Z2652⟩,⟨Z3763,Z7579,Z3763,Z3763⟩⟩,⟨⟨Z926,(R Z5206 u90 90),Z926,Z926⟩,⟨Z1949,Z6046,Z1949,Z1949⟩,⟨(R u121 Z2949 121),(R (R Z7051 u75 75) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4172 u84 84),(R Z7740 u28 28),(R Z4172 u84 84),(R Z4172 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4287 u90 90),Z7770,(R u65 Z21 65)⟩,⟨Z983,(R Z5263 u102 102),Z983,Z983⟩,⟨(R u71 Z2021 71),Z6146,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7112,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4516 u102 102),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1207 u56 56),(R Z5403 u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2265 u43 43),(R Z6534 u28 28),(R Z2265 u43 43),(R Z2265 u43 43)⟩,⟨Z3385,(R (R Z7279 u75 75) u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u14 Z452 14),(R Z4816 u93 93),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5544 u93 93),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2488,(R Z6808 u28 28),Z2488,Z2488⟩,⟨Z3616,(R (R Z7448 u16 16) u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5105 u84 84) u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1824,(R Z5730 u102 102),Z1824,Z1824⟩,⟨Z2682,(R Z6940 u16 16),Z2682,Z2682⟩,⟨Z3859,Z7620,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4338,(R Z7812 u108 108),(R u1 Z39 1)⟩,⟨Z1080,(R Z5317 u90 90),Z1080,Z1080⟩,⟨(R Z2078 u102 102),(R Z6254 u28 28),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7139,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),Z4654,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1312 u28 28),(R Z5436 u96 96),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2334,Z6654,Z2334,Z2334⟩,⟨Z3446,(R Z7322 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R Z515 u43 43),Z4844,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u65 Z1701 65),(R Z5591 u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2542 121),(R (R Z6846 u28 28) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3675,(R (R Z7475 u16 16) u108 108),Z3675,Z3675⟩⟩,⟨⟨(R u65 Z840 65),(R Z5132 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1848,Z5821,Z1848,Z1848⟩,⟨Z2825,(R Z6990 u116 116),Z2825,Z2825⟩,⟨Z3881,Z7673,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4396 u93 93),(R (R Z7844 u108 108) u116 116),(R u65 Z71 65)⟩,⟨Z1114,(R (R (R Z5341 u90 90) u96 96) u102 102),Z1114,Z1114⟩,⟨Z2149,(R Z6338 u16 16),Z2149,Z2149⟩,⟨(R u63 Z3231 63),(R Z7169 u108 108),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4755 u84 84) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1391 u75 75),Z5466,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6739,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3512,(R Z7366 u108 108),Z3512,Z3512⟩⟩,⟨⟨(R (R Z594 u75 75) u108 108),(R Z5058 u84 84),(R (R Z594 u75 75) u108 108),(R (R Z594 u75 75) u108 108)⟩,⟨Z1753,(R Z5626 u96 96),Z1753,Z1753⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z6876 u116 116),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3735,Z7533,Z3735,Z3735⟩⟩,⟨⟨Z882,(R Z5172 u84 84),Z882,Z882⟩,⟨(R Z1919 u102 102),(R Z5990 u28 28),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),(R Z7025 u116 116),(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩,⟨Z4030,(R Z7714 u108 108),Z4030,Z4030⟩⟩⟩,⟨⟨⟨Z165,(R Z4432 u96 96),Z165,Z165⟩,⟨(R u7 Z1146 7),(R (R Z5366 u90 90) u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R u107 (R Z2237 u75 75) 107) u108 108),Z6406,(R (R u107 (R Z2237 u75 75) 107) u108 108),(R (R u107 (R Z2237 u75 75) 107) u108 108)⟩,⟨Z3337,(R (R Z7234 u75 75) u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z368 71),(R Z4791 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R (R Z1547 u78 78) u90 90) u93 93) u96 96),(R (R Z5514 u93 93) u96 96),(R (R (R (R Z1547 u78 78) u90 90) u93 93) u96 96),(R (R (R (R Z1547 u78 78) u90 90) u93 93) u96 96)⟩,⟨Z2429,Z6773,Z2429,Z2429⟩,⟨Z3569,(R (R Z7407 u16 16) u108 108),Z3569,Z3569⟩⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),(R (R Z5081 u84 84) u90 90),(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨(R Z1791 u43 43),Z5670,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2658,Z6896,Z2658,Z2658⟩,⟨Z3780,(R Z7589 u28 28),Z3780,Z3780⟩⟩,⟨⟨Z942,(R (R Z5224 u93 93) u102 102),Z942,Z942⟩,⟨(R u7 Z1984 7),Z6070,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2955 121),Z7059,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4199 u93 93),(R (R Z7744 u28 28) u108 108),(R Z4199 u93 93),(R Z4199 u93 93)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36352 ok36352)
