import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s35346 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539301) (lf 104464611065892) (lf 90117)) (node (lf 8338730055520019054755) (lf 128649974464536) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 59928820162629) (lf 1026937269984591936) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307900137643) (lf 8191029983444245594120) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 106507) (lf 116557561364504) (lf 104465013702698) (lf 106507)) (node (lf 26941055082509) (lf 7896026204447548293148) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569875) (lf 8412697198885266473044) (lf 14698569875) (lf 14698569875)) (node (lf 2023651) (lf 909801896486158344) (lf 2023651) (lf 2023651))) (node (node (lf 1543675923) (lf 112155286781963) (lf 122058542137414) (lf 1543675923)) (node (lf 12349374612) (lf 1026915279751823404) (lf 12349374612) (lf 12349374612)) (node (lf 136354006221012) (lf 1130493676490096662) (lf 136354006221012) (lf 136354006221012)) (node (lf 3219847) (lf 104463000436748) (lf 3219847) (lf 3219847))) (node (node (lf 85232590957989897477251082) (lf 981902372551442443) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 56629748359235) (lf 8486421108292781178934) (lf 56629748359235) (lf 56629748359235)) (node (lf 729169) (lf 12752191605) (lf 729169) (lf 729169)) (node (lf 3522871) (lf 7453250300183650320406) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1138823) (lf 3506547) (lf 7453250308979743342630) (lf 1138823)) (node (lf 6912663591) (lf 1035937872303685656) (lf 6912663591) (lf 6912663591)) (node (lf 8707854109071898132620) (lf 1117019159478976576) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315497005) (lf 738665112659066888) (lf 7315497005) (lf 7315497005))) (node (node (lf 95118293082253) (lf 136348770959384) (lf 909831590145245232) (lf 95118293082253)) (node (lf 1062946280693907620) (lf 954848888547180572) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 120960574963860) (lf 8634103167064992415834) (lf 120960574963860) (lf 120960574963860)) (node (lf 8121147479) (lf 5534689831825006821388) (lf 8121147479) (lf 8121147479))) (node (node (lf 46730922074131) (lf 112155286831115) (lf 118754235842628) (lf 46730922074131)) (node (lf 7010591510958326464662) (lf 8412616112101741101100) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245001371) (lf 138001058578458) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326217) (lf 7969669061156398088212) (lf 3326217) (lf 3326217))) (node (node (lf 6241361933) (lf 1053967666459263076) (lf 6241361933) (lf 6241361933)) (node (lf 44535120453641) (lf 9150611981338590085174) (lf 44535120453641) (lf 44535120453641)) (node (lf 8634112179769926238370) (lf 138002668585028) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3227973) (lf 82470351978518) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1409392645) (lf 3506557) (lf 1071957877524906022) (lf 1409392645)) (node (lf 7046832165) (lf 981902372551442456) (lf 7046832165) (lf 7046832165)) (node (lf 16040730831) (lf 8412679177889687191624) (lf 16040730831) (lf 16040730831)) (node (lf 7449927727) (lf 765686708141637640) (lf 7449927727) (lf 7449927727))) (node (node (lf 1302673) (lf 1116978478555529244) (lf 118760007991384) (lf 1302673)) (node (lf 12819226795) (lf 8412634117704157593628) (lf 12819226795) (lf 12819226795)) (node (lf 1108007568621101266) (lf 138001058430984) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1693419988264583272) (lf 5682272791614206427148) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 47832447000599) (lf 128651921014848) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094124061) (lf 8486484153190006341676) (lf 4094124061) (lf 4094124061)) (node (lf 6241820701) (lf 1130534359360454692) (lf 6241820701) (lf 6241820701)) (node (lf 3162391) (lf 855780696156143636) (lf 3162391) (lf 3162391))) (node (node (lf 10671579287) (lf 1053928081825431576) (lf 10671579287) (lf 10671579287)) (node (lf 14497218761) (lf 954875276826345530) (lf 14497218761) (lf 14497218761)) (node (lf 61029942616103) (lf 138003608305758) (lf 61029942616103) (lf 61029942616103)) (node (lf 3457357) (lf 7453277323980437848090) (lf 3457357) (lf 3457357)))) (node (node (node (lf 581639) (lf 94560952975371) (lf 7969903258232626429990) (lf 581639)) (node (lf 90068884478223274941366282) (lf 774704901707366428) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 941365585509941392) (lf 8486457149184428113996) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 140753462198448) (lf 972878683709308936) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 3288473613) (lf 1026915282369413164) (lf 999910180299456586) (lf 3288473613)) (node (lf 3691405331) (lf 8634103132980131954716) (lf 3691405331) (lf 3691405331)) (node (lf 5973385289) (lf 138001461116940) (lf 5973385289) (lf 5973385289)) (node (lf 2105595) (lf 855775198061051916) (lf 2105595) (lf 2105595))) (node (node (lf 48929945346069) (lf 1117002668079775816) (lf 48929945346069) (lf 48929945346069)) (node (lf 6644392003) (lf 963870381587300406) (lf 6644392003) (lf 6644392003)) (node (lf 52232909938767) (lf 138001058709546) (lf 52232909938767) (lf 52232909938767)) (node (lf 3457321) (lf 7674755343157132083220) (lf 3457321) (lf 3457321))) (node (node (lf 1335331) (lf 900819985864507416) (lf 1335331) (lf 1335331)) (node (lf 129207314784459) (lf 954873077803057216) (lf 129207314784459) (lf 129207314784459)) (node (lf 7047274597) (lf 666607516339306504) (lf 7047274597) (lf 7047274597)) (node (lf 3359067) (lf 7674593222366639472676) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 155659) (lf 3539303) (lf 999903581887512612) (lf 155659)) (node (lf 6778363941) (lf 116553870213144) (lf 6778363941) (lf 6778363941)) (node (lf 100344827939109294114947140) (lf 981902372551442496) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 129207851638955) (lf 693629114103578632) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1155211) (lf 125351036649479) (lf 999903582290165802) (lf 1155211)) (node (lf 90673421238059478307651620) (lf 9150404801462079504412) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48933972254741) (lf 8486529211176512684116) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056403) (lf 74773770584072) (lf 2056403) (lf 2056403))) (node (node (lf 5570224147) (lf 117653516009483) (lf 111063425941578) (lf 5570224147)) (node (lf 1396180759362289686) (lf 900814488306450476) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1794139) (lf 138001058545686) (lf 1794139) (lf 1794139)) (node (lf 3318163) (lf 104463000731660) (lf 3318163) (lf 3318163))) (node (node (lf 120407060603027) (lf 1035945571368353878) (lf 120407060603027) (lf 120407060603027)) (node (lf 98530627489893313900199942) (lf 8486457137089800208438) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7181475939) (lf 138003608961118) (lf 7181475939) (lf 7181475939)) (node (lf 3473723) (lf 972878684648833046) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1204363) (lf 3424633) (lf 7453277330577507614758) (lf 1204363)) (node (lf 819750800901554310) (lf 963882476215304216) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5436465227) (lf 8043699260418551283784) (lf 5436465227) (lf 5436465227)) (node (lf 15906726061) (lf 855775197792616456) (lf 15906726061) (lf 15906726061))) (node (node (lf 112710479093893) (lf 85766202163211) (lf 909823886718697520) (lf 112710479093893)) (node (lf 1433647) (lf 1035913683047809052) (lf 1433647) (lf 1433647)) (node (lf 52232775720983) (lf 9150639028225121796196) (lf 52232775720983) (lf 52232775720983)) (node (lf 974903) (lf 6272559594774731063308) (lf 974903) (lf 974903))) (node (node (lf 10537312403) (lf 117656804573248) (lf 999917870841004102) (lf 10537312403)) (node (lf 9076653869361651826838) (lf 7822338316140471222316) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029609626) (lf 1130514567479771162) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293453) (lf 693635711039127572) (lf 3293453) (lf 3293453))) (node (node (lf 86321998758028) (lf 1117019160754192486) (lf 86321998758028) (lf 86321998758028)) (node (lf 57729796874309) (lf 116553870213178) (lf 57729796874309) (lf 57729796874309)) (node (lf 107598678076773038304280644) (lf 138002265882694) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227975) (lf 999881587628425238) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630683653) (lf 3408255) (lf 936853187238428710) (lf 4630683653)) (node (lf 1333122666856742920) (lf 1117010363385823256) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 1712209) (lf 8412697192288196706376) (lf 1712209) (lf 1712209)) (node (lf 16040943791) (lf 792708305771692040) (lf 16040943791) (lf 16040943791))) (node (node (lf 1433739) (lf 94567328596012) (lf 12348604484) (lf 1433739)) (node (lf 16040583343) (lf 8043735265026314502172) (lf 16040583343) (lf 16040583343)) (node (lf 1108007568621101206) (lf 1130514566271811592) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 141303956054201) (lf 828747003226963980) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 84023517546408279848181766) (lf 136347495432203) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015575691422) (lf 9150611975841031946284) (lf 105015575691422) (lf 105015575691422)) (node (lf 14832853149) (lf 138001058676774) (lf 14832853149) (lf 14832853149)) (node (lf 3326231) (lf 104465953882132) (lf 3326231) (lf 3326231))) (node (node (lf 14966579351) (lf 94562295316504) (lf 14966579351) (lf 14966579351)) (node (lf 118761216090248) (lf 1053958868151468090) (lf 118761216090248) (lf 118761216090248)) (node (lf 108203214782563847118798886) (lf 828739306377019400) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244369) (lf 999903581216423962) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1122313) (lf 3892510731) (lf 7969930279830390702118) (lf 1122313)) (node (lf 783720904639398026) (lf 7822194192156302082076) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5704933395) (lf 9150548943038434689100) (lf 5704933395) (lf 5704933395)) (node (lf 140753327751344) (lf 909831587460890632) (lf 140753327751344) (lf 140753327751344))) (node (node (lf 5435957257) (lf 100064618348598) (lf 114361558171728) (lf 5435957257)) (node (lf 1466531) (lf 7379517379178834346028) (lf 1466531) (lf 1466531)) (node (lf 48933972287513) (lf 999876090942701580) (lf 48933972287513) (lf 48933972287513)) (node (lf 2105565) (lf 765688907164893196) (lf 2105565) (lf 2105565))) (node (node (lf 5972893717) (lf 981896878281670732) (lf 5972893717) (lf 5972893717)) (node (lf 46734143692867) (lf 1053942375476887606) (lf 46734143692867) (lf 46734143692867)) (node (lf 122610177982670) (lf 1130517867088445482) (lf 122610177982670) (lf 122610177982670)) (node (lf 3260715) (lf 972858890352525332) (lf 3260715) (lf 3260715))) (node (node (lf 3422871587) (lf 1026920777309929496) (lf 3422871587) (lf 3422871587)) (node (lf 8634004080183119200394) (lf 1035937872303685696) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66527500738633) (lf 8191020976244990836744) (lf 66527500738633) (lf 66527500738633)) (node (lf 3539291) (lf 855777398694952996) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 548883) (lf 3457387) (lf 909817291662245924) (lf 548883)) (node (lf 11611185285) (lf 126450682822680) (lf 11611185285) (lf 11611185285)) (node (lf 114912724082829) (lf 1117010363385823296) (lf 114912724082829) (lf 114912724082829)) (node (lf 9224435015574619766954) (lf 6493992579054663139336) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1155085) (lf 126452897726488) (lf 104465954111536) (lf 1155085)) (node (lf 97318390292645) (lf 954848888547131420) (lf 97318390292645) (lf 97318390292645)) (node (lf 102762974726248130400518164) (lf 9150639019429028773972) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1728691) (lf 909801898499457032) (lf 1728691) (lf 1728691))) (node (node (lf 12013707411) (lf 125353654517818) (lf 122058542219358) (lf 12013707411)) (node (lf 105015777091751) (lf 981879282807078956) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765570287955624935450) (lf 1130517865746268182) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3514795) (lf 76972793839628) (lf 3514795) (lf 3514795))) (node (node (lf 981870491076804746) (lf 1026940571136852058) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 98531217821735768159698950) (lf 8412679167994082541622) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772459235) (lf 16845881414) (lf 15772459235) (lf 15772459235)) (node (lf 3375425) (lf 999903580947988502) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597587) (lf 3539321) (lf 104465954029606) (lf 1597587)) (node (lf 8486322024707295297670) (lf 1053954470104891416) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5302214727) (lf 9150503904843137646664) (lf 5302214727) (lf 5302214727)) (node (lf 15906676941) (lf 7674593206973476683784) (lf 15906676941) (lf 15906676941))) (node (node (lf 7526974222789667537028) (lf 918820090991050763) (lf 7674755358550294872112) (lf 7526974222789667537028)) (node (lf 3154468903) (lf 7822320292945868685340) (lf 3154468903) (lf 3154468903)) (node (lf 65426780905495) (lf 1130480481410842632) (lf 65426780905495) (lf 65426780905495)) (node (lf 16712130791) (lf 666609715228344332) (lf 16712130791) (lf 16712130791))) (node (node (lf 117108525670533) (lf 119852807749643) (lf 1071978764487606342) (lf 117108525670533)) (node (lf 33539064422427) (lf 9150503889449974857772) (lf 33539064422427) (lf 33539064422427)) (node (lf 761947) (lf 1130494776941264932) (lf 761947) (lf 761947)) (node (lf 3244303) (lf 6494001592850987663380) (lf 3244303) (lf 3244303))) (node (node (lf 120956816359564) (lf 85766202163224) (lf 120956816359564) (lf 120956816359564)) (node (lf 57729259970569) (lf 126450682822714) (lf 57729259970569) (lf 57729259970569)) (node (lf 107598678076773038304034852) (lf 7852589126) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3408201) (lf 855775199000576026) (lf 3408201) (lf 3408201)))) (node (node (node (lf 11074084997) (lf 3539327) (lf 1071961176059789350) (lf 11074084997)) (node (lf 32438747504683) (lf 1117012562409111576) (lf 32438747504683) (lf 32438747504683)) (node (lf 12396576851988690042896) (lf 8486529204579442917448) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16040960209) (lf 8191147077034557440008) (lf 16040960209) (lf 16040960209))) (node (node (lf 1695879) (lf 900814492802809900) (lf 12348883012) (lf 1695879)) (node (lf 4362477585) (lf 9150539909450900865052) (lf 4362477585) (lf 4362477585)) (node (lf 48934106603593) (lf 137997836943368) (lf 48934106603593) (lf 48934106603593)) (node (lf 136905708208312) (lf 7453178237092054122508) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 118209782210711) (lf 963880280480464968) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015575691422) (lf 100059853570102) (lf 105015575691422) (lf 105015575691422)) (node (lf 995415378645057692) (lf 909818392046288934) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3277083) (lf 972881983049498644) (lf 3277083) (lf 3277083))) (node (node (lf 4362313753) (lf 963864884028997656) (lf 4362313753) (lf 4362313753)) (node (lf 99739700883462732043010058) (lf 1053959967663112250) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 135255904018658) (lf 7453115184498247565320) (lf 135255904018658) (lf 135255904018658)) (node (lf 3424597) (lf 7674755346455666966554) (lf 3424597) (lf 3424597)))) (node (node (node (lf 79791760533807327459983364) (lf 9328656408) (lf 999890383721447462) (lf 79791760533807327459983364)) (node (lf 1053937981793255562) (lf 8486276978811053899804) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14430150867) (lf 8486529206778466173004) (lf 14430150867) (lf 14430150867)) (node (lf 974947) (lf 104462732296200) (lf 974947) (lf 974947))) (node (node (lf 9731940489) (lf 1026920779927552054) (lf 12751257668) (lf 9731940489)) (node (lf 12416606373) (lf 8412535047308448284716) (lf 12416606373) (lf 12416606373)) (node (lf 8120901657) (lf 1130493676355878932) (lf 8120901657) (lf 8120901657)) (node (lf 210014640652382) (lf 855780695619272716) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 50029859676187) (lf 1117004867103031372) (lf 50029859676187) (lf 50029859676187)) (node (lf 55530505183301) (lf 7896107283534492270646) (lf 55530505183301) (lf 55530505183301)) (node (lf 122609909481630) (lf 138001058758704) (lf 122609909481630) (lf 122609909481630)) (node (lf 3391789) (lf 738672809240461334) (lf 3391789) (lf 3391789))) (node (node (lf 11476967587) (lf 4295442456) (lf 11476967587) (lf 11476967587)) (node (lf 1679437) (lf 963882476215304256) (lf 1679437) (lf 1679437)) (node (lf 1925227) (lf 6493929528659879837704) (lf 1925227) (lf 1925227)) (node (lf 3440993) (lf 7453277329477995986980) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 999889284209819684) (lf 1138821)) (node (lf 1368103) (lf 954873077803057176) (lf 1368103) (lf 1368103)) (node (lf 130306155323533) (lf 1117012562409111616) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315742797) (lf 7453223270889304653832) (lf 7315742797) (lf 7315742797))) (node (node (lf 80999653353768227677749252) (lf 128652189450264) (lf 972878686393663536) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 1053928081825677340) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510599237781) (lf 9150566962934502342742) (lf 121510599237781) (lf 121510599237781)) (node (lf 958549) (lf 8191327221019652587528) (lf 958549) (lf 958549))) (node (node (lf 12013756563) (lf 136348770959418) (lf 122052099489860) (lf 12013756563)) (node (lf 135802102669463) (lf 1116987273641459756) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610379350171) (lf 1130493676758532122) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211529) (lf 909804097522712588) (lf 3211529) (lf 3211529))) (node (node (lf 1946378253) (lf 1053962166686400523) (lf 1946378253) (lf 1946378253)) (node (lf 57729259987013) (lf 8634058111277509328950) (lf 57729259987013) (lf 57729259987013)) (node (lf 15504007363) (lf 138003609010270) (lf 15504007363) (lf 15504007363)) (node (lf 3522881) (lf 972859988790247446) (lf 3522881) (lf 3522881)))) (node (node (node (lf 872488965) (lf 3391869) (lf 936849888703545382) (lf 872488965)) (node (lf 3288653833) (lf 1026937269984591896) (lf 3288653833) (lf 3288653833)) (node (lf 7449731143) (lf 8486457146985404858440) (lf 7449731143) (lf 7449731143)) (node (lf 7449960551) (lf 8781397851398063046664) (lf 7449960551) (lf 7449960551))) (node (node (lf 647185) (lf 981870490002604060) (lf 1071953475720249392) (lf 647185)) (node (lf 11879702695) (lf 8486403079600620503068) (lf 11879702695) (lf 11879702695)) (node (lf 119311441748119) (lf 1130493675550572552) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781943) (lf 7969660049559096819724) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 125353654517824) (lf 1071975465952804952) (lf 1237015)) (node (lf 1414163272302936090) (lf 9150539918246993887276) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 761941) (lf 137999715713060) (lf 761941) (lf 761941)) (node (lf 3178773) (lf 7969741118750436147220) (lf 3178773) (lf 3178773))) (node (node (lf 778271) (lf 963856087935844376) (lf 778271) (lf 778271)) (node (lf 57730333745161) (lf 963880277192015930) (lf 57730333745161) (lf 57730333745161)) (node (lf 129757741858980) (lf 1130534361910591562) (lf 129757741858980) (lf 129757741858980)) (node (lf 3244363) (lf 765696603612069914) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1105927) (lf 136348770959367) (lf 909818389160575014) (lf 1105927)) (node (lf 58827831877675) (lf 1053968763756265496) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027432137) (lf 9150620998433449492552) (lf 14027432137) (lf 14027432137)) (node (lf 16040730801) (lf 101164197117960) (lf 16040730801) (lf 16040730801))) (node (node (lf 7600842271574581133446) (lf 981879282806915079) (lf 122058139484230) (lf 7600842271574581133446)) (node (lf 97318457409680) (lf 8486484144393913319452) (lf 97318457409680) (lf 97318457409680)) (node (lf 8120901719) (lf 1130485979237498892) (lf 8120901719) (lf 8120901719)) (node (lf 893021) (lf 7969732107153134878732) (lf 893021) (lf 893021))) (node (node (lf 963870386419851398) (lf 1026930675532202056) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4765294659) (lf 1116992771199549494) (lf 4765294659) (lf 4765294659)) (node (lf 778331) (lf 1130525563401519142) (lf 778331) (lf 778331)) (node (lf 3260711) (lf 972858889278619668) (lf 3260711) (lf 3260711))) (node (node (lf 204817) (lf 1053936877918584856) (lf 204817) (lf 204817)) (node (lf 120410416455883) (lf 1035953265466703930) (lf 120410416455883) (lf 120410416455883)) (node (lf 135255904018598) (lf 6124985639985762959368) (lf 135255904018598) (lf 135255904018598)) (node (lf 3359063) (lf 6494001601647080685604) (lf 3359063) (lf 3359063)))) (node (node (node (lf 900799099506311300) (lf 109960491499544) (lf 7453277332776530870314) (lf 900799099506311300)) (node (lf 33538124898341) (lf 819740898383806492) (lf 33538124898341) (lf 33538124898341)) (node (lf 14698602707) (lf 9150621000632472748108) (lf 14698602707) (lf 14698602707)) (node (lf 811059) (lf 936823494653018120) (lf 811059) (lf 811059))) (node (node (lf 14026940553) (lf 1116992772475125814) (lf 122058542137412) (lf 14026940553)) (node (lf 12349489316) (lf 900814488306401324) (lf 12349489316) (lf 12349489316)) (node (lf 136903762043081) (lf 1130517865612050452) (lf 136903762043081) (lf 136903762043081)) (node (lf 2105593) (lf 101164465553420) (lf 2105593) (lf 2105593))) (node (node (lf 50031738740763) (lf 1053958870366240852) (lf 50031738740763) (lf 50031738740763)) (node (lf 55530505150469) (lf 9150485880549023481910) (lf 55530505150469) (lf 55530505150469)) (node (lf 778329) (lf 1130517867491098672) (lf 778329) (lf 778329)) (node (lf 3309873) (lf 7969741119849947774998) (lf 3309873) (lf 3309873))) (node (node (lf 12013854883) (lf 117653516009496) (lf 12013854883) (lf 12013854883)) (node (lf 42336231399437) (lf 1053954470104891456) (lf 42336231399437) (lf 42336231399437)) (node (lf 13355938164705535475754) (lf 675614715594063880) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3391845) (lf 104465954013220) (lf 3391845) (lf 3391845)))))) (node (node (node (node (node (lf 155653) (lf 3359079) (lf 909831589339938852) (lf 155653)) (node (lf 1351717) (lf 136347495383064) (lf 1351717) (lf 1351717)) (node (lf 44535388872717) (lf 1035944469373550656) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411962059) (lf 675614717875765256) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 221195) (lf 117656804573208) (lf 104465013719082) (lf 221195)) (node (lf 33538393350157) (lf 8043600157037493141532) (lf 33538393350157) (lf 33538393350157)) (node (lf 8043744303020015894674) (lf 8486484175180238897236) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023635) (lf 936823494653034504) (lf 2023635) (lf 2023635))) (node (node (lf 1812111379) (lf 112159514787898) (lf 12751536198) (lf 1812111379)) (node (lf 1499191) (lf 1035922479140782124) (lf 1499191) (lf 1499191)) (node (lf 1117012018962530504) (lf 1130494776001740822) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3227907) (lf 104463000453132) (lf 3227907) (lf 3227907))) (node (node (lf 85232590957989897410068490) (lf 981902375839809622) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 47834058006599) (lf 9150503894947532996662) (lf 47834058006599) (lf 47834058006599)) (node (lf 1585318752055656528) (lf 16845881528) (lf 1585318752055656528) (lf 1585318752055656528)) (node (lf 3359035) (lf 855780696290361366) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1204359) (lf 3252619) (lf 828759099599880230) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 1053952271081603096) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1062970472097464460) (lf 1117021358502264896) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1941739) (lf 8781388844198808289288) (lf 1941739) (lf 1941739))) (node (node (lf 112710479126669) (lf 774704907143184412) (lf 936853187909517360) (lf 112710479126669)) (node (lf 1062946280693907596) (lf 963856087936139292) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 120960776315028) (lf 8634112174264247173210) (lf 120960776315028) (lf 120960776315028)) (node (lf 8121147447) (lf 5682263784414951669772) (lf 8121147447) (lf 8121147447))) (node (node (lf 46731190542357) (lf 116557292929088) (lf 130849266532420) (lf 46731190542357)) (node (lf 9076653869361651925158) (lf 8486403088396713525292) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120410684874907) (lf 138001461231642) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178765) (lf 675621314945531924) (lf 3178765) (lf 3178765))) (node (node (lf 86322065875085) (lf 1117018061242564708) (lf 86322065875085) (lf 86322065875085)) (node (lf 57730333745223) (lf 9150639002936354357302) (lf 57730333745223) (lf 57730333745223)) (node (lf 1876069) (lf 138003205521476) (lf 1876069) (lf 1876069)) (node (lf 3342661) (lf 909809595080851478) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2483134469) (lf 3539325) (lf 104464745267238) (lf 2483134469)) (node (lf 7046733833) (lf 1026938369496236056) (lf 7046733833) (lf 7046733833)) (node (lf 14966972619) (lf 8486466154184659615816) (lf 14966972619) (lf 14966972619)) (node (lf 13503516619794991923246) (lf 7453250292487068925960) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1433745) (lf 1116978478823964700) (lf 122058542874718) (lf 1433745)) (node (lf 16040452267) (lf 8486421093999130017820) (lf 16040452267) (lf 16040452267)) (node (lf 999917878962176150) (lf 138001461084168) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1693419988264583256) (lf 855766401967898636) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 47832446984211) (lf 128649974513675) (lf 47832446984211) (lf 47832446984211)) (node (lf 4362575917) (lf 8634058105779951190060) (lf 4362575917) (lf 4362575917)) (node (lf 6241755165) (lf 1130496976098770982) (lf 6241755165) (lf 6241755165)) (node (lf 3211543) (lf 7453277320681902964756) (lf 3211543) (lf 3211543))) (node (node (lf 12819095707) (lf 1116978477548142616) (lf 12819095707) (lf 12819095707)) (node (lf 118761216090248) (lf 981896874993221690) (lf 118761216090248) (lf 118761216090248)) (node (lf 57731273252903) (lf 1130534363252768862) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490125) (lf 909828290133966874) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1122439) (lf 94567328481304) (lf 8191264187117543702566) (lf 1122439)) (node (lf 129204361732267) (lf 774704902110019612) (lf 129204361732267) (lf 129204361732267)) (node (lf 1728595) (lf 8634031101774372962380) (lf 1728595) (lf 1728595)) (node (lf 130857723101360) (lf 101164197412872) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 5435957261) (lf 1053936880133685292) (lf 111063023288394) (lf 5435957261)) (node (lf 3959840803) (lf 8634112140179386712092) (lf 3959840803) (lf 3959840803)) (node (lf 8120901717) (lf 137998105083916) (lf 8120901717) (lf 8120901717)) (node (lf 2056429) (lf 7453232280287582666764) (lf 2056429) (lf 2056429))) (node (node (lf 1677910025) (lf 954875280517398604) (lf 1677910025) (lf 1677910025)) (node (lf 14161633475) (lf 981884780365217846) (lf 14161633475) (lf 14161633475)) (node (lf 6376087639) (lf 138001461362730) (lf 6376087639) (lf 6376087639)) (node (lf 3522857) (lf 8191264177221939052564) (lf 3522857) (lf 3522857))) (node (node (lf 2617548835) (lf 954863182198259736) (lf 2617548835) (lf 2617548835)) (node (lf 129207314800843) (lf 963880277192015936) (lf 129207314800843) (lf 129207314800843)) (node (lf 66527500755017) (lf 7453151213295266594824) (lf 66527500755017) (lf 66527500755017)) (node (lf 3391835) (lf 8191102056431446442020) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 286731) (lf 3359083) (lf 104464611344420) (lf 286731)) (node (lf 11611185315) (lf 117653516058648) (lf 11611185315) (lf 11611185315)) (node (lf 100344827939109294114947084) (lf 1026938369496236096) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9224444023324234498250) (lf 7453178234893030866952) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1269899) (lf 125353386082328) (lf 104465013997610) (lf 1269899)) (node (lf 90673421238059478307651596) (lf 85766202408988) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 102762974726248130400632900) (lf 8634103163766457532500) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056371) (lf 1071931485487415304) (lf 2056371) (lf 2056371))) (node (node (lf 5570256915) (lf 119852807700491) (lf 114361960824912) (lf 5570256915)) (node (lf 1396180759362191382) (lf 918828887084367916) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 52232909840411) (lf 138001461198870) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326211) (lf 1071961174314958860) (lf 3326211) (lf 3326211))) (node (node (lf 711654513434574986) (lf 1117010364392734806) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 98531217785703672605851654) (lf 8634031089679745056822) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7181492323) (lf 16845832296) (lf 7181492323) (lf 7181492323)) (node (lf 3506491) (lf 999900282413105174) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335435) (lf 3449251) (lf 8191147093527231856678) (lf 1335435)) (node (lf 1035923583015338118) (lf 981896874993221656) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436465223) (lf 8412634141893413404744) (lf 5436465223) (lf 5436465223)) (node (lf 1941733) (lf 747672309497905160) (lf 1941733) (lf 1941733))) (node (node (lf 112711552835717) (lf 85771235622940) (lf 96764003123248) (lf 112711552835717)) (node (lf 3288719403) (lf 1053928081825726492) (lf 3288719403) (lf 3288719403)) (node (lf 48934106488855) (lf 137998776573974) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798679) (lf 6493920523659648335884) (lf 7986798679) (lf 7986798679))) (node (node (lf 117108525670547) (lf 117653516058635) (lf 118754235842630) (lf 117108525670547)) (node (lf 9076653868811560468630) (lf 8412634126500250615852) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224362949183415074970) (lf 1130525562596212762) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326221) (lf 693635711173345300) (lf 3326221) (lf 3326221))) (node (node (lf 120956816408724) (lf 1117021359777448042) (lf 120956816408724) (lf 120956816408724)) (node (lf 44535120437257) (lf 117653516058682) (lf 44535120437257) (lf 44535120437257)) (node (lf 107598678076773038304280612) (lf 138002668585030) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260743) (lf 6272631660065350516762) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630814725) (lf 3441023) (lf 972881984257458214) (lf 4630814725)) (node (lf 1333122667527847944) (lf 1026940568519524376) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 5436465229) (lf 8486484168583169130568) (lf 5436465229) (lf 5436465229)) (node (lf 16040911055) (lf 792708305905909768) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695883) (lf 94562295316491) (lf 111063023042628) (lf 1695883)) (node (lf 1450033) (lf 8412670146501176623132) (lf 1450033) (lf 1450033)) (node (lf 1108007568553951382) (lf 1130517864806744072) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140754200477912) (lf 855768600991186956) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 84023517546408279781031942) (lf 136348770959424) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819284142) (lf 8634112148975479734316) (lf 12819284142) (lf 12819284142)) (node (lf 14832804045) (lf 138001461329958) (lf 14832804045) (lf 14832804045)) (node (lf 3162395) (lf 909828289731313684) (lf 3162395) (lf 3162395))) (node (node (lf 14966841503) (lf 900814488306286616) (lf 14966841503) (lf 14966841503)) (node (lf 118761216090248) (lf 1117009263874179130) (lf 118761216090248) (lf 118761216090248)) (node (lf 108203214755541699262988326) (lf 855760904141242376) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3342673) (lf 104463940255770) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4899020805) (lf 9328607256) (lf 936839988938145830) (lf 4899020805)) (node (lf 8633859947400709554314) (lf 7895981168451274506268) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6107619411) (lf 8412697194487219961932) (lf 6107619411) (lf 6107619411)) (node (lf 974965) (lf 936853185225162760) (lf 974965) (lf 974965))) (node (node (lf 401425) (lf 100059853537291) (lf 999917876880851032) (lf 401425)) (node (lf 1466515) (lf 7527091331768779194412) (lf 1466515) (lf 1466515)) (node (lf 66526426865689) (lf 1130534357749841932) (lf 66526426865689) (lf 66526426865689)) (node (lf 1941725) (lf 7453250294686092181516) (lf 1941725) (lf 1941725))) (node (node (lf 48929945329673) (lf 1026932874555457612) (lf 48929945329673) (lf 48929945329673)) (node (lf 46734412128323) (lf 1116992771199598646) (lf 46734412128323) (lf 46734412128323)) (node (lf 1004422578034032798) (lf 1130525563669954602) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3309867) (lf 7453178242589612261398) (lf 3309867) (lf 3309867))) (node (node (lf 6644097059) (lf 1035927976698888216) (lf 6644097059) (lf 6644097059)) (node (lf 8634058124478226456714) (lf 1053952271081603136) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 8121032805) (lf 666607518621007880) (lf 8121032805) (lf 8121032805)) (node (lf 3318163) (lf 7453250307880231714852) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548899) (lf 3285391) (lf 7969930278730879074340) (lf 548899)) (node (lf 15369347237) (lf 128649974513688) (lf 15369347237) (lf 15369347237)) (node (lf 121509793849485) (lf 1026940568519524416) (lf 121509793849485) (lf 121509793849485)) (node (lf 9224444022773874507946) (lf 828752500516749320) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 42333143965709) (lf 126450682494987) (lf 101166881472560) (lf 42333143965709)) (node (lf 97318390292621) (lf 963856087936090140) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510599237843) (lf 8412697199984778100822) (lf 121510599237843) (lf 121510599237843)) (node (lf 1126035161941164210) (lf 7969930263337716285448) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 14161191059) (lf 126453166161978) (lf 130854635290728) (lf 14161191059)) (node (lf 105015777091735) (lf 1026915279751872556) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765561280206010400794) (lf 1130525562327777302) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3547567) (lf 7674755338759085572108) (lf 3547567) (lf 3547567))) (node (node (lf 981871590588432522) (lf 1035947770123173978) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1646665) (lf 9150548930943806783542) (lf 1646665) (lf 1646665)) (node (lf 15369789635) (lf 111063426048074) (lf 15369789635) (lf 15369789635)) (node (lf 3408193) (lf 104463671820310) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597603) (lf 3187075) (lf 101166210383910) (lf 1597603)) (node (lf 3288653861) (lf 1117004865827602456) (lf 3288653861) (lf 3288653861)) (node (lf 6375989323) (lf 7896161336625625464904) (lf 6375989323) (lf 6375989323)) (node (lf 15906676909) (lf 7969741112153366380552) (lf 15906676909) (lf 15906676909))) (node (node (lf 7527046280383705464964) (lf 918820095219302428) (lf 909823888732012592) (lf 7527046280383705464964)) (node (lf 7449468971) (lf 7896107269240841109532) (lf 7449468971) (lf 7449468971)) (node (lf 103367511432038939215151174) (lf 1130484879457419272) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130775) (lf 666609715362562060) (lf 16712130775) (lf 16712130775))) (node (node (lf 14295474325) (lf 125351036977159) (lf 8191327257303536304202) (lf 14295474325)) (node (lf 32439015923739) (lf 8043735273822407524396) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241869909) (lf 1130500274499485732) (lf 6241869909) (lf 6241869909)) (node (lf 3260687) (lf 828753600833699860) (lf 3260687) (lf 3260687))) (node (node (lf 1302559) (lf 900805692213133336) (lf 1302559) (lf 1302559)) (node (lf 57730333810761) (lf 128649974513722) (lf 57730333810761) (lf 57730333810761)) (node (lf 15839568098) (lf 138004682096710) (lf 15839568098) (lf 15839568098)) (node (lf 3490121) (lf 7453232287984164061210) (lf 3490121) (lf 3490121)))) (node (node (node (lf 10000375941) (lf 9059893259) (lf 91264163282982) (lf 10000375941)) (node (lf 58827026571307) (lf 1035953265466703896) (lf 58827026571307) (lf 58827026571307)) (node (lf 114912858317001) (lf 8634103157169387765832) (lf 114912858317001) (lf 114912858317001)) (node (lf 16040960177) (lf 792708308187611144) (lf 16040960177) (lf 16040960177))) (node (node (lf 1433759) (lf 918828887084204043) (lf 111063023042630) (lf 1433759)) (node (lf 11215908654132681342992) (lf 8043744272225569259548) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526426882133) (lf 1130534357481406472) (lf 66526426882133) (lf 66526426882133)) (node (lf 140754200232120) (lf 7674539165976971395084) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 819742003734659206) (lf 963880280748900424) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015575691422) (lf 900819985864540214) (lf 105015575691422) (lf 105015575691422)) (node (lf 1826911) (lf 1130514568285077542) (lf 1826911) (lf 1826911)) (node (lf 3293467) (lf 999903580813770772) (lf 3293467) (lf 3293467))) (node (node (lf 237593) (lf 981879282806915096) (lf 237593) (lf 237593)) (node (lf 99740291179273090748661770) (lf 1026940568519524410) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1108016365720846502) (lf 7674476113383164837896) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3473749) (lf 8191264180520473935898) (lf 3473749) (lf 3473749)))) (node (node (node (lf 110510650499205) (lf 109955994812423) (lf 8781650069469870669862) (lf 110510650499205)) (node (lf 1417261) (lf 8633850931400998748188) (lf 1417261) (lf 1417261)) (node (lf 14698586323) (lf 8634103159368411021388) (lf 14698586323) (lf 14698586323)) (node (lf 974931) (lf 1071961174046523400) (lf 974931) (lf 974931))) (node (node (lf 11879456909) (lf 1035927978913873974) (lf 111063425695812) (lf 11879456909)) (node (lf 12416606357) (lf 8633895976193365557292) (lf 12416606357) (lf 12416606357)) (node (lf 66526426767385) (lf 1130494775867523092) (lf 66526426767385) (lf 66526426767385)) (node (lf 25636552814) (lf 7453277316283856453644) (lf 25636552814) (lf 25636552814))) (node (node (lf 32437539397651) (lf 981901273039798283) (lf 32437539397651) (lf 32437539397651)) (node (lf 55531042054213) (lf 8043681236124437119030) (lf 55531042054213) (lf 55531042054213)) (node (lf 1004422578034032798) (lf 138001461411888) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3440941) (lf 828753600967917590) (lf 3440941) (lf 3440941))) (node (node (lf 12013838499) (lf 109955995090968) (lf 12013838499) (lf 12013838499)) (node (lf 44535388921925) (lf 981896874993221696) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030211084331) (lf 828744803935240200) (lf 61030211084331) (lf 61030211084331)) (node (lf 3490145) (lf 7969786163542802956324) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204357) (lf 3359091) (lf 1071946878650482724) (lf 1204357)) (node (lf 3691307043) (lf 963880277192015896) (lf 3691307043) (lf 3691307043)) (node (lf 1062970472298815690) (lf 1035953265466703936) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 7315742765) (lf 7674584199774221926408) (lf 7315742765) (lf 7315742765))) (node (node (lf 81000833945388945089052676) (lf 136347495104519) (lf 101166881767472) (lf 81000833945388945089052676)) (node (lf 130304007577741) (lf 1116978477548388380) (lf 130304007577741) (lf 130304007577741)) (node (lf 120960776315090) (lf 8634103164865969160278) (lf 120960776315090) (lf 120960776315090)) (node (lf 2023543) (lf 972852293282758664) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 109960223064128) (lf 6979895364) (lf 14161240211)) (node (lf 100617327796375) (lf 7527172396562072010796) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733439131) (lf 1130494776270176282) (lf 121510733439131) (lf 121510733439131)) (node (lf 3227913) (lf 8781559983183671934988) (lf 3227913) (lf 3227913))) (node (node (lf 6241361947) (lf 1053962168901124186) (lf 6241361947) (lf 6241361947)) (node (lf 40136939708425) (lf 9150566945342316298294) (lf 40136939708425) (lf 40136939708425)) (node (lf 15504007331) (lf 16845881448) (lf 15504007331) (lf 15504007331)) (node (lf 3547567) (lf 82470351962134) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409359877) (lf 3416479) (lf 972878685722574886) (lf 1409359877)) (node (lf 7046832167) (lf 1035944469373550616) (lf 7046832167) (lf 7046832167)) (node (lf 7449862223) (lf 8634031099575349706824) (lf 7449862223) (lf 7449862223)) (node (lf 61030076833871) (lf 6494019600652427411464) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 81605370723245044590002182) (lf 1026906486276390940) (lf 12752191556) (lf 81605370723245044590002182)) (node (lf 12819243183) (lf 8633977032190565351452) (lf 12819243183) (lf 12819243183)) (node (lf 135804653084887) (lf 1130494775062216712) (lf 135804653084887) (lf 135804653084887)) (node (lf 16577650871) (lf 8191020978444014092300) (lf 16577650871) (lf 16577650871))) (node (node (lf 30238247673875) (lf 126452897726528) (lf 1071978764487688286) (lf 30238247673875)) (node (lf 1414162721943142426) (lf 8043744281021662281772) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 761933) (lf 1130514568150859812) (lf 761933) (lf 761933)) (node (lf 3195157) (lf 747678908983590932) (lf 3195157) (lf 3195157))) (node (node (lf 2080595991) (lf 981870486713761816) (lf 2080595991) (lf 2080595991)) (node (lf 99135754527527676485877828) (lf 981894675969933370) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15839568036) (lf 1130522267685158992) (lf 15839568036) (lf 15839568036)) (node (lf 3293515) (lf 7674611231267590848538) (lf 3293515) (lf 3293515)))) (node (node (node (lf 73735) (lf 85770966892568) (lf 999890383050162214) (lf 73735)) (node (lf 58827831894059) (lf 1117019159478976536) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912724066449) (lf 9150639012831959007304) (lf 114912724066449) (lf 114912724066449)) (node (lf 15906513073) (lf 101164197134344) (lf 15906513073) (lf 15906513073))) (node (node (lf 1187857) (lf 981879282806915083) (lf 12348883014) (lf 1187857)) (node (lf 1466419) (lf 8634058096983858167836) (lf 1466419) (lf 1466419)) (node (lf 5973401625) (lf 1130488178260787212) (lf 5973401625) (lf 5973401625)) (node (lf 892989) (lf 738667311682322444) (lf 892989) (lf 892989))) (node (node (lf 7896026205551422750854) (lf 1035937874518523976) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 5033730115) (lf 900819985864589366) (lf 5033730115) (lf 5033730115)) (node (lf 778327) (lf 137999850209318) (lf 778327) (lf 778327)) (node (lf 3309863) (lf 936830091722801172) (lf 3309863) (lf 3309863))) (node (node (lf 532505) (lf 1116987273641295896) (lf 532505) (lf 532505)) (node (lf 129206509478091) (lf 1053967664244621370) (lf 129206509478091) (lf 129206509478091)) (node (lf 1108016365720846502) (lf 6493920521460625080328) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3408215) (lf 828753601907441700) (lf 3408215) (lf 3408215)))) (node (node (node (lf 109960357789828) (lf 112159246352408) (lf 7969786166841337839658) (lf 109960357789828)) (node (lf 24741897609229) (lf 7379517370382741323804) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134467) (lf 9150639015030982262860) (lf 14430134467) (lf 14430134467)) (node (lf 679987) (lf 972852292208853000) (lf 679987) (lf 679987))) (node (node (lf 14027202705) (lf 4295442443) (lf 12751536196) (lf 14027202705)) (node (lf 12349489300) (lf 918828887084318764) (lf 12349489300) (lf 12349489300)) (node (lf 136903762026697) (lf 999880488989212692) (lf 136903762026697) (lf 136903762026697)) (node (lf 3162371) (lf 101164465569804) (lf 3162371) (lf 3162371))) (node (node (lf 50031738707987) (lf 1117009264881107028) (lf 50031738707987) (lf 50031738707987)) (node (lf 55531042021381) (lf 7822338321638029361206) (lf 55531042021381) (lf 55531042021381)) (node (lf 778321) (lf 1130525564072607792) (lf 778321) (lf 778321)) (node (lf 3359031) (lf 8191102048734865047574) (lf 3359031) (lf 3359031))) (node (node (lf 15235080355) (lf 119852807700504) (lf 15235080355) (lf 15235080355)) (node (lf 51132458688525) (lf 1117004865827602496) (lf 51132458688525) (lf 51132458688525)) (node (lf 13355938164705535279146) (lf 7453160220494521352200) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3424613) (lf 909828290805055524) (lf 3424613) (lf 3424613)))))) (node (node (node (node (node (lf 286725) (lf 3424615) (lf 936853187104210980) (lf 286725)) (node (lf 6778298403) (lf 109955995140120) (lf 6778298403) (lf 6778298403)) (node (lf 59928820162573) (lf 1053958868151468096) (lf 59928820162573) (lf 59928820162573)) (node (lf 131407411962027) (lf 6272586614173472079880) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 352267) (lf 119855827861528) (lf 909831589742592042) (lf 352267)) (node (lf 59926672416781) (lf 8412535038512355262492) (lf 59926672416781) (lf 59926672416781)) (node (lf 1744981) (lf 8634058127770183745620) (lf 1744981) (lf 1744981)) (node (lf 2023603) (lf 972852292208869384) (lf 2023603) (lf 2023603))) (node (node (lf 1812127763) (lf 116553870163979) (lf 130854635290694) (lf 1812127763)) (node (lf 1396146124410372118) (lf 1053936877918699564) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 136354006221000) (lf 1130496975025029142) (lf 136354006221000) (lf 136354006221000)) (node (lf 3252619) (lf 909831587729326092) (lf 3252619) (lf 3252619))) (node (node (lf 87421711769747) (lf 1026938371845161046) (lf 87421711769747) (lf 87421711769747)) (node (lf 56630687899719) (lf 8043735279319965663286) (lf 56630687899719) (lf 56630687899719)) (node (lf 1859683) (lf 16845832262) (lf 1859683) (lf 1859683)) (node (lf 3391803) (lf 7969786155846221561878) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335431) (lf 3375481) (lf 855780697364103206) (lf 1335431)) (node (lf 127005875298467) (lf 1117002666804314136) (lf 127005875298467) (lf 127005875298467)) (node (lf 1062970472298815628) (lf 7822338331533634011208) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 15906726117) (lf 6494001586253917896712) (lf 15906726117) (lf 15906726117))) (node (node (lf 112711552868493) (lf 85765799510027) (lf 972881984928546864) (lf 112711552868493)) (node (lf 1062944631225090188) (lf 981870486714056732) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1761367) (lf 8634112179761805312100) (lf 1761367) (lf 1761367)) (node (lf 974951) (lf 6051198665889813790732) (lf 974951) (lf 974951))) (node (node (lf 10182728842672787832836) (lf 116553870213131) (lf 972891874627551302) (lf 10182728842672787832836)) (node (lf 9076653869361651925142) (lf 8633977040986658373676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675210) (lf 137999044608026) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195149) (lf 6272586620770541846548) (lf 3195149) (lf 3195149))) (node (node (lf 121506572230797) (lf 1053968765970890854) (lf 121506572230797) (lf 121506572230797)) (node (lf 48933166964745) (lf 109955995140154) (lf 48933166964745) (lf 48933166964745)) (node (lf 57731139018789) (lf 122053643190340) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162439) (lf 936831192845123606) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630618117) (lf 3359103) (lf 104464745283622) (lf 4630618117)) (node (lf 7046832137) (lf 1035945568885194776) (lf 7046832137) (lf 7046832137)) (node (lf 16040714443) (lf 8634040106774604464200) (lf 16040714443) (lf 16040714443)) (node (lf 16040943847) (lf 828759097586614280) (lf 16040943847) (lf 16040943847))) (node (node (lf 1695889) (lf 819749693805658123) (lf 12752191592) (lf 1695889)) (node (lf 12819226791) (lf 9150503880653881835548) (lf 12819226791) (lf 12819226791)) (node (lf 9076798002144061571222) (lf 137997836648456) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1693419988130267224) (lf 7453160222693544607756) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 84022336846697872777953286) (lf 128652189450304) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4362575901) (lf 8486529189186280128556) (lf 4362575901) (lf 4362575901)) (node (lf 14832853205) (lf 1130500274633703462) (lf 14832853205) (lf 14832853205)) (node (lf 3227927) (lf 7969786154746709934100) (lf 3227927) (lf 3227927))) (node (node (lf 14966579355) (lf 819749693805658136) (lf 14966579355) (lf 14966579355)) (node (lf 13960290440) (lf 1026932871938015290) (lf 13960290440) (lf 13960290440)) (node (lf 61029808136231) (lf 5460866824533992112136) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178833) (lf 104463939977242) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1237127) (lf 100064618266648) (lf 909818391173873702) (lf 1237127)) (node (lf 129204227498147) (lf 7379472334386467536924) (lf 129204227498147) (lf 129204227498147)) (node (lf 5839167571) (lf 9150539935839179931724) (lf 5839167571) (lf 5839167571)) (node (lf 1153052362329948336) (lf 104462732001288) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 139273) (lf 1116987274916986924) (lf 972891881070067792) (lf 139273)) (node (lf 3959840787) (lf 819749694074175532) (lf 3959840787) (lf 3959840787)) (node (lf 5973385241) (lf 137998105100300) (lf 5973385241) (lf 5973385241)) (node (lf 2056413) (lf 828755799320117260) (lf 2056413) (lf 2056413))) (node (node (lf 5972893719) (lf 963882479503720524) (lf 5972893719) (lf 5972893719)) (node (lf 15235375299) (lf 1026920777310011446) (lf 15235375299) (lf 15235375299)) (node (lf 122610245099727) (lf 138000118349866) (lf 122610245099727) (lf 122610245099727)) (node (lf 3195179) (lf 8781559987581718446100) (lf 3195179) (lf 3195179))) (node (node (lf 2885984291) (lf 963870381587218456) (lf 2885984291) (lf 2885984291)) (node (lf 129207314768067) (lf 981894675969933376) (lf 129207314768067) (lf 129207314768067)) (node (lf 8121032807) (lf 7674512142180183867400) (lf 8121032807) (lf 8121032807)) (node (lf 3440987) (lf 747687705076613156) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 548875) (lf 3391851) (lf 936838887815823396) (lf 548875)) (node (lf 125905692565667) (lf 119852807749656) (lf 125905692565667) (lf 125905692565667)) (node (lf 100344827939107644646129676) (lf 1035945568885194816) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9224444023324234498218) (lf 693629116385280008) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1400971) (lf 125351036649483) (lf 909820588183814186) (lf 1400971)) (node (lf 90673421238057828838834188) (lf 900805692213379100) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 102762974726248130400632852) (lf 9150611997831264501844) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1859795) (lf 7674755336560062316552) (lf 1859795) (lf 1859795))) (node (node (lf 10134659219) (lf 119856096297018) (lf 999917877283504216) (lf 10134659219)) (node (lf 105015777091763) (lf 954857684640202796) (lf 105015777091763) (lf 105015777091763)) (node (lf 12765570287955625001034) (lf 137998776172566) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3350935) (lf 76970512121868) (lf 3350935) (lf 3350935))) (node (node (lf 8043492070650799079562) (lf 1117010364661170262) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 98531217821732469624815622) (lf 9150539923744552026166) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7181459491) (lf 138004682702958) (lf 7181459491) (lf 7181459491)) (node (lf 3522875) (lf 936853186164686870) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597579) (lf 3473785) (lf 792724800862027814) (lf 1597579)) (node (lf 1035927981061849222) (lf 1026932871938015256) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6376005711) (lf 8486421118188385828936) (lf 6376005711) (lf 6376005711)) (node (lf 1941709) (lf 747672309632122888) (lf 1941709) (lf 1941709))) (node (node (lf 112711552966797) (lf 900805696441352220) (lf 909823886718713904) (lf 112711552966797)) (node (lf 3288719399) (lf 1116978477548437532) (lf 3288719399) (lf 3288719399)) (node (lf 47834326425623) (lf 137999045009434) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986798647) (lf 828743704692031500) (lf 7986798647) (lf 7986798647))) (node (node (lf 14295408787) (lf 117657073008704) (lf 1071975465952673862) (lf 14295408787)) (node (lf 16711622839) (lf 8486421102795223040044) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956382669815962) (lf 137999044902938) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162383) (lf 7453178241490100633620) (lf 3162383) (lf 3162383))) (node (node (lf 120956816408716) (lf 774704900767711256) (lf 120956816408716) (lf 120956816408716)) (node (lf 57730333745221) (lf 119852807749690) (lf 57730333745221) (lf 57730333745221)) (node (lf 107598678058756990325784612) (lf 138003205521478) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3293511) (lf 7453223280784909303834) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9463472261) (lf 3473791) (lf 999903582021730342) (lf 9463472261)) (node (lf 1333122667527831560) (lf 1035947767908483096) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 5436448841) (lf 8634058121173113978952) (lf 5436448841) (lf 5436448841)) (node (lf 16040911023) (lf 7453277314084833198088) (lf 16040911023) (lf 16040911023))) (node (node (lf 1302663) (lf 94567328645164) (lf 114361557975108) (lf 1302663)) (node (lf 4362477615) (lf 8486457122796149047324) (lf 4362477615) (lf 4362477615)) (node (lf 1777753) (lf 1130522262853320712) (lf 1777753) (lf 1777753)) (node (lf 140754200477880) (lf 693631312992616460) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 100615985488019) (lf 918844284475113544) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819284126) (lf 9150620983040286703660) (lf 12819284126) (lf 12819284126)) (node (lf 14832803997) (lf 137999849914406) (lf 14832803997) (lf 14832803997)) (node (lf 3195163) (lf 909831588266197012) (lf 3195163) (lf 3195163))) (node (node (lf 999903581552459926) (lf 918828887084204056) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1663051) (lf 981902372551442490) (lf 1663051) (lf 1663051)) (node (lf 131407143526567) (lf 630578719186059272) (lf 131407143526567) (lf 131407143526567)) (node (lf 3375445) (lf 1071961175254482970) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4899086345) (lf 9060220952) (lf 8191327237512327004198) (lf 4899086345)) (node (lf 1053937981860438154) (lf 8043555121041219354652) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 5839151123) (lf 8486484170782192386124) (lf 5839151123) (lf 5839151123)) (node (lf 958547) (lf 972881982244192264) (lf 958547) (lf 958547))) (node (node (lf 663569) (lf 900819990360948790) (lf 118759604682840) (lf 663569)) (node (lf 12282388643) (lf 7822239236948668891180) (lf 12282388643) (lf 12282388643)) (node (lf 8120901705) (lf 1130485979774369812) (lf 8120901705) (lf 8120901705)) (node (lf 140754267504860) (lf 7969759128750899150860) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 5972893705) (lf 1035940073810214988) (lf 5972893705) (lf 5972893705)) (node (lf 55530505150531) (lf 7527172402059630149686) (lf 55530505150531) (lf 55530505150531)) (node (lf 122610177982622) (lf 138000118644778) (lf 122610177982622) (lf 122610177982622)) (node (lf 3326251) (lf 855774099220496406) (lf 3326251) (lf 3326251))) (node (node (lf 3422904355) (lf 1053942375476805656) (lf 3422904355) (lf 3422904355)) (node (lf 8634058123378647646346) (lf 1117002666804314176) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7047258185) (lf 6051207670890045292552) (lf 7047258185) (lf 7047258185)) (node (lf 3375457) (lf 7969759141945038684196) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309935) (lf 936838889426518052) (lf 77978150488493595035746308)) (node (lf 15369281669) (lf 136347495432216) (lf 15369281669) (lf 15369281669)) (node (lf 130305886871693) (lf 1035947767908483136) (lf 130305886871693) (lf 130305886871693)) (node (lf 1941613) (lf 855774098280972296) (lf 1941613) (lf 1941613))) (node (node (lf 42333143932933) (lf 126453166161944) (lf 101166881488944) (lf 42333143932933)) (node (lf 95119232770189) (lf 981870486714007580) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311307530389) (lf 8486484176279750525014) (lf 119311307530389) (lf 119311307530389)) (node (lf 991349) (lf 8191291192222633558024) (lf 991349) (lf 991349))) (node (node (lf 10403111059) (lf 128649974464523) (lf 114354578571332) (lf 10403111059)) (node (lf 101717107859607) (lf 1035922479140831276) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765570287405265141786) (lf 137998776467478) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3383707) (lf 7969903243938975268876) (lf 3383707) (lf 3383707))) (node (node (lf 1286173) (lf 1035947770391609434) (lf 1286173) (lf 1286173)) (node (lf 44535120453701) (lf 8412697182392592056374) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369789603) (lf 138002266832970) (lf 15369789603) (lf 15369789603)) (node (lf 3440961) (lf 82468070260758) (lf 3440961) (lf 3440961)))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 101166210400294) (lf 7158066364012550996100)) (node (lf 2617548809) (lf 963886874261880856) (lf 2617548809) (lf 2617548809)) (node (lf 7449731147) (lf 8043735289215570313288) (lf 7449731147) (lf 7449731147)) (node (lf 15906480301) (lf 8191102041038283653128) (lf 15906480301) (lf 15906480301))) (node (node (lf 7527046286980775231620) (lf 954848891969896476) (lf 8191327243009885143088) (lf 7527046286980775231620)) (node (lf 7449468967) (lf 8043681221830785957916) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215151126) (lf 1130485978969063432) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130743) (lf 7453151215494289850380) (lf 16712130743) (lf 16712130743))) (node (node (lf 14295408773) (lf 125353386082368) (lf 972891875701358672) (lf 14295408773)) (node (lf 1414163272303001642) (lf 8412670155297269645356) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 6241869901) (lf 138001461313572) (lf 6241869901) (lf 6241869901)) (node (lf 3293455) (lf 855775198597922836) (lf 3293455) (lf 3293455))) (node (node (lf 253979) (lf 918820090991050776) (lf 253979) (lf 253979)) (node (lf 48933703852041) (lf 136347495432250) (lf 48933703852041) (lf 48933703852041)) (node (lf 129757741858980) (lf 1130517869235929162) (lf 129757741858980) (lf 129757741858980)) (node (lf 3162443) (lf 828755800259641370) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11074117765) (lf 85770966892555) (lf 909818389160558630) (lf 11074117765)) (node (lf 32438613270563) (lf 1053967664244621336) (lf 32438613270563) (lf 32438613270563)) (node (lf 14027448525) (lf 9150611991234194735176) (lf 14027448525) (lf 14027448525)) (node (lf 17248936145) (lf 8781442887394336833544) (lf 17248936145) (lf 17248936145))) (node (node (lf 1695903) (lf 954857684640038923) (lf 114361557975110) (lf 1695903)) (node (lf 11879702701) (lf 8634040082585348653084) (lf 11879702701) (lf 11879702701)) (node (lf 48934106603545) (lf 666609718516678668) (lf 48934106603545) (lf 48934106603545)) (node (lf 2056427) (lf 8191048000041778364428) (lf 2056427) (lf 2056427))) (node (node (lf 963857191810515078) (lf 981894678989979720) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 175926223011888) (lf 981884780365168694) (lf 175926223011888) (lf 175926223011888)) (node (lf 6376087639) (lf 1130517866820010022) (lf 6376087639) (lf 6376087639)) (node (lf 3244321) (lf 104463537602580) (lf 3244321) (lf 3244321))) (node (node (lf 532509) (lf 1026915279751708696) (lf 532509) (lf 532509)) (node (lf 99740291233317385855918090) (lf 1035947767908483130) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 130857387704486) (lf 630578721601978376) (lf 130857387704486) (lf 130857387704486)) (node (lf 3490133) (lf 909811794104107034) (lf 3490133) (lf 3490133)))) (node (node (node (lf 79174032212100) (lf 109960223064088) (lf 1071947978162110502) (lf 79174032212100)) (node (lf 26941055131685) (lf 9150359765465805717532) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916739) (lf 9150611993433217990732) (lf 14295916739) (lf 14295916739)) (node (lf 974899) (lf 74771488866312) (lf 974899) (lf 974899))) (node (node (lf 14026940557) (lf 1035927979182309430) (lf 114361960628292) (lf 14026940557)) (node (lf 12013838485) (lf 9150404810258172526636) (lf 12013838485) (lf 12013838485)) (node (lf 119311441764553) (lf 138001058529300) (lf 119311441764553) (lf 119311441764553)) (node (lf 25636552798) (lf 7969786150348663422988) (lf 25636552798) (lf 25636552798))) (node (node (lf 50029725442067) (lf 981901276328181844) (lf 50029725442067) (lf 50029725442067)) (node (lf 55531042086981) (lf 8486403093894271664182) (lf 55531042086981) (lf 55531042086981)) (node (lf 6376104025) (lf 138000521019440) (lf 6376104025) (lf 6376104025)) (node (lf 3457325) (lf 855775198732140566) (lf 3457325) (lf 3457325))) (node (node (lf 15235063971) (lf 112155286781976) (lf 15235063971) (lf 15235063971)) (node (lf 44535388921869) (lf 1026932871938015296) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030076604459) (lf 855766401699463176) (lf 61030076604459) (lf 61030076604459)) (node (lf 3514795) (lf 792723701350400036) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3391859) (lf 828755801064947750) (lf 1335429)) (node (lf 6912532515) (lf 981894675969933336) (lf 6912532515) (lf 6912532515)) (node (lf 990906280989769868) (lf 1053967664244621376) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 7315693645) (lf 7969732104954111623176) (lf 7315693645) (lf 7315693645))) (node (node (lf 81000834017446539126980612) (lf 136348502523928) (lf 104465416355888) (lf 81000834017446539126980612)) (node (lf 130303739076749) (lf 900805692213428252) (lf 130303739076749) (lf 130303739076749)) (node (lf 990910679573217428) (lf 9150639020528540401750) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 991351) (lf 999873891047030792) (lf 991351) (lf 991351))) (node (node (lf 7748434236364146507923) (lf 112155286831111) (lf 111057654333508) (lf 7748434236364146507923)) (node (lf 105015642742935) (lf 7822320301741961707564) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510733373595) (lf 1130496975293464602) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260681) (lf 855766402504769556) (lf 3260681) (lf 3260681))) (node (node (lf 1946329101) (lf 1117012563684425818) (lf 1946329101) (lf 1946329101)) (node (lf 48933703852103) (lf 8486529194683838267446) (lf 48933703852103) (lf 48933703852103)) (node (lf 15772442819) (lf 138004682752110) (lf 15772442819) (lf 15772442819)) (node (lf 3178821) (lf 936831191234428950) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483101701) (lf 3441021) (lf 999900283486847014) (lf 2483101701)) (node (lf 7046750217) (lf 1053958868151468056) (lf 7046750217) (lf 7046750217)) (node (lf 14027448523) (lf 9150539933640156676168) (lf 14027448523) (lf 14027448523)) (node (lf 7449960495) (lf 855777396815904776) (lf 7449960495) (lf 7449960495))) (node (node (lf 1187979) (lf 1035913685531148316) (lf 12752191558) (lf 1187979)) (node (lf 16040468655) (lf 7822338307344378200092) (lf 16040468655) (lf 16040468655)) (node (lf 122610110881943) (lf 1130496974085505032) (lf 122610110881943) (lf 122610110881943)) (node (lf 2039929) (lf 666609717644263436) (lf 2039929) (lf 2039929))) (node (node (lf 30238650343447) (lf 126450682822667) (lf 30238650343447) (lf 30238650343447)) (node (lf 4362575931) (lf 9150548925446248644652) (lf 4362575931) (lf 4362575931)) (node (lf 761885) (lf 1130525563267301412) (lf 761885) (lf 761885)) (node (lf 3227925) (lf 855777397621211156) (lf 3227925) (lf 3227925))) (node (node (lf 6375596059) (lf 1026906483658555416) (lf 6375596059) (lf 6375596059)) (node (lf 99135754527527676485861384) (lf 1035937872303685690) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1892455) (lf 1130525566220091472) (lf 1892455) (lf 1892455)) (node (lf 3342667) (lf 8191120065332397817882) (lf 3342667) (lf 3342667)))) (node (node (node (lf 188423) (lf 85763786211339) (lf 91266445000742) (lf 188423)) (node (lf 58827831861283) (lf 1117021358502264856) (lf 58827831861283) (lf 58827831861283)) (node (lf 14027432081) (lf 8043735291414593568844) (lf 14027432081) (lf 14027432081)) (node (lf 17248690353) (lf 909828288926007304) (lf 17248690353) (lf 17248690353))) (node (node (lf 1140957193) (lf 981879286095626284) (lf 130854232637510) (lf 1140957193)) (node (lf 3959873587) (lf 9150566931048665137180) (lf 3959873587) (lf 3959873587)) (node (lf 48934106505241) (lf 1130494775330652172) (lf 48934106505241) (lf 48934106505241)) (node (lf 761917) (lf 6272640659568023879692) (lf 761917) (lf 761917))) (node (node (lf 1677910037) (lf 1035937874786959432) (lf 1677910037) (lf 1677910037)) (node (lf 5033746499) (lf 918834384642506806) (lf 5033746499) (lf 5033746499)) (node (lf 778319) (lf 1130534359494672422) (lf 778319) (lf 778319)) (node (lf 3375401) (lf 972858889278636052) (lf 3375401) (lf 3375401))) (node (node (lf 532497) (lf 100059450884120) (lf 532497) (lf 532497)) (node (lf 120410282221763) (lf 1053968763756265530) (lf 120410282221763) (lf 120410282221763)) (node (lf 66527500755045) (lf 855765302187819016) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424599) (lf 855775199671664676) (lf 3424599) (lf 3424599)))) (node (node (node (lf 109960827576454) (lf 112159514787864) (lf 104465954062378) (lf 109960827576454)) (node (lf 33538124898317) (lf 7527091322972686172188) (lf 33538124898317) (lf 33538124898317)) (node (lf 14430134419) (lf 8412679184486756958292) (lf 14430134419) (lf 14430134419)) (node (lf 13651122103079349665842) (lf 74773770567688) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 936845489248239752) (lf 9328656442) (lf 114361960628294) (lf 936845489248239752)) (node (lf 101167016476820) (lf 954857684640153644) (lf 101167016476820) (lf 101167016476820)) (node (lf 1117012018962530504) (lf 1130534358286712852) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3187075) (lf 909828289194442764) (lf 3187075) (lf 3187075))) (node (node (lf 85231410240267290920763402) (lf 1117009265149542484) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 97926090784102505085681668) (lf 8043699250522946633782) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 761945) (lf 138000521297968) (lf 761945) (lf 761945)) (node (lf 3408183) (lf 747680008495218710) (lf 3408183) (lf 3408183))) (node (node (lf 12013887651) (lf 125351036928024) (lf 12013887651) (lf 12013887651)) (node (lf 59928551710733) (lf 963886874261880896) (lf 59928551710733) (lf 59928551710733)) (node (lf 13355929156955920744490) (lf 7674521149379438624776) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3457381) (lf 101166076461092) (lf 3457381) (lf 3457381)))))) (node (node (node (node (node (lf 548869) (lf 3457383) (lf 972881984123240484) (lf 548869)) (node (lf 3020201989) (lf 112155286831128) (lf 3020201989) (lf 3020201989)) (node (lf 51132458639373) (lf 1117009263874179136) (lf 51132458639373) (lf 51132458639373)) (node (lf 131407411765419) (lf 855768600722751496) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 614411) (lf 119856096296984) (lf 936853187506864170) (lf 614411)) (node (lf 90671650296583557193433100) (lf 8486322014807327686684) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 46734814781461) (lf 9150566961834990714964) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056419) (lf 999873890375745544) (lf 2056419) (lf 2056419))) (node (node (lf 3422740499) (lf 116557561364538) (lf 999910180702109770) (lf 3422740499)) (node (lf 1396180759362289702) (lf 1116987273641410604) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 136354006204616) (lf 1130500273559961622) (lf 136354006204616) (lf 136354006204616)) (node (lf 3260675) (lf 999903580276899852) (lf 3260675) (lf 3260675))) (node (node (lf 120407194837147) (lf 1035945571099918422) (lf 120407194837147) (lf 120407194837147)) (node (lf 56630687948871) (lf 8412670160794827784246) (lf 56630687948871) (lf 56630687948871)) (node (lf 6913040483) (lf 138002669437008) (lf 6913040483) (lf 6913040483)) (node (lf 3440955) (lf 104465953898518) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597575) (lf 3408249) (lf 792724798580326438) (lf 1597575)) (node (lf 127005875364007) (lf 954875276826345496) (lf 127005875364007) (lf 127005875364007)) (node (lf 1695823) (lf 7896125307828606435400) (lf 1695823) (lf 1695823)) (node (lf 15906726093) (lf 828753600028393480) (lf 15906726093) (lf 15906726093))) (node (node (lf 95118293049477) (lf 85771235573788) (lf 104465416650800) (lf 95118293049477)) (node (lf 1062946280693858444) (lf 1026906483658850332) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232775721031) (lf 9150621013826612281444) (lf 52232775721031) (lf 52232775721031)) (node (lf 974935) (lf 6124985642184786214924) (lf 974935) (lf 974935))) (node (node (lf 83418980732527781374738436) (lf 116557561364544) (lf 114356189265990) (lf 83418980732527781374738436)) (node (lf 9076626847213796245654) (lf 9150485875051465343020) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224371956933029675162) (lf 137999044624410) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244301) (lf 855768601528057876) (lf 3244301) (lf 3244301))) (node (node (lf 121506572181645) (lf 1117019160485757030) (lf 121506572181645) (lf 121506572181645)) (node (lf 57729259986953) (lf 112155286831162) (lf 57729259986953) (lf 57729259986953)) (node (lf 59930162274341) (lf 7852589124) (lf 59930162274341) (lf 59930162274341)) (node (lf 3211591) (lf 972859989864153110) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483200005) (lf 3383707) (lf 909831589474156582) (lf 2483200005)) (node (lf 1333122667527847972) (lf 1053959967663112216) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 16040845519) (lf 9150548940839411433544) (lf 16040845519) (lf 16040845519)) (node (lf 16040943823) (lf 855780695350837256) (lf 16040943823) (lf 16040943823))) (node (node (lf 1302667) (lf 94561892663307) (lf 130854635896942) (lf 1302667)) (node (lf 16040452263) (lf 7896161312436369653788) (lf 16040452263) (lf 16040452263)) (node (lf 1108004270019068054) (lf 137997836664840) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 136905775325369) (lf 6272586616372495335436) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 84023517438318590189256710) (lf 136348502523968) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4094009373) (lf 8634103141776224976940) (lf 4094009373) (lf 4094009373)) (node (lf 14832853197) (lf 101166210785318) (lf 14832853197) (lf 14832853197)) (node (lf 3277079) (lf 792714905257377812) (lf 3277079) (lf 3277079))) (node (node (lf 12819095703) (lf 94561892663320) (lf 12819095703) (lf 12819095703)) (node (lf 14497161352) (lf 981901273039798330) (lf 14497161352) (lf 14497161352)) (node (lf 108203214782563847118798918) (lf 5682227753418909384712) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211601) (lf 909831588668850202) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1368199) (lf 9060171800) (lf 8781559997477323096102) (lf 1368199)) (node (lf 129204361715875) (lf 7527046286976412385308) (lf 129204361715875) (lf 129204361715875)) (node (lf 6107603027) (lf 8412679180088710447180) (lf 6107603027) (lf 6107603027)) (node (lf 140753461969072) (lf 104462732017672) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 3288473609) (lf 100059450884107) (lf 999913478834339920) (lf 3288473609)) (node (lf 1499315) (lf 819749694476828716) (lf 1499315) (lf 1499315)) (node (lf 66526426865737) (lf 1130514566540247052) (lf 66526426865737) (lf 66526426865737)) (node (lf 2105581) (lf 855777397084340236) (lf 2105581) (lf 2105581))) (node (node (lf 1677893641) (lf 981896874993221643) (lf 1677893641) (lf 1677893641)) (node (lf 124258908455107) (lf 1035927976698970166) (lf 124258908455107) (lf 124258908455107)) (node (lf 122610245099679) (lf 1130514568553513002) (lf 122610245099679) (lf 122610245099679)) (node (lf 3244331) (lf 7969930269934786052116) (lf 3244331) (lf 3244331))) (node (node (lf 2886000675) (lf 981884780365135896) (lf 2886000675) (lf 2886000675)) (node (lf 8043708269824413548682) (lf 1026930672914726976) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7047274569) (lf 7969660047360073564168) (lf 7047274569) (lf 7047274569)) (node (lf 3490139) (lf 8781397866791225835556) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 286739) (lf 3441003) (lf 7969903257133114802212) (lf 286739)) (node (lf 15369281699) (lf 125351036977176) (lf 15369281699) (lf 15369281699)) (node (lf 121510062301387) (lf 1053959967663112256) (lf 121510062301387) (lf 121510062301387)) (node (lf 9224444023324234301610) (lf 6125057697579801018376) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1663115) (lf 125353654517784) (lf 909820590197129258) (lf 1663115)) (node (lf 90673421238059478307602444) (lf 918820090991296540) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 102762974726246480931749908) (lf 9150621005030519259220) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1859763) (lf 7969903241739952013320) (lf 1859763) (lf 1859763))) (node (node (lf 10403094675) (lf 125351036928011) (lf 118760007336024) (lf 10403094675)) (node (lf 101717107957927) (lf 963864884029161516) (lf 101717107957927) (lf 101717107957927)) (node (lf 12765570287955625000986) (lf 1130514567211335702) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3449251) (lf 909804095509413900) (lf 3449251) (lf 3449251))) (node (node (lf 981871590655615114) (lf 1026940568519524363) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 98531217821735768226848774) (lf 8043744286519220420662) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15504023779) (lf 16845881412) (lf 15504023779) (lf 15504023779)) (node (lf 3350935) (lf 972881983183716374) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 3506553) (lf 8781442903887011250214) (lf 1335443)) (node (lf 1035927981531652230) (lf 1035940071326973976) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449747535) (lf 8633995070778330677320) (lf 7449747535) (lf 7449747535)) (node (lf 1941677) (lf 7453232278088559411208) (lf 1941677) (lf 1941677))) (node (node (lf 6346382602072256233604) (lf 900805696709787676) (lf 96764003139632) (lf 6346382602072256233604)) (node (lf 7449485359) (lf 7527172387765978988572) (lf 7449485359) (lf 7449485359)) (node (lf 52232641372183) (lf 16845881461) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986667575) (lf 855765302456254476) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537312389) (lf 119855827861568) (lf 122052770775110) (lf 10537312389)) (node (lf 16644513974) (lf 8633995055385167888428) (lf 16644513974) (lf 16644513974)) (node (lf 1810525) (lf 1130534358689366042) (lf 1810525) (lf 1810525)) (node (lf 3211535) (lf 855774099086278676) (lf 3211535) (lf 3211535))) (node (node (lf 990878240020267148) (lf 85765799510040) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 48933166948361) (lf 125351036977210) (lf 48933166948361) (lf 48933166948361)) (node (lf 107598678076771388835266596) (lf 138003608223814) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3342663) (lf 828753601236353050) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10000343173) (lf 3506559) (lf 104464745562150) (lf 10000343173)) (node (lf 1400875) (lf 1053962166686400536) (lf 1400875) (lf 1400875)) (node (lf 5436448785) (lf 9150566955237920948296) (lf 5436448785) (lf 5436448785)) (node (lf 1076488969238724782) (lf 7969786148149640167432) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1433735) (lf 900814492534374444) (lf 118759604551748) (lf 1433735)) (node (lf 4362477613) (lf 8634031075386093895708) (lf 4362477613) (lf 4362477613)) (node (lf 5973401685) (lf 1130525561388253192) (lf 5973401685) (lf 5973401685)) (node (lf 1153058410315055288) (lf 693631313126834188) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 118209782145171) (lf 954873081494143048) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819218590) (lf 9150638997438796218412) (lf 12819218590) (lf 12819218590)) (node (lf 14832738461) (lf 137999849930790) (lf 14832738461) (lf 14832738461)) (node (lf 3244315) (lf 936853186030469140) (lf 3244315) (lf 3244315))) (node (node (lf 532511) (lf 954857684640038936) (lf 532511) (lf 532511)) (node (lf 58829979623499) (lf 1026938369496236090) (lf 58829979623499) (lf 58829979623499)) (node (lf 135805726941351) (lf 630578719320277000) (lf 135805726941351) (lf 135805726941351)) (node (lf 3391829) (lf 84667093516314) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4899151881) (lf 4295163915) (lf 972868785957175334) (lf 4899151881)) (node (lf 1053936882281627786) (lf 8412490002516081475612) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 6107586579) (lf 8634058123372137234508) (lf 6107586579) (lf 6107586579)) (node (lf 958515) (lf 999903580008464392) (lf 958515) (lf 958515))) (node (node (lf 5436219409) (lf 981884780365135883) (lf 130854232637544) (lf 5436219409)) (node (lf 12282388627) (lf 8043600165833586163756) (lf 12282388627) (lf 12282388627)) (node (lf 5973286937) (lf 1130488178797658132) (lf 5973286937) (lf 5973286937)) (node (lf 7986864223) (lf 8191120057635816423436) (lf 7986864223) (lf 7986864223))) (node (node (lf 1269787) (lf 1053954472319729740) (lf 1269787) (lf 1269787)) (node (lf 46734412161093) (lf 7822320307239519846454) (lf 46734412161093) (lf 46734412161093)) (node (lf 122610177917086) (lf 1130534359763107882) (lf 122610177917086) (lf 122610177917086)) (node (lf 3375405) (lf 7969732112650693017622) (lf 3375405) (lf 3375405))) (node (node (lf 11208532131) (lf 1116992771199516696) (lf 11208532131) (lf 11208532131)) (node (lf 8634058124478159274122) (lf 954875276826345536) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8121032777) (lf 6124994647185017716744) (lf 8121032777) (lf 8121032777)) (node (lf 3408225) (lf 855780697229885476) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1106053) (lf 3342703) (lf 972867686445547556) (lf 1106053)) (node (lf 1026915284114751620) (lf 918844280247222296) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121510062301325) (lf 1053962166686400576) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315742821) (lf 738665110377365512) (lf 7315742821) (lf 7315742821))) (node (node (lf 42334217805837) (lf 128649974185995) (lf 909828291610361904) (lf 42334217805837)) (node (lf 130303739125901) (lf 1026906483658801180) (lf 130303739125901) (lf 130303739125901)) (node (lf 121510330785941) (lf 8634058128869695373398) (lf 121510330785941) (lf 121510330785941)) (node (lf 958565) (lf 936823496263729160) (lf 958565) (lf 958565))) (node (node (lf 14161207443) (lf 128652189450298) (lf 118753161953348) (lf 14161207443)) (node (lf 135802102669479) (lf 1053936877918748716) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610379350219) (lf 1130534358420930582) (lf 122610379350219) (lf 122610379350219)) (node (lf 3178761) (lf 8191264172823892541452) (lf 3178761) (lf 3178761))) (node (node (lf 1946378261) (lf 1053962166686400519) (lf 1946378261) (lf 1946378261)) (node (lf 48933166964805) (lf 8486484158687564480566) (lf 48933166964805) (lf 48933166964805)) (node (lf 15772475619) (lf 138002669486160) (lf 15772475619) (lf 15772475619)) (node (lf 3473729) (lf 936831191234412566) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1089541) (lf 3375485) (lf 909828290939273254) (lf 1089541)) (node (lf 7046750245) (lf 981901273039798296) (lf 7046750245) (lf 7046750245)) (node (lf 6375989319) (lf 8412670170690432434248) (lf 6375989319) (lf 6375989319)) (node (lf 1957999) (lf 747672311913824264) (lf 1957999) (lf 1957999))) (node (node (lf 385041) (lf 954848892238331932) (lf 972874283515314224) (lf 385041)) (node (lf 11879702699) (lf 8412616103305648078876) (lf 11879702699) (lf 11879702699)) (node (lf 122610110882003) (lf 1130488177992351752) (lf 122610110882003) (lf 122610110882003)) (node (lf 16577781975) (lf 7674512144379207122956) (lf 16577781975) (lf 16577781975))) (node (node (lf 954848892909928580) (lf 125351036977163) (lf 999917871512141912) (lf 954848892909928580)) (node (lf 1414163272303001626) (lf 8634031084182186917932) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 6241869853) (lf 137999715696676) (lf 6241869853) (lf 6241869853)) (node (lf 3326223) (lf 7453232284685629177876) (lf 3326223) (lf 3326223))) (node (node (lf 253975) (lf 954848888546885656) (lf 253975) (lf 253975)) (node (lf 57729796874249) (lf 954873077803057210) (lf 57729796874249) (lf 57729796874249)) (node (lf 15369781412) (lf 999910175803162698) (lf 15369781412) (lf 15369781412)) (node (lf 3195211) (lf 855777398023864346) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11074183301) (lf 126452897726475) (lf 91266444984358) (lf 11074183301)) (node (lf 58826892337187) (lf 1117018059967332376) (lf 58826892337187) (lf 58826892337187)) (node (lf 14027448521) (lf 8634112164368642523208) (lf 14027448521) (lf 14027448521)) (node (lf 17248936113) (lf 104465953783816) (lf 17248936113) (lf 17248936113))) (node (node (lf 1695919) (lf 954857688331354156) (lf 118759604551750) (lf 1695919)) (node (lf 11879686289) (lf 8412697168098940895260) (lf 11879686289) (lf 11879686289)) (node (lf 5973401673) (lf 1130484879725854732) (lf 5973401673) (lf 5973401673)) (node (lf 2056411) (lf 855774098549407756) (lf 2056411) (lf 2056411))) (node (node (lf 963870385950048390) (lf 981894679258415176) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1597507) (lf 1026920777309962294) (lf 1597507) (lf 1597507)) (node (lf 6376087631) (lf 999890384593862694) (lf 6376087631) (lf 6376087631)) (node (lf 3227943) (lf 909808493555908628) (lf 3227943) (lf 3227943))) (node (node (lf 4362280977) (lf 1035922479140667416) (lf 4362280977) (lf 4362280977)) (node (lf 99740291233317385788735498) (lf 1053962166686400570) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 135255434215590) (lf 5682263782215928414216) (lf 135255434215590) (lf 135255434215590)) (node (lf 3539285) (lf 8781559990880253329434) (lf 3539285) (lf 3539285)))) (node (node (node (lf 900799099506311300) (lf 109955994812427) (lf 855780697632538666) (lf 900799099506311300)) (node (lf 26941055131661) (lf 819740897981153308) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916691) (lf 8634112166567665778764) (lf 14295916691) (lf 14295916691)) (node (lf 811091) (lf 909801896486141960) (lf 811091) (lf 811091))) (node (node (lf 11879456905) (lf 1116992772206690358) (lf 118760007204932) (lf 11879456905)) (node (lf 12416491669) (lf 94562295431212) (lf 12416491669) (lf 12416491669)) (node (lf 136903762043093) (lf 138001461182484) (lf 136903762043093) (lf 136903762043093)) (node (lf 25636487262) (lf 104465953816588) (lf 25636487262) (lf 25636487262))) (node (node (lf 50031738724379) (lf 1026937269984591883) (lf 50031738724379) (lf 50031738724379)) (node (lf 46734412128261) (lf 8633977046484216512566) (lf 46734412128261) (lf 46734412128261)) (node (lf 778333) (lf 1130514568956166192) (lf 778333) (lf 778333)) (node (lf 3522861) (lf 7453232285785140805654) (lf 3522861) (lf 3522861))) (node (node (lf 11476983971) (lf 116553870163992) (lf 11476983971) (lf 11476983971)) (node (lf 59928551710789) (lf 1035940071326974016) (lf 59928551710789) (lf 59928551710789)) (node (lf 13355938164705535475786) (lf 675614715459846152) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3375461) (lf 8781442902787499622436) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1597573) (lf 3424627) (lf 855777398829170726) (lf 1597573)) (node (lf 6912598055) (lf 1026930672914726936) (lf 6912598055) (lf 6912598055)) (node (lf 1062963875027697804) (lf 1117018059967332416) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7315693613) (lf 8191093033839028895752) (lf 7315693613) (lf 7315693613))) (node (node (lf 81000834017453136398098442) (lf 136347495104523) (lf 104465416372272) (lf 81000834017453136398098442)) (node (lf 792728653582860428) (lf 918820090991345692) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 118761551708308) (lf 8486529214475047567450) (lf 118761551708308) (lf 118761551708308)) (node (lf 8121147495) (lf 1071931485487693832) (lf 8121147495) (lf 8121147495))) (node (node (lf 1220629) (lf 112159246352448) (lf 114356189265988) (lf 1220629)) (node (lf 135802505322663) (lf 7896107278036934131756) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610245066907) (lf 1130500273828397082) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293449) (lf 7453160227091591118868) (lf 3293449) (lf 3293449))) (node (node (lf 4093878293) (lf 1035953267949748324) (lf 4093878293) (lf 4093878293)) (node (lf 57729796874311) (lf 8634103147273783115830) (lf 57729796874311) (lf 57729796874311)) (node (lf 15772442787) (lf 16844898372) (lf 15772442787) (lf 15772442787)) (node (lf 3195205) (lf 999881586957139990) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630585349) (lf 3473789) (lf 101166210678822) (lf 4630585349)) (node (lf 3288637449) (lf 1117009263874179096) (lf 3288637449) (lf 3288637449)) (node (lf 14966989007) (lf 8043744296414825070664) (lf 14966989007) (lf 14966989007)) (node (lf 7449927759) (lf 765686708007419912) (lf 7449927759) (lf 7449927759))) (node (node (lf 1187975) (lf 1053928084040663068) (lf 114361961480272) (lf 1187975)) (node (lf 11745452199) (lf 8043699236229295472668) (lf 11745452199) (lf 11745452199)) (node (lf 135804250415255) (lf 1130500272620437512) (lf 135804250415255) (lf 135804250415255)) (node (lf 13872496543863466164312) (lf 8781316788803793485836) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 47830836387863) (lf 126453166161984) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094124077) (lf 8412697176895033917484) (lf 4094124077) (lf 4094124077)) (node (lf 6241820749) (lf 137999715991588) (lf 6241820749) (lf 6241820749)) (node (lf 3277077) (lf 7453250299084138692628) (lf 3277077) (lf 3277077))) (node (node (lf 6375596055) (lf 1035913683047514136) (lf 6375596055) (lf 6375596055)) (node (lf 119311039013001) (lf 1117002666804314170) (lf 119311039013001) (lf 119311039013001)) (node (lf 61029942616135) (lf 138002668781648) (lf 61029942616135) (lf 61029942616135)) (node (lf 3391821) (lf 765696606027989018) (lf 3391821) (lf 3391821)))) (node (node (node (lf 319495) (lf 85771235328024) (lf 7674755353052736733222) (lf 319495)) (node (lf 90067113590792198824411146) (lf 6715389547731715719196) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027399313) (lf 8412670172889455689804) (lf 14027399313) (lf 14027399313)) (node (lf 140753462198480) (lf 936849886690279432) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 139277) (lf 1026915279751708683) (lf 936859785516154954) (lf 139277)) (node (lf 3691405347) (lf 8486529180390187106332) (lf 3691405347) (lf 3691405347)) (node (lf 66526426882073) (lf 1130496974353940492) (lf 66526426882073) (lf 66526426882073)) (node (lf 1711431637323710524) (lf 828753600296828940) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 13745439023113) (lf 1117002667811340360) (lf 13745439023113) (lf 13745439023113)) (node (lf 5570650179) (lf 954863182198341686) (lf 5570650179) (lf 5570650179)) (node (lf 778271) (lf 1130500274902138922) (lf 778271) (lf 778271)) (node (lf 3424553) (lf 81370840350740) (lf 3424553) (lf 3424553))) (node (node (lf 10625612833327407104016) (lf 100059853537304) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 129206375243971) (lf 918844280247222336) (lf 129206375243971) (lf 129206375243971)) (node (lf 57731273498697) (lf 666607516205088776) (lf 57731273498697) (lf 57731273498697)) (node (lf 3490135) (lf 7453232293481722200100) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1138699) (lf 116557292929048) (lf 909828291207708714) (lf 1138699)) (node (lf 59926403964941) (lf 7822239228152575868956) (lf 59926403964941) (lf 59926403964941)) (node (lf 14698569923) (lf 9150548947436481200212) (lf 14698569923) (lf 14698569923)) (node (lf 2056439) (lf 1071931485487398920) (lf 2056439) (lf 2056439))) (node (node (lf 1204243) (lf 109960491499578) (lf 118760007204934) (lf 1204243)) (node (lf 11946721428) (lf 981879282807029804) (lf 11946721428) (lf 11946721428)) (node (lf 119311374647496) (lf 1130488178931875862) (lf 119311374647496) (lf 119311374647496)) (node (lf 3195139) (lf 936849886958714892) (lf 3195139) (lf 3195139))) (node (node (lf 85232590831888008332066826) (lf 981902375571374166) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 97926681079912863791333380) (lf 8412634131997808754742) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 761937) (lf 1130534360165761072) (lf 761937) (lf 761937)) (node (lf 3424567) (lf 855777397755428886) (lf 3424567) (lf 3424567))) (node (node (lf 15235113123) (lf 126450682773528) (lf 15235113123) (lf 15235113123)) (node (lf 51132727140421) (lf 981901273039798336) (lf 51132727140421) (lf 51132727140421)) (node (lf 13355938164155175485482) (lf 7969669054559328321544) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3506533) (lf 104464611049508) (lf 3506533) (lf 3506533)))))))
set_option maxRecDepth 524288 in
private def p35346 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ebc05d870d0e6d48d639880baa467208c3d4523180be01846a7522f888615ca8fcc0890dae1b548fc522d8d1619fc193834aa44f0d742578390a44b472c1609207805e09c28f1c4391ae935862fa835d0a160f5a69cc08b23c533d669c921b23f61bf46b0834d0dfa0b140338085244e0d2c1a78303063a03040d981cb03863424903922502ba01d40278cf4a44f1bf46b851f7809e01d26a0c08f087a036269cc2c500ce35040f791f71a820b141a68d3919fa06cc0e581c703860d2c1819226a447488c05d522b90461d12913c0890e0235c4913805500ce01d2903c2af1a12348402e810501d6051490392298e8a208c3985227a43e3424912ccc100ba0abc0738d21240e058c08292238e6646140a25221998209146c5477981ce02ec39a82d30e131c243bc521f8106021468e521190661d02904c05d241147868f08716a40f34246c4805d087602ea8ffc2c500ce47de18882289b1b204c3a84d418d160d2c18882f89a7303041a74d379a6e32e41cd8d388e031b540fb8270869b0d346c686fd86220d2a1a6c34d1a821bf48e78d5d046a1c028f3c2c1069d1c06669804d22f10d3637e91cf23ee0a6402a8d7f0e0203341a691ff1ab935be181834a99fb0b141a7434d80ce0b140f7834d045133ae0dd81448e030d3c0678ceb0e02334a675c34f058a357437e91f7053208e46bf47018dfa01548e780748dfb1bf4063921e8dfb33ac8fb921b01be0aec04086e30dfa35bc1529211243e03340e581c70386370c68b8d2f03321c040b1815d19f91c06082805d23ba479c90380bb056235741148303028a1d0c380874d0ab205fa90fd1f7241a486a67eccfd19a6015c8c65211a3ee486c15d834f19d647dc01792051a5e066437e8d6f0dc60a940f78d5d0562017c01980df23ce020436b86d501aa072c0e383ef1b86345c6dc91dd020a142c908521d906a1d3237ecceb23ee486c06f91e70576020413986d70daa0a441388d41005e00cc02192051a5e066404c87230dfa1d2c1a780d50396071c1f78dc31a2e36e4082850b02fd486e37186d505460a9c04682c12431473e06091cea43307c41385217888615ba90ac8330f49484e2158061037a02ec39887050f5215541c4521182fe02ec3a6920f906a1cba906c2bb069d47de8fb8d8ca40f041402e9206a4171b5c0c7c08b031d476e345867f00ca019c19391daa413041405d92078e5e1cc438087050e9a1d140bf8555028d48160e191caa40704340a952018e8e204c3ac51f7a3ee033c90051f7a3ee47ec6b786e5069e030406381c305b235fc13a82771a8233ac17b8055035602ba900c34b062235748fb91fb1ade030c15d8d7f04ea09dc6a08ceb00aa47fe03a823919a547f641a873aa3ef47dc8ff834ea3ef47dc8fe51ff8186033c16282bb1aba35fc11c823319a635040288074a3fb1b5c344867f0396071c6e18d171b66132c2578b3aa3f71b548f5c08d23d547e620883eaa2ff023c8bf475b8e121d6a8fbc1cb0ab2370a8fac04d00e947ce42491f1907620328f7c31302a547b63ad80bb0e121cd28f1c6d723c547ae160826ca3d30c4c1a551e783661b5c0da81b71a5e345c8f2c08b23c704540c951e190661cb28efc053015d477621b8db2a3b703340678352a3b303040618352a3af019c16291d583de08a203dc06300f5474e19686cca3a3019c16281ef0455473e061834ea39b1a7437991530d7d472e36b91c98116064a8abc69d22ad0d361888d8c86970d34069834a8f03152c24d47138e261e028e2c1f903f61a4a361c48d0faa1b0c388c711105d46e634a91c52371471e0518424a38b154c38ac8250e2a21148e1c69d0de9465e8cb87828e1f20a4387879506a9470617382fa8d9f1ad436751bf8d6a1be4367c32d0d9d46f62b780d7069d46ee37c86caa3731a7436151b783b627528dac1f3006946ce38a8790a3631c5442291aaa35f07c402a8216a35b11c427b91a6a3571aa437a51a988e215348d3c133093946963c8877b908e1dea8d1c5830f9e20ec3f751a18d2a1b0a8cfc5470dd944b626b8385225946762a7919b8c5a1bb240fc81f0cf91f4641587d0a3331f343f0c8470fc1465e4238824a32b1c3c3bf83088fb3211c3ec51938c4e151c1f0841a8fe3160c414882b0fe146462d986eb0935463e3548306a31b018c07b8074a317462c749839f1d09462e1d98e9707463a0a8c4c0c1018a15ba1d9c3b3073a3a228c3c7ab230b204c3a351838196034401a51818d2e16c40fac6df0ff620ac41e41f383e607d4349517f88860fba8bec6b30ad145ee22380d8898b1a0434684c4a2f3018c03a5177821a04da264c6350dd9130e264868309852f46664850b199d15b636a8bd08ad315b406a8568a2eb10fc2b751738dbe0d5441c883b0f2545c610a820f006945be35184f10d8545b62a786eca2d714d41e7861922d3143436f87e122cf211c41b5165858609b28b1c1f704d1458634a86c10b56457e41387f990761fe28aec6df0eea206441f515b8d2204bc17d51598a62143a8abc6c122ab1bcc8a9c82522a3211c422514f8d1a1a0c2eb85d1058e08a28a6c6950d461b0a8a5c47508ee00d28a4c2dd228f0cf419a51458a621554235850c8777135c22683baa28713642768be2a28313642768b70a27f304426b8beca27b088412346bf8d2a1afa1ddc3850775) (ReplayFast.packedGroup 6 0x2ec11185bd0c76193c8ee8dc2a58f48ac3a7520f802a02ec90786fea58b1fac3b54d338daa34cc6af9219811a4862961c2bd0c9d4ade0f892b6a58301940e484bd02a91e8641187a0a57f04348f747af8f1e1eba95ec0890daa0a4c136523da47a02ea95dc72f01751cee01d805b01ca065c038873b02494a160469284a57303cc16c52b78daa0234148826ea3ff07bc8ff52b580b6037404c807125671c1439352b1820a0512957c53108d6155428751b380ce46ca956c1c32419097e042825ea557477c12387611059477e34a91dea553192c953c6870cfe174294cc33d06a94a3e15b8270a50b1b5494c527f90921e1641d87849a03016c07281b703be051491587548f0f204c3b44701995a34e43c3868b0cfe1c04192832719df070c67e4701995a1e1c18186d50e02280444b8a13067a33bc1aa82cb048a08e41968a5d0d2a455c8ef8637104e039c41d92830f0a0cdc19c82e305ca4a12677c6d70daa293c50087930f3220ec3cd878510a20cdc33a8ced8ab21bd2380cd3901161b5c345867f0dc633bc0b3816319da49fc683926b021e0cac0c982b901821c0416c82f7054933be11f816702c633b417b8d00995b1e1c9478d1f195a32dc11c8d211a360c446914cada51e32b466d8ceea51f32b4677928f24f3018c93c528fa51e32da952c7cb0f1e1caa947d28f1a594a8e3b587eb0e514a8668c929d81e60a6416c528f995a33bc121928f1a41490e04480f30532490a656cd21253a34646568cb700c6014403a80c301820d3c6914cad995a1e1c36a832d02ce28045098a5d067a348c1888d1b047208f41aa91df253f20a43ca529d823e1a2c94dc20305fd4a660fb82bf04e14a5e15c8228a52b1b04949c6df104e20ec41c476190321d828f0c0bb23c201c2948c01b009a06c40c8528f85ee3462946c0c1019a47da943c5590a1d1b0e34a846709d614cc36147118e221f528d9c2b923a91e1e8d9878705ee0d2c94347878daa1e1c1a5928319ee057450051df8d3a1b023c3c78723be0d2c6c192830daa0bdc67b815d14254a2e14c81b0a513039c6a251df8f0e1a2c8ef82fea50f1a2c17f86d71a4634d4045810f0322472c09780cd018201d4661927b8486366a8efc6d5069625144a08a1323be348a3f1c83b0fc5477e36b810f23be06448e59283025e030403a8163198546ce345927b1b051e1e19e928705ba0cdc3c6879b10a20d2c8d59289067a0b7419b878710561dfc6c192832366463c119815d1a6a0bdc67b52898dae1b542ac8a4ea50f0d2c691808b25061b5c36a89ed250e36640e28193021e057467b52878dae1b542ac8b98a50b01741aa82cf059a06dc130814524561d9a414c82b10511cd639a80baa507348c940cd391a1549fe67f91df19d949f63ef87f5109d1f3e41d87cea4f70bec8ef8d20a4f303dc8fb527787de365293ac2711ac546ce19e92690f070d548d98782a4e71a9c2ad86f4a4e3022c36a826f04da00bc06991caa4df17748b04d39838234e2935c08b0dae49aa936c08b0dae00e401d8ce119ee49ae08781a3032149a616e8336a4cf00bc00d821705fd1cee39d88350e31362e68e85f51a5129ae165926719ea29ac6a4823b1b152f465e88cb6a4cf0b241a78a6b23f619fc34481b30386071c0e5921f0696132c18192671b0a362421b82cd05a2342469084af020a495a933c6d716222c3c2b18d8899e7110406c4cb3888e15ba535c2cb1966039c9338a6b06960c4466d8cbb047e0bdc6984cdb809e497a536c4371a9d29ae16492690dca1b5c33f8689035633cc033831123b20d4c11480c70396007426580af19b626b45368a5f14d605042b18d1299e71b940d58d031a3633cc0ae8197135949a60e3831306a5499e16580e724cb0b24929c1c3069d48ee078923aa3bf043c9024cf18182031c8ef4cdb99e2335c0cb8cda99e306740cc8cee996732cc165925f0036013c028920523de494c1198cf102ba3402929c23324a5497e03186e10dc601d407c8668a4a7271c36b89d300a248e468c8177135932ce92f8cb323df01940e391ee9967497c902823924a632d465b926502ba0bdc65952658dca1b5c4e989c702ee26b417b81aaa4bf1a2c344925f038e070c08e82f724a5497e92f926385920d3a930c1b7036a33fa31fc05f0e661d6405d863f0445497e165924aa4bb098405d920f0ec9493636b86d507d649341f88039013549564118756a4a708cc11c8cb88e371d54382c8230e35039e8f48cf5244a039c68181b70e09489636a807f0106021468d8d4303864892073c0db01ce32ec03192548e0b33d4681805d069a496415780bb0e621c143a287a900ba496492e816302ba32ec679804f22f2353c6a680c1018a356c1ac92530b7e0e4292ed24f00ba1b5c0a384a50ad2156c6ac525b81e201d292cc4391a9d495e02e80bb2452052a92ac0e701c232ec8fa8cdca49f03fc082924ea4a71b5c25284af0ae63562928c8470f05493e9028d1aa49b1b5c36a808f07d633942088daaa4971b8c37086609b53354c2e28da88e4b20d439252499a36171469351678cfa1b7c8b3881aa48f211437a52458d2a470c422c6df22ce2112921c055015d490641a8764a47f06d40cc80bb013648f639688330e4548ee044804d015d01de032807724731b94026804f035d47e621e91f8a46f10d421c8da88e1b)) (q (ReplayFast.packedGroup 6 0x33406386d70daa0fbc6908d8e82e705dc0b9803d03961d0401e834d038e01ac94286d70cfe1b5434484cb01ce34261598d051ad612bc31e8c9681cf00f40e3806b0dfa345493d9285243e06cc02d80bb0e62208c3a28d091a7e12bc6c4403d832a34543a080e724f601ac942921f0366016c6b18d9d0566065c0cc80bb19ee3384397924319e220d469a82730dfe1d9401e4d259a2a1d04035927b01aa034c06680c70dae1b5469b83ef1a4234926a6c15f028d34fe02d8163028d34f606080d305b134de035928524f61c04698cd8b1a5d34b62fa83d69a431cc441187a906ae00cc02d839b25a20e2a68cc303045134563a084391a030d346ce4ce382c634da3a0c0e70cb21d0421b842b1b7a072c6cb474180d649ec3a08d230dfa34823a0c0e701aa1b5406986590c9e16f40d987411b3636fc0e381cb074234546718dc08e830e9c06a86d501a6193c2de81b300b61b5c6808553039632bc0b181050e820e2c3d588130e8e34c23a0c0070e8134060358d011b32341e37e8d889a030e9c07380d50daa034c32c864f0b7a06cc96781c71a02338e0828ce29a0301ac93d81cd19cb1bf46844ce380b6058c67140e780d649ec0d980d501a6016c36a80e71a3e35cc0e381cb19ea341c6bd864f02c604142de8d7d1aea0e9c21b8ce3895e051c8c3838e807b01ac9428d6324f6487c06a80c700b61b5c36a803d03ca005413083570bea49da66ed2371b6610c46dc4caf9b32072468546ef8e5a02ea073c0e703960f561228d9a86634b646b140e780d649ec0348d3f2442475418a8311039901ae06a80d30daa01ac32786870cfe175a035c0e7038e01ac0cdcd9d056a352a035c0e7038e367407381c71a02366407381c7033601ac6a580d3047208d4699406b81ce071c93d806b1a45066e21d80e524f606cc06a80c700b61b5c36a819b0e02346c198921f1b1602ec1f787312492349c1ab88231a4a1ea49694331a4f64adc11a8d18833710ec07281b300b6020c05d806b0e5a20cc39180e7038e020c06980c70daa358c13692bd04e634b4670406b887603940d9805b010602ec39888230f521cbc41a87b70eca1d3439688330e46039c0e380d5018e1b5c36a819b07d60fbc1f88357066211248fc83d500d633940cc924c87ab020c6a68cdd007e066404d406b8106016c2e2838b00d60e6c91f8ce28663039c0e392ce8337020c21d81b30dae1b546a58d4f195e365428585f517ae09841ea83d706620ccc377819a81cf039c69e8d0283371884008835f06c2459c0cd817e9a7b08f468a4d0181ce07240e58d0a94db034c06386d503c2079c1388d048c7704cc25041499076207433e40e79a7a35bc07381491a7a18ec0e58d5914da493c912927b1a36058c07281b301a6016c9588d010e8e06644098cdd0e664af405d8d430af60acc6aa86591ab9039e69e863b0272035406986870cfe1b546a2922d0eb2039a31dcd6f0c7534de08280831a6e05f20a4c14906060d2c69e4741a4f6348c0828139039a058c07281b300b61b5c3a04d3d9a7a49ec6918105027207340b180e50366016c36b8d6d0e8301c438b88330e8234c26b6c03f1b1d353e06980c70daa07840f392749a7b364469dc39b1b1d34de36b874f10461d14698c1471a5712942b4414982c6039493d81b300b6052431d8d1b01064ac43a087471066204c39187331a5602ec69b8d310486356a69bd27b1a36020c07280c101a60b346a2924305b233741398d2d807234da695c0d501a61a1c33f86d524b235743acc5d70c9d18ee93d863b047a34b231dc1b30472058c072805b01064ac43a388130e661d6431d82351a5518ee31d8235047a35b269bc199013118ee02d816303664ac43a388130ed21d64399808301ca035406080d30daa079c15880bb044616f416c864f04e609846e1863b03963672695c1b301aa034c36a8d3303ce0ac405d822323c616f43278d7e829349ec37281ad1a9e34ac04186e524f606b402d8163036634ac958823504721d14411874f020a06540a4817f0a1634dc6bd81cb1ae534de069929d1a7a072c69a4d2ba4f6034c11c82351b3d05260b1927b0366016c36b8d3710261d1c9588149094a15a469384af1a5534de0b180e502721c7469d8d369b3f4a8468f4d3b8e661b9493d81ad01ca06cc06a80d3018e016c36b86d5007e34ec1f591f9015a367c6d0826d0856359415880ba9a7700f40698d3b04724b3269bc6e524f606b40d5805b00d201c411c82351a6d4b3694e8d769a6f034c69b929d05ee48b46b94d4f8dca49ec0d6819502c603940d9805b1a36020c08292b10e821d1441988230e2e1d3c0bf92cd1aa647e46a78d551a9a0e8401f8070a59b142c6ac81cb1a9549ee0e192cd1a96070c94292d5250249ec21b8d90a5030214040808719be359c8fc9280a4f74a140e1927b1ac54a062bd8d68a4f74a040b180e503864b5c96c92d50366016c93d80baa5b30aac6b952d7a5aa070c0d9805b01ca49ec05d82b31b3a1964967c57b1b2d49ee93d92810366016c39888230e8a4b3a96ac1c50386366293dd2cd0386352c0e1927b0606070c69a91d581a603348ea4d3f847e091469f52d387360e2a968c5bd0455477621d91dca59f156c0a44d6d9a7e4adc6b652cd83864b2e11e8d9aa503070c94052c984e60b626e1c2b103ce021436a87330eb2) (q (ReplayFast.packedGroup 6 0x39438080872596352c9428d63066217d468082c719ca06dc02d874d017533962188d908e9b016c39888230e8a34640a2472d80b61cb4398883310461f143a28ce51a221d346de4ce58742114239bc7371a2d338e6bb8d5f0bea35fa651cd5f0472350a1eac1730e0200f402d86d70daa0f5469192831a02022c0c9926d0062043c67b815f1946021415985f51b2a0fbc6c88427087a110c0728d971b320e840df91e099470c7415b8d628e6f17d468243d582e600f437286d7057a19640728d231b2e022c90581930046043c39b81732506348c36b808b007a064c0878cf702be49b402d8427088a111c6ca8d991b220d741ea47378e6e03623a6c4af1a9a33e239bc0f303610f561d084af00e20e241c7d2150e2d0c760b9803d0dae1b546918d630116481c0c9417381ca05ca0bacd4b1a021b5c343867f0daa176c6c885c5194505ce0b98175071e0f5467a831c87ab0e3c01e9262871f0f540bac17502e633946bc838f0e6e35d467a8d451afe1b5c343867f0dc61b542e285db19462f5411a874d049e17d412c8d77168247e4151474d9abe0b046994737871e05d40b98d79007a0b2422086d50c9e0d4c343867f0bae0c446b8438f82e635ca18ec2390e9905d6224874102e700f4165838f02ea35b418e817323ba34546d7431d9ada109c15c8437063a1cdc32c8cdc863b1b5c2b78dbc82eb06d41c782b9007a0d3c6c88d25071e0ae4672803d1b0e0d4c37e8303063a05d469d834d1a1e367c6838ce282eb361c1c7803d05720d4c18e83031a4a4a14672808300b605d41a68d0f1b3e338c21f84431ad236d41598da09b3f19fc34485530996367a687cd87071e00f415c8353063a34949428ce50106016c6888d050e6e0acc6878da1817636746c2872e9b3f020c36b86d5020a12bc64b863d24ad05d604186d70cfe1b5434484470882367c2658d691a2205d408284af192e096c92b4d879a4a0e3c15c928519ca020c01e805b1b0e19646cb4d9f888e11046de4d879a5602ec39788350f6e358c6cb8d010e6e36746ca4d259b0e349401e86d70af615bc6cc4d9d86ba34b20bac6d702e934966928d87871e00f415c834e9a4b361c2248d249b1706f46cc4d87888e35f62bd8d98871f00f4906838e9adb109c2158d071af934ee32c8d868e8f1a548ab438f99ca00f41c78d9701f61d1c2138d3a8e8f0e3c6cb80fb19ca00f43a38d99087e34ea3a3c38f1b2e03ec672803d037a1d1c69dc6591b22264e6808d4b0dae1a1c33f86d50b8a176c4c9899519462f5406c82b71ac60b5412c8b408e8f0e3c6cb8d4b0106016c21e84411b2a36440cd8d0106ba171405d873110461ea469d838a871f0e3c68a8d4b071e00f436b856f19ca020c22384431b2234046ca85c506ba1d1c6b68d898f4e361641a87b687d7023c1f5438f871e36426bec42d1b5d35ee16b80d89adb34b41e88d6307ea3424670438f8106016c21583a11ada1d640cd8d99037a02ec39888230f52156c1c4838f06ae0d746ac8da91b7135b61d0842b0106016c6cc8d4b037a35b4680819b0b8a02ec39888230f52156c1c74d6d88563394041805b088a36541ae8d6d0e8e170c6cd4d6d8f4e1ea441a88230f6e1cc41e880bb07ea0ac46b2cce11a12358a69bc0bb2452051a672cce50dae00f469b856e9ac302ec39687311066208c38b87a900e2001c1c44d5d81e634826acc6d70daa355604783ee9a6f3394223843f1a4b1b84371865e9a43019c15c80d88eb31a1c33f86d50eb1345636b803d084e15ba406c80d1076343642486f08eb30af43ac4d078dae15ba671cce31a0d342615b92bc99cb15646cc8ce51a0f341c6ac4ce58ab2338e5e682391af52f3601e920c8e9b4a246a44737811e1b5c36a843d01f61cdc1f747478852016c1ae83a107151d0637086e30cd11cde01380d882f7023436a82c304e200cc36b844507dd05d62ad8bcc82e735d432c8daa807b039401e40e78e6e02ea035cd130a16343a01ec06b039600f46c8406b81ce01ac93d81cd0dfa00f46c240e7807a071c6c8403da4f601ac942921f0366016c3a08d15007a34bc68e8d25056602ea01ec74100d64a1436b86d502e600f45eb80e70396358c6ce8d370bea3652073c6d702e61b5401e8bd71aaa1d0493d86870cfe07341a686390ba22f5201ec1731aaa06cc02d803d01ce072c6718d0a81cf355468a874124f601ac942921f0366016c0e6834d1a1a02ec1598747020a341201ecd551a2a1d040ba803d03961d1c073417382e6355468a874124f601ac942921f0366016c0bd874d0176357436b867f0daa1a2426581cd1a120d323a6cd5524f601ac942921f03661cbc41a874d02fe04146728d0a82f7355468a874124f601ac942921f0366016c0bd8d2101761d1c6aec1cb1a57358c1598d9c8e8f01ac942927b03660354063805b0dae1b540e6834d056634146b584af0a1634fc6b3874707de204c1ab87ab07120e6c6b24d2183661b5c39888230e8a34342a981cb195e34ac69f4d0d8e62208c3a28d5524f606cc02d81cd1a1a058c6b792b09a1b355468a806b01aa034c06680c70dae1b54689850b1a1e0fbc6908d0c9aab34543a0927b00d64a1490f81b300b604e40e38caf1ac6367415980bb0e5e20d43db8d371ac2365269bd27b00d64a1490f8d150366016c3a08d9d1ac60acc05d80d501a6) (ReplayFast.packedGroup 6 0x8b6033822c8457019c115422f80ce08ba138c08d04e109a6046826884d70234135426d811a09b25e6c08d22c509be046826e8a4f1b5c29346118daa1842294c6d70a5114ae36b852a8a4b1b5c292415380ca054a0acc06502b1056e032815a80fb018c03e40b1811202c2057c089015d055e032815682ab01940aa460f8daa183a309c6d50c25182e36a860a80f3018c03c418d811606320c5c08b0315064604581908a5b1b5c296406b879a01aa59dc6b123752b8e01e8cce95b700f46664abf807a3322536c03d198d265e01e8cc4932700f465f481d807a32f2409c03d19751f1601e8cb88f7b00f465a47bb807a32c23c3c03d196d1dd601e8cd08ed70b2467947658eaa077a3abc2f720fd1d4603292028e97167401a474590321dd23a0c24520c91cde11d908e8e5f18d4150456189f21acc36543fd84763f521fdc199032e3ad21f7c3ef208e42847e39085055a020c0f380eb03363c1413b819904c21dac3f587290132011487943efa08e428411c8e6881771d9c3b28823106a1d1439781470ac202ea1b0c56f0ae211e4295435f8c520a8a18ec7870ea101ae03b92ad00ee01ac1a540758ab62cea035c07500ee01ac8ed80f70d1647dc17d41e18f1e1ef203ac73100d70c0c03b82bb010e47a41a79261018e033406081cb00d601d403b82bb069e030406681e123ea0c72199c45908350c7603b82bb069e030418e82d883c30c0c0f0807705760d3c0e5803d19762f44199803d253a32e411b8cd0866700f465686e50dae1b540d68cb103322b6a0f0c06b00ee0aec1a781cb0182033406391e924c2021c0f08075a56e34248fd874104e6007403a803d196e2f4465c8cb1020a010c0cc80df013205fc391833190661d2a0f0c07705760d3c06091e924c2031c0f082d9019a47d418ec6e302f20a920f0c03d197632f415885f503c2334a035c07705760d3c0e580d5018247a4930831d0596021c36b86d51a0633fc6558a6d1a2601ac21982d904e60cc468283ef0562305c1308bd7067a1d9c3b5833306aa208c3f587930eae1eec41d822307ae2074352835f06c219f2198c07723d20aec1a781cb19fe01ac65582cb0dca1b5c68481ad19b206641988aa5152a2afc19e83fd07f645ca1f7c0870daa341439b82b10cb2193c68885bd01da47b411143318dca1b8c211407780ee00f466187c507de018c372807524b6030419847c5821e4a348e547a9820205740a247a5811607141ea47418daa4a3a398c03d19810fbe027808b0dca1b5c94843318362482a18ec05d00be340a0f0c08700be00f436a82bd0cb2332c1f7842901761cc44118757063a088c0f081e704e232f218ec03d19a2170c66340779a4601dc942921f063a36549258d7301d606d494283310daa0b1c6728d9100c20d7405d873110461ea43a084410c9e16f46cd838b0732363a380c1ef042d0c7603b928500ce1a1c33f86e30daa0ae418e8d951ac634042fa8d910ba2366c11585bf03de34d42da8d8f0b4a329218ec31d00ee0ae436a8659088e193c2de8d9519ca365c3808d911b3601841ae839f07161e9441987c508a20fcc6c747b781ee47d218ec077250a487c033803d0dae1b546c58cc31b2a358c6cc80f70866142c18e8d011a5617d44cb8d911b3a1edc41a872f0176037c8fa8ce08e9b02348b2407780ee1d346a5475980c6014403c474d9ae608ec6cd473f887e1992399c7330175066e026806324b501de03b8d2282f301448c64175809a463203bc08300ee06cc06a92310eb233740cd8d951a9634046c88d4f06ba05e4685810502ea17d46b18d65256e34d402180150dfe20d439780df017505d633f8d4b01aa1d646808d910b8a00f466186870bb61b9436a817517ba05dc571928d035505e66a580d50eb234046c885c50cfe1a1c2ed86e50dae04e4657850b02ea17d46b18d651a1206640d68ad880ef00f46618077011a1b5415b817904e10f5607d834d887e03620bcc0f7004a007403a4173a47a027203bc6870cfe1b5403b817307aa36546a58d631a0217d42ed8d9102ea17140bc8bdc82e7348c0b98d8a80ef358c03b83d50cfe00f434386d50bb6330c6ca8d4b1b22340403180f70b8a17d439f817480ef348c03b868b0cfe0cac36b86890eb205cc2658d951a9636446cc8d0b095e142c5c782210c96325203bcd63069a0f5403b867f0d0e176c39680f700ca1b546ca8d4b1b2234044c985c50bea1cfe5ee817715c648e403a43d59a6232b203bcd950cfe0d34343921f1ac61cb439f85db246210fc21380c507aa1b546a58d910e0234041ae85c5017617d4398817517ba208c0bb87a915c60e2c1c980768e7f36546cc850b02ea17d4680472d807a330a1a6c34d0eb11c060768d9687df00f40768cca87ab358c1588d4a869b111c18ec6591afa365a0c9c12510261cfa0b9c4470eb100f618e8173007a33f20b9c173011e00f436b86d50e5a064c01883ef01ae1d320b9c31d007a33f40b9870107aa0c743a682c10592338c1a68ca30bea08e46a9474d807a0d3c18e472d87aa05cc68f82391a350f565e6831d82e600f402d86d70daa348c941808b1a72064c072802f006203fc08783d51b2a0fbc1f68d9101ae109c222843d08860fc418e82711a56366404281bf0e5a02ea1eac1732506348c36b808b007a064c0878cf702be03fc011802f07aa)))) (q (q (ReplayFast.packedGroup 6 0x34ae0e481529a23189c308427da34a0d5205dc10b07de09f405d8e0b01ee34447b58d251f8534460db80f705760ac40f3808500be0b6413982610ece490491592bb1a223f4c0e592791e5a0d2418187a89a2310ec2168fd70cb23f4205dc0bb0ed3030490640bb81761da466ecdfb23d239723b4c2bb0562079c66e8d1105b102ee3b480ba99b3188c66c4d25a3de347e00d91788ed3079c15887689a3300648bc4d0f8b2216ca3b4c0910576210416c83fb04e609849628729013201040228f56817702ec0ba91e91df902ee15881e700be06d40cd8ec50576021416c827304c21d9c9158cab060621041fd80bb1a1e3c5a05dc7691b1a041405d817e9a2309cc130427d84fa3f1a023c05f0f52011c080873684fb042c1f7827d033239a41588bd102f2400a657c531103509fe15e82d884fb0fbc73481751e0909460cb8de282170fbc7d990211a0e38bc6888ee3033232bc1599067036a037401c8d511a3e1c5c38c83310e4a026404d827d04fe094429d817d030220dc32c810b0fc2417c2bd850c995f0fbc7d98d071c5e344477181b50332037401c805b0106346407d905f195e01c438b87190dde1c94225809a9a330fbc7d98d071c5e344477190470332037415d80391a3206d40cc82bb01ba00e402d80831a3e419c16c827301321c8c377843920b1348e32e865b0dd9347e038865920ca0edc82f4d198e321c9496480989a2f0acc91a4d1581f60b64689c0d708c134466838e2f07de411c15d8d11253a3f7a688c24320c9343e0e583489a17152c3764d0787de341c07b904705760b64685862f04060a92685c1791fbd342631782a49a0f05d41f74d058cba1bb2681c2bb03960f52680c1cb19d533fe2cb861099fb13d4238878099f30d641c44cad8c8e03621f7ccad07de425a3b5c1c700ca1daa67bc53f0dbd33ae164917a99b316443084ccf8e7a1c9a666c6230c2132b666683ef205241e466c8ef320520ac47e0819901be2f447f882f71de640a41588fc10332037c5e88ff100a2020c02f8f43008245e407c90b1215242b4201842b10692f4613d8cac8e6f333c09243fd807203745e843ef999a0fbc1fe8ceb0e6d33d6201809a99d733ac67a804504764472675c2ad03ce33ac67ac23b1e3133ae075819904ee2f421f7cfb307de4082666c19b199a40a466cccd91c99339617886928e0f051c8c2870699b308f48594ccd8336333481082391c8533360cd8cd91999338e07a81a7082e02c2670c049024933763b3834b24560c0c6554cd9847208ec7484cd383e6085a668c16702c63c7a667d2110e7133361f78fb2999712bc0a54cc98912049a663c147258e05fa3a0c4271ec210b42178f631eca072c3a04cc58606495a661c2f71c3133060289178997f438c2e190d2997b0d641c54cbb883202ca65cc629054132c622c8668907307d42d74741859203621f7c3ef10721d047174839907240da002c099000a098241cc0eb036a0aac0cd8ee304ee06646568fdf00a232c403d9179018203e482f88391e6e4afc7bb805d20aa41640228403085605ca41cc393033206d4081804102ba05a404c8f7720c21c8c1898159097a0cc482a906320b205fc1ac883899630aac075819b1dc609dc0cc8cad1fbe01440da808519624afc94691791eee030c07c805d20be32dc04c800504c2490495d842b20b132de08281b50e4e48ac0a28cb586060d22658c0eb1dc609dc0cc8f370206010404c87270e7a0492657c3b720c932b602181e517a302649518260908f0b241a848438df21b4a420c04f22f120fe41e87f30b050ca60aa86bb06450c861908685065102ee0df80ba907706f490448398106484a0b9c08102e518fe15a863e906b037c91f4833810e34b2415c433244d1cee081873a9047020495a481fa28644fa3d4c1b70f5120660db8d3e902f00f45e843b3876a0eca038c05b00e116b634b85ac8b5f1a5c2d7417d810605f204ec08101390986042826082ff020c0bf41838106060a1c6c06107190e2e030838a8133020404c43d3810e0f4a1c4c06107110e4603083908303020c0c0422380be088a0a5c05d0295051e02e8146828b01740a243d1810e0f4204dc0810135027e040809e89231a64248448f8d32123a246c69909190f5e04383d68d831a5436046c58d2a1b12245c699091516c634b85b08b531a5c2d445ab8d2e16aa40ac06523ed2016415881e8ff720ac40247dd90561f723bfc82b0efd1d7e415875e8feb20ac3fd47bf907620e23dac83b0f7d1dc641d87708e07208c381473d90461cf2377c8330ddd1bee41986fa8f3720cc3da47998f361e623c6c79b0f191dde3cd87768ec71e6c3b147f38fea1fca3f3c7f50fcd1f7e3fa87de8fab1fd43ea47c38fea1f0a3d9c7f50f65204640c8810900f206440347c190321f023fec8190ff91c2e423870a9017211c4054803908e200a3c7c78f102d1f2e3c787ca8f471e3c3d147eb8fd6205237fc8350dfd1e7e41a879e8dbf210c36f483d90821b7a41cc8390dbd20de41b86de904320fc36f481b907a1b7a33ec8210cf91c2e40d867c802b1c2c00a47078e0e0052381c70300291bfe37f80148df71bec00a4cab820a01746754ca380ce4a5a5eec54d23590f9e04783e6816b022405a40b3811202ca114c06704510fa604783e887db023c1f6460d8daa1832118c0670461) (ReplayFast.packedGroup 6 0x16aa850d0a103324284044808d032e3aa28b2c0c9018e023c1a980769a9f14e46a751639036450e4148d509a9f1a54271883d10361f546a7496f811e023430d861f12dd44fe1e7850ca23b1394884c467091942ce047808b0a8a42ca879c46509aa1232871c029003204da870c2f70351434e1e785fca16711cc29550b18dd606b2856c62f054542a641087fd0b514286044808d01163b1c0ce8f24a12f084c152507f8612418c3604845908a1bca7fdc33f1ff525be4b78cd912d541e634782fea04302240458f27a0423c9a832c6a320c9419e8ca884aa0cb0c248d090638e2620c282fc08f0116416623c852a8e231c4424650558052031c0a94805900a212a814cd9d0915349634a8d249e4f3c9c0ce8ecaa043065c0cc8eaea0230afc0fb822aa01f0ae46c450038c3618e43df88491fa93fee30d8259106e494419a41fd83fa07fc3494d8983de08aa1ebc43106ba0e446c483d69fe3017c0f186fa9fd7041469b4fdf848a40fa7ebc5790b023a527eac6a50de50a4615b82911fa707c41344fd1a2be1b027e0c06509853ece23891a69f5b16242d743fd87fa0e22185c1e100290c16182867506153e8e28583d082fb06ec082817c9f030aec1a84cc9809233227bbc08d058203627b5c6270c193d9608081051d45106620c862f01653d8e08c91c89a6f017469b4f61837605f496381469eaf166435c86929e9b10e42df838a9e97070408a815a9e8703cc0594f3fa29a454c37a4d798a9e35e2796c3f30b053c7e36e8f130ab61f3478dd1510de13c6611090309e2f2a441a28ba89e2b161c2d54f1388ca133c2464f0f90061fda762c4651d893bce3f9884e9d8b133c939848d1cbb1f444254e4d82ce39b2721c6f90d9938be34e86c29c3311e42934e0b821e062a6fdc67f0dd9378e6b6849a9b8711cc3c04dc188e6126a6dfc33d067136f637c8db98c461bb26dac62f0dd936ce3fa880e9b5f36742484dab8c5619a26c8c6f91b2136a637c86ec9b4303d40594d9f8d1e16e26cec7d5107936663158d978b661a043654d958a8a11cc24e4d058c2e34126c8c6d50dd9363e3e787f90b5219dc2454d8b8a7e0dd42064d878ac614526bfc62b0dd935f623984a09af7084c17f4d79815a06c26bbc2130b6935d635d84ca9ae71aec1924d7188e2127a6b7c821102217f26b6c68d0b6535a6405876e9acb16443054d638a8e0f842924d5f8b2616ca49ec7ef0b05224e44981db127914462ac85109aa71f943e8848c9aa31a748d04d4f9052123433991a09a9b04c42504d4b8b2a164c01a4d45901620da6a1c4490b0534ee23985249a730b546bd4cbb8a6632ea698c6510dd934b609982fe9a4b4a4c35f4d0789f646ea682c087010a32fa66ec829101d33463f28cc39052468265fc5890bf932ee233851297a3151c29547b78e4a1e9a3b3c05d095e20ac8c3814a8e97165c305465b807e0e6c1c583fd871e01c21fdcf1b0b8a3c3a1f7c04d01610a6e2b284790a49075e0e08115031505d631a8422817307040a9404781c60114201809c800b1c949208004806f0fbc02380370172390c0b3816320fe3cfc7c092bf2109042e32986ec817341fc07b92791e7e45e40ae801b1f0247bc8424037806e039401b83ef021600dc02383ef02ea075c06d927901be374402980b919c649e455f8d0483af0a6c03187b707f606a432c865b0c1e075c5554175806e0fbc3b3817501da3a3205dc3bf00f900de01b80bb0562079c02f8085008e0fbc1fe874b17a232ec08692bf038e054c87083030372434c21b87350eb632fc1114cbb82c608f47d14bd18396483256ac1cb0ae11d2e05d8d2d006d1d062cf874a8b4314242b443fd99a216848f483fc8b43059c7a543fd82ce3d32128c5a10d2500de05d804707de00dc14d8e5d1c160ac4734825107f91ca62a686ec87fb37440cc8bd119850a6e6f1815d19ba39a201bc0bb0562011c1f78037053649e4394429b81ee21040bc82b107fa05e407b80630f6e45e403e83fb035200641df87410536349468184c30cb2196c30784db15a91d0678a8bd1201d00de1f78047017649e415880370e5305e47968fad02ea3b440ce8bd0806f05e415881e700be00dc1fec19b07f60ff201bc17901ee018c04287b722f20fec00c803705360aec69282d9036a09cc1309241258a4aec39487410132057476243fd9dfa2f447fd429b9e0a2f4480140bb808e341c717816702c640dc79b8f77257e411a023c0bb008e0a6c0728e428537011c05d83ef01be05d477540478176039405d83ef008e042e705817501be3b42023c0bb02160fbc1fe8047053634e2655c47109350a6e0ba825185764a7470c82371d2102e614d8cba808f011c69880b904a11d9e06f80ed1e25094606f8efc81730aec0f380b9016e036c69282d904e609843b3876d24561e3c06f80ed1d8a3c4c65586590442190c78d40478336378c1288e5d057647a494e8dfb1c3235bc0234d39a4f234c606f8dd087fb02ec1f78e6902ea037c78240bb821602ec1fe823d211d1da617382f887fb0fbc05d8e4302160ff411b908e87fb05e47f540bb82160fbc05d8d311a720ac40f38d3b047a1da415d82d904e63c640cc83fc8ddf10b43774d3f85760b6269dc2bb046a08f494e90109a7308f47ea4d3580720eac20180711a674acc04d4d318176042c696c23d2211)) (q (ReplayFast.packedGroup 6 0x36c47d085d982c6455c44e44bb872621ec03283b907620e9c894850522323e5425d816325a61762894c0d1019a44a42b886b71be54c0e9819305076221ec0328f9502c622742f18890a60b21ec97880651f4221ec0b18891113a1c54947530390f6019c032839b074e3e6c82b8da702c6224444e85c522ad17a632a86ec8bb322742f4888a8bab176434085d4a6034c041d8839b21b54c0686483a721a14bfe1cd90cc999f067466752ed833a065c76752918d8a162430b9290a5af4bb41d583b725ae446a97ec47125f7152c25052f98c6e4bde34e86f0a5eb0f8430552f38266216a978c4ed09de2272977c5210add4bb696b80631d124bae1d48e74a5d318d40568424a5cf1c341c852d7873e0e8403192d8a44b153431d50e786ba0f427f5c1bb1fd53e962a286ec9ef7034406680630dae15bc5714dd79d2a37140cc8dd69d2b06740cb8dc6999f026c66781269c0318b431183e891e73e7c72d487b9c0223cc43d8e9509f23e947bd90e702ba489496b80631cb64b961cf8e62a5af018c17b92d725c33a2496cc3951cf94b5e0338063073e385c11b8e2ca44b018c6f5839f1bc13a5674a88f30892018c1e28fa49d2b033447980d10ae23a52873c06500c6380c1cf8df89ef701941db83a102c63e8243dce011ef61b2447992251d2a0344066856f0dae439c226919f10f53dee91286f91ef54896479844900c60f1443a52018c5616ca897c61f2449439e22692e0a1b314c4923413d86e6396209dc13d0276483a7cfc3a10756432274ac0631d2a44bc1db8e869ef723cc03186cd1ef6436474ac3a1073e3a72700ce9521ce38047cf50e79c02018c74a8e98a0b711942454fe18d6a0cb496b4e018b0223ca32dc3590cb523ce7008f7b11e637ce06880cd00ca15c46f9856e9f533ea426d84ef12a13ea643a84d711053e760328471098d3dee06880cd0d6615c2700c8f31ef63e747008f9f80ce41b411e91369ef723cc7ce8f9f1ef53e2e3cf837c9ef7380403280671f163dea7cfcf9d095623cc700806720b608f48974e0180ca018c74c8e0109563a1a7cec06511e6130c49481db11053a5606880cd00ca15c42b786b31be711e42634de99cc205946f948f39fc223cc74a8de88297088c900814a9d2b0344066856f0ae212ec72186c91d2a3e7c03281631f3a3e927cfc0631d2e3a0c73c83991f493a5636b80d1017e1184898919e9bd33f844798fa921ce1b240318ae31f3e3a546f491312277126437650e79f52018c57188f301a202fc873846122621be4685513181a202fc31684609f5323cc27f86b31c8623cc7f0806315c6034405f8023002e1b247cf8e951bd211848ce81369f3f058c0328fa91f3e0e9c7d24de980ca018c6f48e0091e73f8427c88f3065a44c26f4c15d1bd144c606680d10ae2033c1a8913100c639ba898d13100ca058c7c5c23d1f5123ce7f080cd01a213e42b8913125ca4b8c479822125b123ce06680d10ae201944798f8b130d44c6033806500c638d40b18f7aa0e744c4838905b0b7e41ca898d13b225e1704898513b8b86171489d52e38d62390a7f0d2e325ca219426680d1019e03341a890c3235615c442784f70fe63f8443f52e5819e03340338065069e0c82971c4cd0d924b8c1968864a5c7033c066806306060d448d5872d109e1fcc2c1852f0a761bb4970c62d10f54b7e8d592dd86aa4b6e3cc88509ca708cc72952d983b623a27d2c87503b6246a7cecf9d074e3e927f0c5390b053d1e2a486ec9bb73d1c6ed823d1e61386e7f0823d1c35489e3198213244d4b5e033806505ce0c9a96ac2351d2d4b4e03392d18b1e175a967d179003a08a2003c71d0f560e841c4800700e14b3630386090ba14b2e346869104014b261ac839707114ac602692b0a58f0314061864e8a3f147c8e452c5a38a08a20c1c50b03054afe0dd810502954af602e81bf0e694ade1b286928ccf0ac411146638cc61b9c33352b58346382a959c54707b20a6a663c1bb020a065c0ae8cc6a56303c403c476d84c21db43c786428c071114301836507d14a8e41088110bed4a860b78336a52f01940aa802901b14a4e033822b00560362948c8270ff216a2947c69f0d7d4a2623892838d761a4a93dc04f00f549de2c485a8901b20342fb527586e6363a243c677090e16ba762c5391d8949b637581ad0356014c059526187c2108a92dc58f0b651f0e2ef85870c3a16a420487c30ffd496635d84c0a49f0bac09682fea49b14c42ac850ca49718d405682a2a493187c1a18209059e0a3a67fc08f011a33fa91fce27206648f61cd9034a47320043b18246a46f18e42e452318d2a13b429e8cc2a45b023c0468681199948a629c86991ff5489e2da868f05f1489610485b0a443023c04585490a51484e1ae920e9f1705047c5520b805608a2904c0cb018e023c04586830ae214b288ec69105f536766ce911ca40f032406383529ff70b747fd52038faa122a33ec7d50cf947e62a7842092df18844b751f78c6e1bca8fac7bf23c7209c36251e18dbe1e3493448e1811e023430e861911c233644715097811202343199096a3bb0224045854d026606ba8edc6b7098d475683b82811dcd346605e8d18a35b17942f5899ea34f3c2413d900a9987330c40d51a584f609d477851958196031c047808b20be15c4294517b9dae09dc7f751678b12) (q (ReplayFast.packedGroup 6 0x3346ca856e9bbf00f47ce805902c212ac03288830986154c43d84ed1139373e34186910655338606880bf08c132de2578882916b06fc42ac4af028d1ea67eb83ab0762449a0ecc0cf017e0b6202cd2d700b2076489383b122291c0e2a3842086d31c9404c405983b200f40b3803b0726034406680bf004611841f88ce11bbe373c2a5854f0a8e06349768855116a32dc1d8836900b21c9c6678f1080b300ec03280591f4248ac08087a904361c0a65bc0cf019a01947868f951f9e333c65b90f09bbf034405f839308c2105c6e7c06314da348c11e8239215d33860ec806720a60ec482e41d980c601946fc803d03b206dc080815d028e1d0c1c98ce125ae3a0a670c06301a202fc2308ce11b9e012473a4dcf87e21c9403180651bf204040338e2d00b2333c6e78e75082237847408e4106b6377a6f0c0bf002e02bc03380631c5a37841498e170466392a667c19d199d378605f8017052a02ba670d1fd00c601946fc815d020206546708e749bbf02140f386fe999f037c04d48c18d760caa442c3f90135215e02080df199d12ee2d9839d8d1a12820ecc03d094a018c1c98fa91d0a141443d81d90af63a0a0ecc4a500c63ea4742850510f613fc0328df9023e034405f84610a9605742aa8d7d110900f61c980d1017e018c25d839d007a41a4230913103b237840318e8900ce38b446086551d16170442b48c180c629b4864485780ce23020ecc3932262034405f846100ce0194031881703b2377c7158df71cfa12bc2e1823b1c92197432c91290baa4c3c4c384f7261507661c98817086e034405f84612262019c032806306b20e646f58e03095e06fc71b81d90caa43220ecc06700c617549878059056a17144488857072248cc0ec9234a0d300f47cdc06320263e6c73a50139ebe39f41ca8e969f373a0c1d48e889ecf019c35b85d69bfb01940318df7072a37f27afc39f2625205e2a980d1019a0194031802700461a2433f86d70f7a35648e584cb095e205c4bf4f5b9bee0e64701403d80ce3d9c7cd83b120ba3d6c1c990131f360ec47b3839d26023d7c06880bf08c200f40328fa102c641a436490c9a27644a2834c50710da40360ea92f29eb73e6c1d58f6721aa3d6c17b82352019404e7cd83b107563d9c1c99131224d0276140809c9faf44541db911a9f373d9c0339053047a446a7bdc62b24b53d9e7b383a7073601940b18f9a9ecf0e6c1d083a7223e019c82b8239215619642ea8f7b22453d760328f9a9d27019472cc68d0d02132a6f2c55911091c2e34886850995178e2f18e5b075e43222f1c3a5072e39621dac6a123410e7625d85531f820e4c1ce8fa900c6379c7ae839b1eb10e7638586e50dd60e4c1ce80d1017e11843749304873b12ec6f285e3073a3f5c7b383af076a44521cec0631d260e941ce83971cf13a4e0338e93074241a417b823520253d9e2bd91248e1712ec38590e50aa63f047b3806707720e9c88bd0b7047241ba872c4bb0aa63f041c98fa91f3b018c1d6ce851d360e6473d43a387460eb473a4f6787263ea22f1c5e31ece3d741da8f5a9ecf0e941d08f668bc7018c2f18de09bcb3e746f283a5074243926f2d0d7076a4352385c0630e1637940f5918b1d1137960319121231644ac1ce8e968e17379469143b98e16445c1dc911a8e170ebc38545d987360e9c2ec5121874a4482749c0630af63a4a7ebc55300c63f5c742512b80c6462c74d512187420e9c89a51198e2a477a7cec0631cb639841ce8e5e9ef717144484f1b9d120e5c73e4e8d80c6264c6f2c0d100ce018c0138d591ba701ac55f4da79d1a0fe46e9498b8a66442247bc6bf1e362092385c3b1225507ae0f583b5076e44aa0f5d1250772449a0f4c1eb03d21c2a2f1cde7073a379225dc06325ae12ec43d88f70bc637944c58de6934f1eac9199185246a00240a3498b8726034405f846112f7141c97e85048bd311c425045e391ee3dec43d84bb25ae0e4c033806322323a0c74291310a0e12642f185e91183175444881db1275178e03183931d0a141c03181331182178c74448f790f612ec06880cd00ce019403184cd09da138426b8da712f6262c4d384c31f3a15bc35d8d9511ee44641108e2ca23321ec978912109764b5c43d915722324c2c98685c525cd4c2e31b80670b7e17542f789a6a2330e4c43d80632616141c24c930f26224462989c3991cf14c467bd91310bd14c3e74f83991cfd4c36033806305ee383a973c2b5087218dc43d84bb0726019c032806300b2380c74d85d5036e141444888571cfa12940ec835925cd455e25d806322ae398a985c06305ee3872983c5890c2e16aa8abc06309760e6472c51218976019c031912122ae19647298399046e4c1a984c58f0b694c1e03380631c55455e1c991212262034405f846122ae19747bd86ed260b152c89453038d1a1a04263515780ce17541c9887b00c6455c9819305134e179c729ce531c6d4c16033806309da3a6c11b8e32a607019c43d80cf019a0194282832f0d760b9c969c34f0655455e03380631c4e08cc72251298046005c8b68136918323040ea8946a243018c96b91199cf20e6474b4835810620d26d8c5870b5112ee25d93029b4f13b427084d7131625ec35b8f9c8bb30e9489044bb8976019c2ea863710f601946d8839b1f36369c2ec4db190f6019c2ea863700ca) (ReplayFast.packedGroup 6 0x2b76298853d15b94e362a5938b815210929c4c44d0b054e1e30d8b3ea70b14c455251638d2a458a9c1c6b70d254e0630b861b14dd4d8e30b9362a6ff111433151b18afa4534412857723614df629d853d15814dee2a2847300ae12829bcc2cf22e547ce31c934923e63f529a5c62b26954dde2988b84966714c45994ac98a6214f4564530da61a13027e8c6171fa249da890c617269217748905375a69247cc9b653738c3e1efa901d27724061ffa8e3c54f238d4c8e99186be8f5b1fac3d6534f8de24d3c2c153718c3a0dd4814536f8fea1e529b6c6390d4a1bc29b5c46720514da61ba8d8ea6cf08248b0536588b22afa9b1c61b16254d86222865e8bb303dc2ec5335a66a1ffa9afc5d50b36328a9aec55b0de14d6e29f8820a69b0b64331526f8b0e1a7c93752c38c6e4d328d2d2c30cd11f7e3f987df0faa1a9c8d253598ab6491a8d2c4650ab646929abc6b9064d4d5627f86caa6a71acc8dd50298d3240a29a8c4590cbd4d3e22486370cbd02d602a80b4a69b0b2c33152b786c64ada9a5c6f90cbd2cae30b8b2aa693162c31c85f6a68f03ec16c53458fea34d2639cc730c3e18745974c73968e18846394b2b8c36186459553438a7214f429d8abca6830154058533f97de150c550533d85960a8299dc6190c2e31d299cc0f501614cde8af86c4a66b1f5424853339b1e478a998c43d088a1992997c43d07d14cb61ba905aa6571adc2e853298b12185c993c1f50b554c961648664a547162430b92a2a647209c3f19144a6431adc2ed531f8d4e158c923531d9de6160a98dcd55087a10927ebcfd7154d4c660ea89c0a62f156c64953158a9635324afc01712bd246e00b891aa62700bc018827101ae3552974c0d301aa4ba2988c2c124a524f63f1893ca61f116c06c530d8d1a1742985c47b006932fe30b8cbea60b1aa4379530186ca355297ec6b309814bce3ea87fea5e30d942d952ef83fe07c42da52e984e200cc6aa4cd18d3a138c66891eea25344a442552e78d1a1a04260418d838204540c65199a28a466406852d7904e1b026a9d1ef08ce138c6a952cf8b1e487a947c2330b91498635984f90981487e35885d09ebf13947af520989b213b461951ef88ce49328d2c48b09660e542c1518b88fa1a4a1d9c507098107ae0f583b29e7f30f46478f3f18fd45ee23e814f1ae945be2ac9118a2af45e41e2513b89c6124289ac715234144c62c586390bfd44b6408884d0de544ae22c83c4a25320a48ef51258f7e209c8ef512199ba4a3a864c69d22c13f5e0e98a0e915b005c4564f138d2e3c4a7e7c4e1099e2f8a7d6c1f7057e09c27b0c4e109c6133c6234f5f89c2133c50d4f5b89b228d279fc63922593c7e93f86f29e27185c2c48d6e9d1b1aa479f400781d2001a6efd1a522f51f0e1b887c29b0f1a9c78f4767837e1d9a69ac6171fad34be2248fce99d70224675409d808602722ecc2b9259d0ee61d38f5e837b17641dc4183837a060a694c54724c1106607a841899eb038c67a4d27820a3d8268ec46b1b0d14462988510996318b46584d1b81c634d2419c435106520ae030882a8e77059c39d48238072208a0fcc1f92191333e2148f5a998b07146ef4ae38082333a55fc54f25d1211e3599208902f185c7d6417b8396211a068c5391e2502e608a80b8804f020c0438d291a4e021468e92851a3605ec69786870cfe4482012c0250daa033c1388023019a472c90f806500c61ef43c3810514da009c36b80d11aaa2afc2188e8d00ce204c156881715c615cc25281bb00ee03ac66283529acb1a548b74ce38c4a359228fc1c50a3d238631088e0979b014c6714415857e2f3214bc601082a0a5c89280b3003a007c13580d707d1449606180c504d600cc1f45123888e0b0c06c51218b8a176c449511b83de08a288ac4f509350a2e3b8828aa1cb1784104861f1e29358615c822e80033584000800d07f94326187822ca15f07bc11650ab8d1e175a834c5910c4a16d282ec691064d0e361ac838ca0af111c829c1cb0add199e0f386669e2f3c5c19e83411541404e19e834115453f5e1ba8fac9f9f0e843d44fa98d72163c2e841eb83d6462a1d9c1eb1d2e0ecc74d41eba24207aa28fc11b0a3d33ae03180f119d53e861df92b087df03c41f74f9d83e2085a7cbc4730a4d382e0e28e0a9ebb166c01a48f78d3a23da7adc35b07e60f4274ac11b0a4647226fec04b075216941bf4ddf88864bba65bc11523dd2246313859d07be182a445c62f05b105ce15c822a827f0d642158403008a011c0b98727027e48cc1c440bf8c3a16a202cc61d22c1005e00b8059017e0e6c1d38f5c90a7153c0d840bf802e016403180651eb500f60328dfd07360e847cb401780b2005c1cd83a1074e447c01e801702be214c02c83a70736377c080811f0726034405f8067196e118425292fd0a0e21ec82b81bf086e039411c8d3721560ad432c9122802f00f40ae8ddf00b200f41c98cb7002e141c43d888b0aa63a4a00bc11f019a02fc0318023002e11c4250854d0a96151442d818d01623a52445c39300c613dc8098f6710fe44c444885b311160dcc2ef8e7c996f32dc2824f9588c6122a788c53308ce122a65bccb710f53c36378915323411c3e38786c49c9719142ea4e418a42063270bc1b701d634da6fbc39b223d377e02c85d91bbd378603284c301a2))))) (q (q (q (ReplayFast.packedGroup 6 0x52de0d582f70a0e4302a5ac62b042616eaa59c54909020624a5993d70a5552ce2a4946b0a4e0fa40c49182a963061c29354afa6620faaa56c5e51645524633494910cc144362b48f5fa21a50647af8f50a94b45c4a4a94a4a95706140d554a98d72523c34954a78c56084c98454a582520bea801d4a5294e354480154a7a94a209c41887710f320a3c30d835517d54ef627193bca94b0cfc1a18ba4a007316c61e8c590a721a648014287859e0a1a5dbc4ed176d045e19381170d252d362f78b4ca9472c240ed89caa9431aec8c5549f831206aaa4ecb27169b179c5a6549b8c22192413454998b6a1a3c2c9859505fe525e0948034a92b0ba41758034a91f0bb4a4744bf897e12e4349549388f251aa273c4e7276952462208460a91f0bbc01a548d887e1182a45c64f0cc552268538e710472413a815ce03095e3a22728ce512056091471a4e51847608f47285487858e08aaa42c4e309e228628aac69d22a93c3634e8f0ca907160485f53ff8ab632629dfc55328d54ed69df93ff2769520619e92dea8af0cf437a927f06712da65b4863916cd1f4e30c87d289e7515c279509b9cc6426c11c903ea8ff1aec23e82ef0d2551f62a6914b006a04ac24e545fa786517aa3dc5532251230682b856f0ad20724460547986020bfc173832ea8ef02b48fc4f1f867a3c7c19c5475a76e2fb42708c06a76f138c9db545fa8e2517a7afcf8f02be39b2619cf5f186500060308000a8e705446ba54718ab23062a37c77f1095044608881130d25516ea2d9023047a39120bac54f02e951b68e481a8a8d715242924d778b2218a46bb5469928e519e2f2893aa8cb50746d4854907cd518e16e94618442463aa2fcbfb1832301c8d18bec927b156449e545d8902149aa2dc23b048a389a894d12925ed51667e78bfd17c2137450444f389e6301aa2bd45709a6515c2758a0aa8af2ff426f8a0889e7304426a8a1489cf13cc27384eb139513ce58e84f3139d51562718c3b09e628f2a29c37328254fa6233853327d134ae2638d2b0981233e00b88cea8a3093c1e685fca89f16242fb515f8d3a457aa26c5330a7e2df2a25c6b90ba551161ba9444a7d34fa441b54498d4e49f43785447865e0be2a22c373186151061b99440a8870dc4a20c5ed225d30a61ba8373185150fe2a6849ca87b162c2fc543b89b213c4521543989b231f2336c5590d5246ac42492470fc619b48ac54378d6e1a4c7aec5991eb90cce3168332a71f4e3c01a527da4fa12d2a1ac67b0a1d4abe9e892aea2bf185c104915ea6cf162430b9366a8671f3c9a751358d3a44d299bd3370b55450e939914310954f7e1a193dea863185c8af542f89b213c4520455588d615529b3c5eb26cd50b63168424a8571dc43c9542986ea4cd469a542788f63d5aa12c55914a14bce9798f10a7331e6c39147118e221b128afc5eb22bd4d1634b9344a2cf187c30b8b36a2bf1afc8af91668aab1abc0a085552731508e9798d34a7334e642875421865a390a3d9c7b30ffd507e35984f92375474e37c86b523a550762a79416a83713e43684f8582be3e12599c539166501d62ac8074a83315642ad8a40a74715649d1512da25a5052a0bc62d1b5150562c485f8a82707d493b54118a7214c46404c358a7214c461a540f844217229ccd39909694c3e22292b71aa9114e229930ea81b13dc59d5345a68a206a639c7ff0f660ef2595cb2b18e5502e1048b10a8131f843fb54078cd250160bc83c4a6531a5c994520386ea480aa01c11f099a12329f3c2c7258930ce9f38c3309b62862a00c0c50ae145568aa91a0a7ff13bc61e53fd81aa11829fdc47b22e14fe60ed89d2a7ef111c2b5534f8fde21249a7493d8a6224f29fac44307d54fce23d8692a7e310f41f553ef879a106a9f6d1fd0f4d4fae19691c0a7d31f8428753e789ae13bc51a53e5825e085417f53e38d9a1b4c35984fea3470dbc22684e123463c423f2c7e50fa23c429a7c6a70ab64d3a9f0c6a518854f7e16792dea7bb07bc2eb53db8f7e34329ecc7bf10921bda9ebc44307d14f5622485530b054f4e2c7932aa7a305bc0d553cf858e08a29e6c6fb0f3a0dfa9e5c62b26114f2631585baa78f076c51353c38a724f0a49ec93d24991f4e23383cf09c20dbc226848b08121f043e947f18fe246829e2d3c50c42186459b53c598c6186c59453c38a7614c462e4c258a763092668c3cf19a14f062a9936ca50f119c94353bd8bca4ef29dfc4e527694ef62f78c38a7771a8c34f8b88a7730b3c1aa53b789da2f82429c11f10a54ed651284e1147d3cfe27e8f3f19214ece21f83d987b2106a904c4430ae121d600b88749ec33d8490493b2a27714e489d4c878a62321a9d8c53127614ece63f84d718794ec695785551279330e34a8cc28c77153431585b30d1a18ea59ec9db09b62cf29d7ca5109b632629d6c4f109b213b450d53ab818a15aa9d4c53b0a6228aa98dd31b08454e9e8c193a5818e15ba8a2c555127a45125a7cb4f0c32186c5984b4f969e188463d53a38ab630229d0c62b1b514b7696e86f2a73f18c492d539d8ab6136447b451382de144a9cdd23b0789321629c853119094bf623892fca7331f743f2539780a602ba9cac6370cc12b86570861f14e54aae16792aaa62f156498b52fd89ee4bf29c9c6f90c9a17549c8c2b90cc14e3e35c859b0d25) (ReplayFast.packedGroup 6 0x5fca6b8070a59310dc964434d81f2018c0e5834caa2f10c41ae8388999706fc66555158b2218327cbc5451f2d3dbe0b18f6eaa2714ec30e8cc2a0cf1a9c8339272aa23251c43d86b32a1f156c49452a185ba4a82a86c53b0f7d11b6080846d0969542e1e6860a82130424080848caa13161c02c44b388ca12caa83c6371e191c6e07281df0e3601c24bfc55b0ab225faa82c55b110525462ad895083eb07d405f5503a06a12bc81e550180ce01943478681064d53fe27c8fc0a9fb0b7418354fb8c2e1fe48f88f15282a080c12782a0a9f31a4c24a82fea9ef1f3c82d54f588920f12a79c62f0cae0a9aa61c1fd04e10ff60ae83fca8bb1524a6150998c4642620bac0ad02e9513e30b944ea82b185ca0a43338a960cca564c539159132c637c8cb0a4ef185c93b53018c6216e2675c1cb19d50276070809c9a53189c69452238a925172106c633041937062a28dc0827f017409f413b80ba04ea4d3c05d244520ee041883a883f01744d3441d883e1bac20e43fd836e4c02003c3ab007e01c2001c163000e0e848c288190022000c1fe53738d2e4dcaa78c5831de61bd2a77c16f026606aaa76c535103553ae0278078a34b469432f54e98e2a1b12a73c5592355539604580890359538e044808f08455386045808f0a550eb60de83aca9bf053c19354a1a91e5282a6ec08b011206a2a6dc64b2655536607880b2a6d714cc9b554d7a43a1c62a2ac54928a9173e2e78692a9ab072c1a74c258a723092977c43d08c109d635c85d68147028c13a821325dd534e8f381c30359531e1f68076841b165410685b4a98b3eb42e994a58c8a193413853ff8ab24ffaa2ad05f296600d2977c62b054a16d4977859126fd4fce35d93f2a77b405c74d823520dd4dfe15282a705aa09c283dc21529491f963f291ee84eb3dec13a4d15836206b4094907a89cf0b9c7ab4275a6fe09d49da82751a2a028ca3a93bd23be209c3c284e723be209c3c2862b0b222edc3a38637035a18340b794d289cf06b40b784e728aa2edc12c8dbea95b1924a60866494d7096414449938bca2fa23ddc99314d61eeaa2fc6210a7e4de28a2c531228909d613a937f9a2a04cc05181b0a31711d425050998c8a18327f6c6750de935b6310861b17f1257e35b918a8fa70d2c8604275a97209d44af8d15014618ac3e98423084a10f4a6247d3a97209d44af8d15014618ac2d985bb1ada164c2ca82151fda1f4ca61852b20f7022c01a47d3919e517c0ed87d2969b10542ea48d1842a41a2467c5390a76319213ac0a30a0e531ca5c8275119e0bdc93d90ed2132091473048cf814634540d842758c564c242da868f0b2616549f2850705fe09d4094927b119e2d3401a8e9b10c601bc4684ff39bbe41dc77382811fd13fb61f683e92986460a77ac6631ddb18dc8aa427584ea16d25a6cb4d29593b6622a937e84eb1654137827520f63bd413d8ff284eb3b6413a82811dd93b6676c82771fd9534e1278dbea9a314e458654cf887e15c2a64c5390a762fbaa63cd15014618aca5c91fb03b2531c69e81ad299635b40ec8d510d3a20948a894c900624724a3594cd8aa61bd2a64d4c90b75532e05e80c905b153268b881290361531e31594c59abe023c6aa94c322e216eaa61c129031206baa2ec18928b909b615b826ca50711e494151fb81ae47eaa60c2b7057a1832a5ec2b704d134567bd862b0dd2153c68a94b9292152de283832f21814ff606093fca9235244a55d2c70cc152760e08154a8db424477b82811ff14fee175946c9a2b153ca5c8d150dd218ac7bd827f0cbd4fa68e78d3e84ff4b1c13f53ab8c5616d28fdc0c505b129ae8fd8a6b04ee20729a6c72519eb011467a4f2183e209ba3e9ca5d14a228fc51287d3146537fe0e191c8976f138c5db4de79bfe379c0b18f20a60304040a3525989c627da6ffc15d02ce37fa160c2c104e14816019802f0dae472490280d52413356403b51fd86c60f9a051c0a30a9a04cc25084a3237b11c42825117864e0c8c0e38154a16b42d474c428786860a1a85ad4a127f5400e31b87469ec30d0c9dc4f3f824a47f43e34c9d81824eaa64cc2c504550ece904852a814742d431580a3076613347b085bb08f21524044862b0b661a042608df319310ecea5c80a3216a52d47bd862b0b761524044809104060ecc64cd17109fb04a4a4f43b3a006246a194c2c90c9d028e85a94b51ef618aca5c93c92982153c05185b30d0e1a3c98086ed0cba195422a8329099a3d84a5e83b286531a3c34692b1011213f41a591bd0a0e496464c891b22e204a417d91ff27460ca264cd1bd0696141c92c820325620224048900322e204a417d91ff035605bc7af91171e7e1a64a4e8343298649cc64c8c9d0ab2186c9f451178d3a354441291510dea076ca0c4f5fa22e3a6a27ed2b101123d7c48d9171025252ac2b783b309fa443c85282451cd93d7e10192b1011202448019171025252dc08a81850ade0ecc27e8f5ea007233c00b82cf20054c06340868708364c0498780d72699530e428879927713fae2578feaa9834f2402a94b9296a3dec6d080b301e652fe963866287671a0434683b2a37b072c8de54bda60607242b754bb8d2a47d2a5cc62b1a1d526e2c8862b19c618440f8949aa16b18ac6af506d867a49a274cc2e725050ca674c90b5047241b2190c3290641)) (q (ReplayFast.packedGroup 6 0x20ac70e891920aa0d2480f8fb11dc2411c7ba904504ba096c06e803903760414218921290b3096448c482b905603844d58005048a032405e808d0306246442c82d911ca096483b48599296246419e80e11356090c06480bd011200ac045885911164dfc84b90e11346185c8e094e5026614bc2a7897d268a25c242cc089011a42b2415c8c303aa252a070c08d19b2268c2f09099135102562e18e8a800b001404a80e11a32425c66c808d23a626ac48c88e504b238ec167894a812b0254070d4cb212e001204fd2ed1e550256903800519b2023c044807f011a022c68c882b10b226ac82a89191cce381c71e8dcb1cd2391c6fa825b04b20974070843106ba06ec082809f0e66483c1e78d8d012a05fa415c00519b2032c06486130c9e1be431586608c270324315858f0d62175c88d930886c322f42f388ae82771a1485540378112022c0d490211175001668c8005027600dc8e989a8806f04ec44a85c30192031c015834f045638a2002c13b112a23c42e189a9000a00dc4d280c9018e0d4c1b040378b8623d4354899f0d2e023c046860f0c26185437386eb0c4e1a34a70896d1056265448985630a6a24fc19e9246800b23d4064802b0462018406580c7011e022403f808d011618dc32785f1006e10c41a9893f12264c1419e8dcb1c0e38f44288199036a037c158879925764ee400248f1819200ac11880c706a638a2415c5c3011e02344c4856112ba0e6471f8e771cfe0ac4218835d0bea55121ebc08f011a33321b0c0c9019602342f8864f06c238f42fa8e7286c3023c734413b8276060e06480c7069d04ee44a88f1131a415409d414781964e9209dc5bd011e022403f808d0116372c7348e071c7a04ec6fa80931cdd04ee0478e690112372c065802d2412031c05e808b06c215bc2b886e90a8e15842308e6b07720fd44a64093837604141ae8431095e142c3b3882b07ae1e9c3d5921d1b0a46140c1817f07a2051c12d825d0126025409d498d8d625082478c8a103b6252a44ac895131a1ac4721832d0192031c1a48e66912b225453685e11bf20324015822b1c5a088419688f094db17844d1498d934629b406580c7011e022c4c683610ade151c859897112fa0dd473a498d811638240478e871d02156c4ce898d1cb711e42964df99c86032c064802b245a1ad432782311d1617047164895935237e4742899f0bda2574a0f898909b622526fcc99f018e00a42f6895d283e05544c488951cb637e40a086c7284223d2ad7c4632ae556b631885b2ab5718bc6d455a98a960e7498055a78c32150c3df55578a7a14e45484bd1806211fc5e895570a49569629e8aa095a314e456855a38a7a14e456555a18a6214f454a53858a7a4e1266cc08d011e3362079c2a501e602c2acfc3470a7a1efa91dc37524ed0a4e149923aab3b34842e9559b8e2620221c7c38f2a2d03a690a879c800f03a400354138c2e504aaccc4f11475565e35c832aab2b1aa41a08844ab2718a42cb860ca81f1ab4a075591aa723584330558f867a45241aa824f2679028605082a6ab1b0cf48b9558b84124c1a705cbd11c161492535c33f14d556261a18354ab0f00cc11454a185d20be2831c6330b6940b6a5080349feb1a8c2f28fe520c6477a7f2c22129f9394e7f28e531c413f967f28239046a3fd27f2cfe5047e40b2ac2c05b00ba01846fc558385720c54117953b0d6e12e4962558188e654f27d2c6d71f494bde2ac92f6a4fb1a9c93e86f4aaff119435392730ab6133c93e52418a9a4902a6cc04d29b155f602a8da0aaf70b7419a446b88d644fa84cc597213155e631885baaaef10440298da0aaeb043c0898526aae71534250511588e24452ab8c6450e9555be85e85c3206155b61ee83669f7f02140418fbeaad712ac1fe5569858609c23c1c7832291482e2a584a29f130dc405f4f6f8d3215043df4ecd832e06747664f2b9e563aca794c1991e513cae0cc8f2a9c3b482c06c4de99bd205b40b18f889bdb37b40b68f6e9bdb38740b28dec862f08bc11583172389559e01c80431c4155960828146aac704140bf556183fa09a2740ce870a163a02169c2ab05a5557e01c8070aabb12ac50d555b879a1492aacc09713b5555e0e2818aaaab02140418ec6aaa7100c5718dfd0f471e8c39540bb81f202eaaa8c6330b6545d64df81db15512ad62ac8ab4857f07248ba41f783ee0afc114554f821a4a340a9549da23601440619178822b0454a4e554d9912138c653554b8ab65526aa481db03aa26e2aa4ca0b2a8f074c55155458b7e0e443d6c7ad0c85550e21d842f0b0554563129514aa831b9c150553f8c5e0a82a9ec3e117a154ee0868156aa730b1c117553788521142a0dc6b32835450e26c9142824715040918490aa6b45449395533961654c60ed89ccaa5f16642eb471188ca134c388552d82664702a95c0b9099554a634f86390de1549e34685270a560d949eb4805900a1bd2a92c6d70a9236a2a91c44307cd54860998d94aa3f13c427189ceaa3b2ce427289daaa37152c21253318b2e174a920d14b0935182e99886470c152136403884ca3eb0f94292519f86821efa654c6d7233d31ee34a8543068a47d212fc5c50b82436a0f0cca90c3a31ea04fc35d0862018404381bb01ce4aec0f092410e4a0f4412f8177013d54668e2822ca9af00ec081819701ca) (q (ReplayFast.packedGroup 6 0x188c37c80050d96134c28bcfa522f9134e37c86d50c461bb400286cb0d661ad434d86810d0a1ea432f86370cd20b2c2a9917d2a4a151c28b8611052241a42698f1705fe047c3238d8717c5191e1a2833d1519134e68687cf184a191c37888b909a62142323cbe11f9e191a45ccb5325be2e92002c6230df200142b48fa509fd228e35393e08faf187458d464797c62f7c5f3932d17c100163118d0f099a1ea437c865f0c8a18dc33482cb0aa613dc00286470daa1f5c31186f90cbe191431b86d5186a228c5108a1d0d4a119c37888490f9e1f8c2469159032e50744d948a38c461b5437c81d303b645b454e47d79432074ca0e8ab08c8f191c45e8a188c8f4f0c32388a306ea1f5c50b48a3989230ac62886a50de2212442787e30fe63cb48f747d786ea076c5ef4647914622e43eb86f0800b13dc3118d0f099a1ea437c865f0c8a18dc2a986bd23263094323800512ba253c4ac894d0d4a0dd430e86f11b1e2122323c7a909ee464c2b386230df219a4359865f0c8e0b2c2a9803d1a72508431b9525119223340ed88be919b0d0c1a28a64919330945f08b0917be2d6c5d28a9d0d321884aca48bf940a4b7c4f048bd83b62f823ebc6a51872312c78887d717d2134c5de48b990921f3c78881db17c9228e5108a19143a1a94378888f9cba3c423d4c7a911460ee4447911f07363a5a447c3a125b11ea644788a30f523a22459c4f70ae1228e31186f9112a19a2447c6230df219a4447889581ee01f2447c7a911174bac74148818c46364201ec62310f6222c35886b3110225446708d0f1f361ea444784af0079223e4c38965089a26141b885df223d222e43d855300ca005c4a88559099611e44aa488190f6154c34186b31ac625fa43ec47127051d5e34a917289a71e6494c427988ca134c246402d8c6224e2010c00501120234045888f0352222c13c80211336336484c89910bba2652010c005111e0064044802b004200b468a82790a9e022c0d48133023e25a434a875719b2425c48b897911322384471833f1b391d5e13c8005011a23c484c85eb134109e63ab888f003202240158021005a34542a78969000a22544898089011606a408f888b026600640158021005a34542a78279067a186445186190112022c0d4811f111604cc00c802b004200b468a854f04f20cf4044808b035204cc34a883d0faa21f40ed888090fb047c23384e3091909e6047808d120e21ac4868903122213ac23383750c3a50a41e7908d2052080c13c88f511911d5e4478019011200ac010802d1a2a153c04581a90266222c08f8969000a1d5c483890d10fa240a3abc88f003202240158021005a34542a79097011606a4099888b023e25a4002875711ba54cc46b887d879e354a3abc88f003202240158021005a34542a7909711c2022c0d481331116047c4b480050d2a0cfc451875710fa36744b148a39a9e25d23abc259067e223c00c8089005600840168d150a9e425c4708969000a1a546a2808f011a0f3c044888f003200ac010802d1a2a153c84b88e1011606a485885fd0b0a1d5c2da488f9146222c00288b3117a22e445f81d10bd6223c66c90971132096443148bf83a221aa45ec8a31116428445c48bba29a465c8a448b9800a17ac2f288bb1ef622f2459c8ab214223f444a8cd9212e251412c88cc9147228c4598895912a0012459c8a3000a24fc00285eb03a2223a451ccd912d625a40028695212e238445c896f114e22cc45f88a304b20f3c19f88371ade1f8433b924c92df25bc0e9886292df25bc4c181d310d5260e12c81d3113125be4b681d310f925b60478089011a022c04b8eeb1d8e0f3c0bb891692d7023c044896b083922e644381d3117125ae22c896b10f2074c457496b8bde00124b4c021011200b400c802b0a5e25a429e8d150a6222e24b4c089011642cc44581a9116f14f429c88b6927f17ac45d49398a96538a48cc53b0a6225a2489c0050bd625aa47ac089011a3422478d1ad000923864b788e12a6522562f58938911742cc0108089005a00a400c802b026e152468a4847811202341af482b8c5a4d42309c089011a1b9c1524573847a0914798450b865a459406480bd111636a21b0c62919fd097634b92a282b718d48b640e18d0a1a3c2e8409382be3d2201bc3a70f51001600280e123a603240638351048a0084065808f00520064015808b0126154c0a390b302b609748a786130a561be42a485710ac204dc01b85ed204222ba12ec8f5127e5204489415b828e42cc06480c706a2032c04780290032022c2de815b0a561ba42a485710ac20d8409b902082b7051c06580c708f215c2049c245047a024c01080c7019602f40648e1d011e00ac045815b04ba14b4294868d0d22453c23c86eb07ae193c28585e10ae640bc2df90268ae7031c05e80c906a2022401582d926fe0bdc6bd80368a17156c4c4425d8042031c06580bd0192387411e815b01160d447d890550192031c1a8823d0042032c05e8e1d011e411c7ba90450a1612bc1d38957283e260a0adc0c9018e0d4482640938042031c06580bd01923874047808900fe00a4046808b25c61be436686b3245a211c0ad85730c9e08f480e903d1ee640dc76f8faf206a41042df809284b708f412282431fb1038607089ab000a08f402d80cb0192031c01080bd011e022403f808d0116) (ReplayFast.packedGroup 6 0x3ada1c8cebd12b23aac44a8eb31d7a2564755839f01da3ac418f857b24663aec3e48ac7119a3ad218fc42b072a32f20a5c4470295088e0b1897e83d30f4c6b0417b8b2216e2011c629054d004e07d89a280133acc0bd8ea3001210dc2188ebb198a3ad2004c0091d76088c0f4801302f63a8c7598c251d42006c011831f1d561e9475b8003231a371218fc9650463258c753422392ca3a9c1118eae8027002475d801301da03ac75b8d031d55004e6128ea1036e25947538eaf0026088e15d84b08027004c18189a51d5d004e25280091d7608c40098ebf088e259475380291a11004e11889651d4e002475d817b1d463acc6128ea100ba30d401185c5063e48d4919925512c6088c755801303c61e941c58ea51d6e0e840bc8dc4863f002475d817b1d46008c01481b3010e3ad42218521193a0362118c2311d56030c4b28ea7003610a2118c9651d4e3acc6128ea100ba30d415e82b71d7e3aa42e2808523da199a0f4c023005206cc06d80ed01b210fc75b4009805e00247538eaf058a26340048ea71d5e0b146128ea1037e3acc257817b1d46046c08c8c3501fe00bc66b8ccb0e921ebc0f49257010a021c0068ea91d6a0e442de8fad0462182418f869283d300bc3b385bd0455002600483d51d5d00264b18eab1d6607a475f85c51352309475081bf095e30d407f87670012495a1eac9631d5626a40d98cb483d3258c7558c251d4206fc75984af186a03fc0d982bd189207a492b830307a907a60178085010e2684754417b8e6a07a475f8c251d4206ec0418eb3186a03fc011802903660af4624875b01b2261c07d8dc51d6e058c2158feb134e3aec181817a8eb707a475f8c251d4206ec0418eb300ba30d42138445088e11040738eb51d763adc3d7835d095e25d41c447358eb63abc181873513491d6e755873512ca3a9c7598eaf0eb6257411c8dc48eb73aac07581e91d7e309475081bb01063acc61a80ff0366495c25284af1d76111c2b847359a1e07a64b28ea703d212c64b18eaa83d326a40f443d586923aba0f4ceaf134a3acc21c89651d4e1714612816f1d4206ec041805d186a03fc01180290366335418182ef023a118c3b3873501ce269c92b875b0f5e12bc258896304463aec755801303c607a41ea838b0eba3adc037839f04991d9e7598c251d4203fc01180290366036c07680d91d6e10fc21e8ebb0ece3ad24b2c02f1d5e0b144b2822882f705ec7574d03804600a46818eae885308e42144d0f9d7e34361648eae9a1333cc75e4c25984a3aba679c1b3047608f475589871b8933866aa83e90a8e149a624c023005206cc06d80ed01b2110475b4c35986a0aa4017822907a630d22e7c5cd0b9d30d675381b31d5e0ac48f38ea88c0b18143494c25a3d23ab2563c08f0366110ca7a898713530aec75749a583660d224d1c2bd19e5266e072816d00e1107e20f8388932303e403e438d872a33e20d9c1b31d6e3abc0e5814a8367266c75c838d0e9226447508eb302ca06cc757499b958e3aac4d18dc5077e22521c6c7af134a3af44d18dc513363a9c1c983bf1d723acc75885c3071a129c25589a91d752b1e75e899b04763a9a536c5c31d6526964d189a51b8926a60e48ea0934b030403e49a39d7a266c11e8ea68f070cf43c149a19d6a181c13848558dd619a20d9c1b3038e070c0e58ea11eca215475d499b87a603040698229003a07bc8bc8dc51d4a090c75e4991838e3aba4c6c303045110a68bc8dc487a73ab41888eae829715ec75d400b88520d6c1e940098012002c0a54989836e25fa4c3c06301ee03624c2c1950315260e220857092ff3ab418a8ea081df03bc1ca87c9119925e60e4815492eb0e54758496f9d4a25ae1208eaa92bb10dc4ae8eba8edb0acc3b6496586223ab24b1c23b1d792576218842b1d6a3adc047834c92b308ec1208ead1d4e3a948ff8eae92ab3af411b81791d492546316926c929f4ed42769484927f0be48e0893980ae04da48bc9d51227188451649118c3a2732483c4e31801240e58684e3163123f6a8f951c91e31524a5848e38a9e106a470cfe905563fba46ec3591e99235e08089a6919b0fcca9b48c9a54a114245ec6b10fdb191499845179a6e107c269c011071112de25b8ffd207e08d473144b7896e08f411b8e12896f3f6c1218e26886b35840fb9098882f516c84d403d8c461be42a980050892134c36584cd0fda00f4330863711790c5e31087be828f02ec12d403d8fda1b5431180050df2134c36585170dda13fc25e84b70d9a133421f84490aa600f432c80fb112a52341f884170a8e103c0a3856f2ae2183c68180d3038a0c5c1488434917f08dc11e8e22886b22f445f95851192413c15a82351d2237547068e7d086a011441a48c9848608dc71448bfa0163f7411e8e148fdb001428b86f90daa188c37684d30d96133429784490aa650842c187ed22a222fc8d58b5e917f46ac0ed89e2917b14e42c187ed22a21bda459c56f232a03622b9cddb0ae637ac11c8f3a8ae715cc11d8dd884b7394c45f825b117a394c45f825b1c21137607c94ea89ab135456384e91565135626e84d51561145e00286230df2145c21f86cb09ee22cc2b493fd038a560245fce530482090c11b8e24917b08ec70748b98c420a323d4c6232982192433044d38d661a0c21f917d0ae24ff40e2953c800b)))) (q (q (ReplayFast.packedGroup 6 0x35760448d5ca11b0374aaf50798d6e54ba83ac4a7259135c627a8d709eeb18b47ba4d3b8a8a34ea835c3bf09b941763119570a0ab0204aaa504783824792336c5310cd904fe1ca813e822f0bbc08b502f8c5e4dfa813c6172259380670094649183111c460501f8c2e480a807c61d26893ff635885d29fd7006ca594fe7a85e4eba7f2c53923453f8e19e83369fb31b5c9414fcf8c4652b27d1c54727653e6e29992869eeb1be49a84c3f8ab630fa4bfc52112fd3d9602b91b4837706ecab24f5b83863dda46ec39911b93cc6341905c91e723cc86a412b826204ac7ae42c5858a08ba796d29b0b611ece3d981d303b62aaa3d9d31914250fde41e936b0fce0fdc28643bb8f660eea795c55b29e13b1e31787289d7f1dfc1834ebd8456403c2ca85b48fb311343ec4eb982823ae275dc55929e131ce2a691148fb33e241b88c728ecb1ac496792d126120b1c88d446d88ca1a8427185392342209c412882f0f9e1f643f9827920b612d42368583009206dc0ae812501da1cf43b24eb985ba419a0c9c1930e651f7e29c87de840308941004eb78cf20c1a75ac6a725324b6c37a450f88ce4424287811f27a13ace35b930c9d6314fc9b44eaf8d6e11c42604ead8d2a4492755c587281d3aa636b847326f6334a002c00523493a9e19081529d4b185c30f8b169d47162c91b4ea1837253a2478c56711e1025e1a380970a8645741474c378d2e1a6461b4e918b2e166c1384e8b8c42567a743c3e11c16120409b80531a513a16042925c9d07520c8604d2b898e04346954013864a0c9c16280129d0314bca0b4e7f9ee6058c7134e7d865a1da2532c1d114c9125e24b86ec9cf3161c05f4e7785ce42d2534c53d14d139d623c8d629ce71feca074e69885611423d1c04506fa1e8c04d4e538ac227ca721c5850ce247dc3064e3f8eb61a34a9e4e3da2c638ee2bb91349c6313c46a84e258c7250f2386c0610e190ed626c83b49c3f07242b8448b899e122a70ec54d036133363a08ccc9c3712f408a4e1385ce1a4a708c53b2711383e16494d4800710ac001410b8cae042a706c16729ad382634792009c0f11cc1f08e0b094109ae30b945282f716443ad863102f634a40f88055052a09aa6fcd1c310921e143f19435066d29866fc8a63067a29826fcc343067e2a2a6edc34706822c1a6d7c6991b5d37660c58191038a14926eace7907ea39da6e5c01d005e04da6e2c12f02523d726dcc42b1069367e21285471aaa10726cec1db174920fe21e83e687ef0fcc1fb883e9b2310cc7d14d8f82264c2a6a9cfe52b36503a6a7c2e709ce4e3a6a2cd4b2aa1349602993389a43014c0584d198dd6367c17f4ce599ca1b32687d49524121a4a686c62725e93426019826904de0b0c4484d0389c63492679c59f0eb51c3646e84390e192546317895099af00bc00d821699ab014403d4ccb86ca0fb265ac54b282d31be30e861718dd22fe45f9075203608d474f48bf917e38e41218fe6995b32b465a8cbd0af6386a65ecfe3047a387a65ac243046e38d42bd8e30995b32b480c857b202932b664a8cad046a15ec8384cad8af63a7264ad2d520d5321e3119571259a426263fc6d51b7131263248cac986b525417f4c25a0f216da05fc375017d2b463748424958f0844536c12f05fd26a617382f91ae608440a78034934f17ac104861f059e16ac99b88010ec605b412649a58b3217424d1c345067a2a524c6c4f1131926862719598931b136c2728c7e9313156c64a498792ea28fc2678a4892ff0714917497589c63d6a4b7ca2709c628ca4b5c0d30455259624f868d2401258e31b951492bb0c2425491aa89bf0b740a084df20c9256612c82dd067e0cd24aac6832449122e23283750a7e122a3d2c34326e51d9e0bc86688ebb04a40d5475b87c2344239ac211026a0bfa135c0af018603d48c9826a8ddf14f456846678a72321a258c0f5015d10a62a680a90845109e31a947687ab1a3c340832287a703ac25843918dd206c2118c1c30351088e2088da1003e4cba0f4c0ed0ddd06ce313874a80133abc00480c303660d3a0a5d233063d002675e89591d56002475e40ef83ee46cc1524009801216f40778a6d001300840048dc5036608f41218ea71d4a34848d9842701ca3ac475982230cb503be0f48ea68027471411540098012004c1ea8eaa802700241c88ebf1d7a008403181b300263adc2208d0d01b1004e00483911d7e3af40108063036608c4163814a8013004c2de8eb307223afc75e802100c6002466b80c301ee03e47558eb708560e7c1e98ea704823a947568051223607bc18780350b9e0d5c1b18eb107163ad491980ee87a73af406280c3004233ca009cebd00420f4c75380130186031467940139d7a0f4c1c88ebf0042018c0d9823100263aaa1eac3911d7e3af401080630366004e00982bd1d6e052e0a580d887a70e4475f82c7290e362400e8ea522f23af407b896a87233af41c885bf1d650e461c88ea712c6255475543918852224c1e98eb308723af41c88eb71d620e641ac838b0f5e03e403080210366404475482b30cce262407380eb07aa3aaa333cebd1ac242bc4b744299d7a18dc010806300121754214805103de00d42cc85d10d72475c75744298c6e10a42ea44b1855e48d2214cebd07223adc1e980f9004206cc4b783d588ae34821e9c3911322) (q (ReplayFast.packedGroup 6 0x478a4a0c33f067a2c2249dcc3d288a315249ac00104c247d401a49298d261d06000874092370dd45f048e9a5064972456c24f12c522763138ca8910713643f8487f800204bca4b487b844a512a43ac10d02a9219e6ea8dcc90cb0d641be485b8c3a53b22aec2910cc1033e06782fe8aaf04cc69686912ae515460998d2d0d221272287c5711959113e227920e876b40c472b823d21890e2629c85590a1d0d46314860c856b17846d8425f8aa21bb20fac5451af907663cc8f6080c73e147a2400191d221d40ec889d00c6000443a81d9065e227435d81f50aa6248c6f941f5800221d40ec832f05ce22747e08e93099a3f646f2913483b321ec2a994ff2a0904962158388819f1a4425040cd8266465a033c23f046638a2032c0ad0c6a0a9a012c12527da0c7a00bc61d0b0e07d2000c8e9000221fc45681d9002e13d48068de0802f23a4000887f002e22740ec8883076a209c012878510ca01942a68133035605bc836886680cb23a40ec81d510b500064748017113a23a4000802580ca019ca808f31004a3a64031d1431105000612f84e303b223a40ee81cf10ca453441388250f9e45443bd800110ce0cf42ab9134800323a44328539115a0e4c06780cd00c6123433d835123564c142ae918f1cae0ad400090bc84bf121400b80cf019a1294280834904bd23a60ed81d8915b005c0ec88e910da22b40e8887491d321d403280630a0e37a2436c133223a55ca12fc065217a3e1c25590c0802f3f840ec8017283621ec0ed9504802f033c066835100ce005c37c90c50d9a1ac4ab7895a83b323a4101825f1276019c48d85d50c8a25044a3869d10da018c20b81d90cb2529c1e48935099a50c2474c86d00ce018c25b425f8b7a251c35e946910da23a4033825e91d33c644748f6710da540403280671e6218dc4a380251d324e744944f678b7a519c4a34f198606033c066835110da019c78c4947928e1be443695110d9924be29b919e923f34343468d6290db246c032891f128e450c494886d0aa615644978479234521b648d891f128e21b48938923899a44d248fd41f2a1e21ea436c91b08b2247c29d84490d3a21b449184e323421fc441385530ab624a47498f67240224ec49a85dd1d4521b634e891b10da1fc42a9855b125213d47e0486d89e221b28d1cd75065d449e03191a29d2f0cfc1a08a74994f3a5c65385ed18b13a5e2f385e118a937de6978e971bee449a946c68f0d0a1a2c34885d727ce03821a9c0d706a534be69792e0897718c42a584ba9bc713ec36586e70dd2378a92fc5e12279465e2a684a2a3231a0434184fb232140b61168ed18b2a07bc2da477784121ddc535451782363352074c403008a0e541ac831f01d20dfa20fd2a3063d003628b800d083d263604080871da1261e34b86991919139e8a584a086374fcc816430f931a261a158c6d70d260986240847f0069046e08d949d0636098402891790186362405e817903de018c17d810d056200d492f9426823752748e9949d25be0c3c02891790186362407c80bd02f207bc031925f25aa01448bc80f900c605e4a4e80bd0186362496f830f232e07bc92f83c1251a046c975436386c6139a8cbd49d25be0c3c02891790186362407c80bd02f207bc03192d924be173c1e0914b232e4bae01a94270a01465e028917901f2030c6c492d9078202f40f7806302f2497ca4e92df061e173c8a582f7232e51fc28051978d1a465a96fd49d00a245e40618d8901f202f40bc81ef00c64b6492f83c105ce173c8a582fb1b1e140296cc05122f203e40bc8662a5ab452c946c5cf0cc50da61b487a685630434946815484c30c54a4e41e783ce0ac413052cfa0563a72964c6290b3e099430640938126395a94ac69525294a8e3db8046898b13149905123811a448a94dcc2d18c20dcc63845f788020fcc2fb5153a3264f546b150efa29a454c982425fa1de097c81f5287810a0aac91a5283894a4eb426d8a249dd302140408ee8a4db14fc1ba9335017d49769d68a4909de311a92bc1c50886472c0188d58a4ab1a1491bc68f0ba52d2691b8c750c422d2291bc61f0c3a2cc27c4c5df0b0e3e22917c6371a193f962ac8fe499db1a94676522d849e0ce213ec27d28c506360c8818d0236132a90dc6972825484e3c287e3066e19ec8ac5209838a063a903c9b50c3a26f2901cb650c3a2d728ffc4e3131547de34f85e50d8147b612092989c2f179455c4df98ab244d2663c5591bf1155e16e914d20ca209c418815d02021e143cc914924d20d5404282ab198e155c70b51e9888a0f9a7f6c7e90fce1e344278feca3cb0d3c15d9324a3af098c30751b5829e04728d7c24f213146b62f585ef17cd468e1e4891a9bf305dc29b8df8a33747f42635197823a3d727f6cfed1fc5459629e8a8ea2bb45447ea512d8a725692892d179078d447e51c86171479442660186391809439e0ed8c1aa1c3182434950d5936642d60ed8a9c861b0c341a550b1897a075c70c50ad8d1e1a14345869103fa53126eccdd90a553ac62a5919a9d47187475847df8d4a3a8a268c4d10fbd38360da8e0c92eb13c44ba49838396260a855c6a726b92f461ee8bd094d7186c535446b8a6a11aa305c6230c153fae0178feaa14310c4873400b87e6002a1c6c42b0719426e31a8ca8934b1adc4d24295852a46ba3ddd21b0f75) (ReplayFast.packedGroup 6 0x230622b845f01b11fc6a7b8848890717ac64942d98dd2106a12fc4e30bd650e209dcdcd0906154c09d845712460f0209dc4830aa61ae435e825f061e04ec34795070ba104ee35e825f0a0237341e086bd04be1404187813b044a089c24185531b9a1ae4010845908be03642b481c5261a541c2e887f10b2e3d7481782d88fe34cd497a85d084bf0b9c6e6825f09060f0426691b884bf373409d8225044e120c35c802108b2117c06c81510ace07140e58c8707d601dc3f8831b0ba21954328825f25464dec02a81a88fe3373422c84830892154c98184cd27861a743f8413b890604ec56a82e70d72387c195413b9b9a00842ea813b0c9a230406c845f127e5354acb493f897a0f02241cdcd0d7a26a4280848308ae0f0228dc01d205d120e35e89a91b9a140424183c0829b166c173851b1a7a05348178f5c8a37055469c810d19ae51e2241c6b9190e0b9c6e6845f0d7a26a4280830f0d72008449f9267044a4d7432c930d0906146c9c1915b0069146e34982fb19b62b6a241cdcd0d7a26a4280845908be499c49f8021044e03649ae930d0ca2195417386b906220c5424186d70d26073436b851b0dd9120e1f580770d26120c9c1c01f22494d7635c85d0a4cf09d449fc2e71b9a117c35e89a90a0200842cd859924ce4c3417d887f127d499e01089a91b9a116422f8599265e166c34682e70d7a14049ae82270b9a0c4418a80d9261a3d7481782d9266a1494933530d80364492933c02105b24cd40e686bd270606449869266a70716642cd887f030a06c4a3c80551eb94d764d486bd061e4d1677685d4a05f084417f8053205d26a66e686b900424d7406b80d508ae536c325932d069e198c2cd8599268a26a48fd537ba5460bfa9b4c19b07894d769b482271b9a01cc9ae936b899a3bb2039c225044e45ec01089a5265600d43468072a6bb0084261815126ba03629b4cdcd22f600842ea82750c9a1a347ae8073a8e6036422f8073078926a618a89a8a6bb117c1e053398bd6302a985c135261537560e2852a98a74ce46ea8c52a6a317ac54b51ad868a29826a6c54d1a9937368d685eb0bde37328add15b127d4d1634684caa673375430c8c2aa66f1a7429885590fe14cd637586e90cc14cc67b284a09183159c460532d8c961752992c1db14854c660e580d8a61b043c0c8446d8ab611b204bc621012d4c2e0968034a6130b3c94c52f58b2e549a976c12f1b8a21ec1584f6782623d9a951c2e7004204bc6e292a325d7089413a52e18a7614e462f52df9eba0ac296cc2611a9d4b560868326822f045c88b4f0d8ab6136478652a39b1e4e0a950c47b20f549760878136956314e429e8ab0a4272ae41a38b22a3eb0d04a73855902ee484c42450658a2647d2663c341198d3ece7cd819713152ade1a39372956b152c63f4a8d8daa36d2289c5131f6649745468ab509e2281255acab50af217ac88c4ab583aa2ada546c6471aa244d45468827104a1e149209269156a05dc0ea8be49f67253c7d94a8d974a07545464fb3869652da718c54f18fd20ee19f93728a274974289883b20ca3ecc50284f11c623a34412855924822f927d9cfb3254130fe2ac8c3e9f6713342a68fb311d14a8616e854d229a209c3c294ef1fc54196289854d128236768ee8bbb8266374241dcd9d13e5144e92e86a30a262eec41d94751d1a46848a185530ab2209c5f18be50f0a15249508e18907706544a7883a97770cf4a3a8e8d2286154c2ac8be325462f9241dc1db05ba453474690ef20ca209c418843b0f0a1e64abd8fe325320aac41d45138a2644d48a185530ab22ee45dd92a38a92386428380b90985497e056854f0359467636b919ca4bb2d6c0ed89e0a483454492892412355419e0a09066a483154c9209268a1b3156486c524182de3e5a8facbed03b6289241dc0eb107547860bb853723c1478e0fb85d4835f153c0d744c58d521efc923877d1092154c18383090de6086409c8637098946f619e89f2a3473e3c0b18e6ca31f07f413750a98d2e42a286fc20924dd433629e9294a19714bc63f4c518bca314277fc259282915560bb85549bc311c483d4aaf8a7a14ec5574dd18942033c23b84750422082c01a46478c8e37845d24da79dfe369c1fa83f31df1369e86584031df9219e4338da707e6100c6e84eff9dfe437c1fc90cca2e30074134514f894246f48cb514b822a06aa4a0c941174a0d0c57c51278d1a176a891cdcb05fd139e10490e5059e20043b1925e80030004273511d8002448a158c0010561098600082608637000418d4f6580023d92095c00102553d6e0008f5a999b00046664c35800230d26a2c0011a8926a600089a89b1f00046c74f5d80023d7283dc001286d37160008dc49a1f00046874d4f8002353a624c001189135060008d40a01b0004a544d4b8002352a459c00111653f8600092409f830004a2a4f858002526268ac0011a293dde000907a9cef000473b4f67800251f27a2c00129293cc6000948e88a700042294f1980023dda69cc0011a7134060008d009d2700048b840d98002036201ac001006937ce000914a9bd300048a74de586ea285a6f0c33d06822a723ebc61f0fad375630e8617185d37360ed8a1e976f13ac4a34513976e2efa0d7c0ad02ea06bc1e685129afb1b3ca0193ea987b18d405682a492b71ebca8b49479d46))) (q (ReplayFast.packedGroup 6 0x2f6a25dc4bb1d15131649c8a6109894f9e34a869d10893bb679090ad05f1131611893e11c2e0b742628b2b166a116433184e31dd9131634e869519861334262825ea7c307549c044bb8976096455853818bd62eba49ccd3d00e624e417482eb1946054c92a91671dd924e617c893905f5385e25d8ab10bde186c70b4ae1a7022b829eec0730bd62a1249cccd712714c0e2f58b00a2470ba48915213a7ba37a21e5c5010795459e266825f0d6e4c0c2eb4e8b80e617ac5ab4e1789c6458a6e6c0730bd62dfa645c53b14f92cd68b38b350c36322a685c0730a7a2a12591c5eb16252ac603985eb15e11d9e22c83c08bdf01cc2f58b86897701cc2f58b9e8463342c35e93e70bca342c2f793e104621d9c70b93f30d2a2c8c74588271aca2882118c0731a164fcc2f78dcd097617945588b750462484c61c86a309c6330a9f9c0730d7a1eec9f4c32f244d12ee2a5862d09764f240c2c12d03092d2e3108619169505ce34a91a102e6209a9f3c0a30f754e269c482a0a7c301cc2f28b74a317083c6f945518a9a04cc8c58551093a11dc7494d0b9ef63732445c83722a215e48d543b98c6a342a01bc0370772222a9eacb6503b627a29e2cb13183a09645d753b595ae14d456053b3962630744ac8baea6630d1c5894c6b8a6e31aa951c53b17893dde1978f76995318c46545267970a14d45bd51e5a3661752892c33d06862c02289c6bd0a2525e60868978a21b015402b81b09db317949c74d6d9ada54cc30c8b169b3f18ac90085931b3d264e9a485532ab516de2c9930c87ab1a0434786870d1a004c086815501a6071c1ea411b823616da3b3c5e5185908c662b861b164506166af80210b661a343438681266105ce3df95a70c3654ca039c0730c56499c4c981732402165434680211abe4c2c25093c9042614bc24f84cd2ae63b649da417380e652e4933807313261af44608ed90c5600849d98215041e4b4c01881730a024f1443f8185022a0f1c0cd81a8830b18ac96980311fd606148868767072208c48f2510d83360f223b3c3910ece44320c2c45f224905ce039862b13264ecc10a820f25a600c49338ed91c121aec23e814f25460bdc08e93c51fd606140b984570ade45ea9e2c07324ce264c9d9821311823b649dcd263276b298434a8d5122c61794413937b271e2fdc7458b14a5a7008496953b3a79201ca969cd4b0b65498e2f28c6082e705cc06b822b25a505ce01092630cc634e40b95263a90e498c19553918456521c9c84173a7d205cc19543d58b2a08ac1ea53af8d72193411385d2a74b138c9e24ed9a402164ca5c84592af218ac1098d9f033644aa6cfc41d1b3e47ec76c539d815e490ca5f538f83aa45d29bdca710c422b0a86ac2f72791264e03992670d7a028c9bd85ef1326074486a5389a6820a8a9c1ccd50b754dee2f285ef14414d7674985931ced4d166cf936108394c362ca930aa5470c9c95183249f473e8c2b852f588ba115406c52a39da23262933cf7b00e546b61a1834514dd456e31b82cb2669439e589833f175d318629c853b18c140be58a833f17613bd627884d9148932ce2b78cb3087e197a72dc4e31471394634e95129c3f1874a864d31804218bc69c866880e701cc692c5eb18a217948734cdb8bd613c46284af78bca306a530ca61235a0d041a38af6842f00cc00f821698bf150c62f4c518bca294a549c471099526862f28c7091e311e447848c18bca26823ddc5eb0bde314224bc4730a8a3764087852a8927524c0eb8e5a829b0304a00413b8c46191432f407385ce04ec6e686b9004201cc0a68135025a3d740e68569092611c427a82bf23b5124e1738021026a04b47ae86b9039a15a427a83c0829b01cc173813b1b9a1ae40a681cd0ad211c427a88c0829b01cc09d8dcd0d1a127c25084f50a8a15a2039c2e70276373435c802100e6053422c845f092604d409681331a4a45e47ae83c7092a174434986590f75124e03982e702761af40fa849708e22a4c39a93e90926128c99a82fb28f218dc18880511ca1124e0a686b9027601cc24b868d0d12124c2e886551a612a4e09d80730042125c23a84770d1a4bac01a449785ce127c26682fb06224d120a6cdcd0276053409a9157239e01ca0a6c14d092e01ca460c6930dca127224bc2e704ea0c4417d414d82761a3424f84a1099a1bac3748eed0cbd01ce173813b1b9a1ae40398497029a0734460849509321a4c36a86e3255201dc70f83ea924718b42a58e1e918305346e680730d7a51e408d827491070754328c1d3140d17361a28a92829b008409d859b0b324c2c6e6849709ea133403986bd029a1734331940528f105362cb802105ce1ae435e932d0656053477a449780e60f046e641cd8dae11cc3494073839a13347768072839b00846e680730ca21954322845708b20b9c09d86b91b820fac03b88830d26125c09d802111064bac09d86b905ce373422b845900e619146e083eb00ee008432688c111061a4c23a84771246064417d81cd062a09d2441c68d0b361664985849e80e7373422b844902761ae401085d5044a01cc34e85d10d1a166466d930b094214bcaa4855b11053d9e37988510f320d5478693389ca3455472884d90ab2120a70fc3c50336109249fc93f0795336e346812b2ae526a66f9900c927f013c24f49239ece465a08dc11b0789) (q (ReplayFast.packedGroup 6 0x4fa75ec2b91d79381e2a38e0683d306e40f44e0b8a8e382a700cd591c013bb629f901e9db314fc8074d45a12e3512759cc3d28a205d2757c7b30c2e3a2e74581d51fad3a2e55381db13792c5e86890db072a43a22e6d0130b9a2c5a72bc343067a271a6f4cde9161a0cfc5d44de986860cf457e4dcd83b627f2695cd2b068a0cf44d74d9f93620d1c4e44d5f96a20d0453c4d2b93620d044f84b17a0262eaa582cb05162e0cfc5d94b0586860cf45824d259a4a2a7c1a38b0a9a4b0d0c1a28a669987330c5d38341153d336e66d8bb306822aaa685c683224d336e1a2833d1531330e1a2833d151d329600f80ab2635328e8818e71073643ea645c6b7246d31ae18790ec98bf55a42ea4bbb86e60dc45134b818a0a43b25a5c15f1f4d2cd636b905f08f241ea567c53d159d2c5617b84a0959b1a4497d49a58a722e1a4d0c531178d230629c93768fa702c4756411b8b1e4fc41f5811b088a1752326c24f259517ce29e89bc8b33166423f956c898b04cc2ab9573042a462a25dc2991e8509b627a8eae84634ed42a18c6a82e714e429e8acc81c32dfc2a18a84816301cc35e80e1173e02c40b98b351db21312058c07302e602c4118864d18be082c114826d069612ec0bc8e57047a40c2136c1730162317c10580730462193411486bd065e0d2c848823b206108c603986bd254e198c16a85d11916511a058c0e102e6008405880ef8a9a2eea058c1730462117c22c862f00e609b416a8659254e174428d80b101de17522e8c6910d0a4b1492a426d88be1164317938903ee42b428d80b1054e082ca5285d484bf015c25140e181c208c458a936502e50386070926302e62cd446084c50be60cf413685eb134218642f28ca481c308c403986bd04be115c3258c8b01c2511a12fcb1502e6529c62f8211041601cc35e802104be328c3e99079065e240a12fc25f0462198c31b8b4b22a9097e0b994a700e6097c2e887d284bf05cc58a823108be317c1058211294e008412f80d90c9a2e044d28bcf899a0f1a4d2c45f0042036432693350976240c4d2807300421a742b891a1104e1e1466182610a4e05bc8a193390bd62f3c8368b90998744d42f5931684bf05cca538c5f041601cc1a58cc300e6034c11484cd04be459c35b81c91bd21302661c07302e6082c069822904222c5435e80210976240c86090790a01317e03986bd251a511a2e8c6b70ba12e0628b85d4969713341e04b3580e61af49f44b1582e601cc35e93e9162a1f4e03986bd065e097c28087d2962b05cc03986bd27d234940b980730d7a1adc946832f05f60be46e582111bd204dc695810d099a46e426547d380e61f4a581c5dd14852bde8178343067a2c0a4c4d12521cd1d5e29c8c008bdf1d5c2f7426d80e6330c33986a30d3e4eec6e69371173905ce13681730c5601cc35e80211c124f947c292d300623dda4b2c559131109b61368d249273119c89f45f38bd617945ec45ef98be2b2a0c2d1ad26622a9a0b9c5ef04da05cc266818519b513162f58af6830b008431592011abe4c344b241738bde09b434e8231098a18ac900868d27922c540c2852f14c205ca0c2c18509411316136869d046217ac57b91ad098a116449c8172898b46b403985f31a16131258ac4591b3d29c658a8a7106862aa258ac345068e2c520b9d1630bca05ca2f7c26d1182298413685ef166a367c9a1826d00e6458c6b685f30bca2d2c5c04d9f9b3e396cabc4b3584da08c422c93b88bdf2984039869d1d1617bc59a4e8b94c208c422c93431656458a72dc055273931de2788e5a82e74dec5a5817318ed12ee35e8073065d09b603984bb04da38ee35e8b9f865e21b23b3c13303e912ee7bd8b9f097614bc13680730042097c35b928d0ece4f0c36b84790d2616642cd8dc51f82443417f476784622e7c26687669c2f14ec29c8b7a973f38ec25d4b23867e2722558c2f9060204bc7a2490390fe3d1417d44bb96462ac49d28f7b0d7a12ec5cf9381067e240a558cb231ef62cac55886a32342330c4138b9f0f0a17ac9d94c8ba3ca198a2e8c65926be17425edc46d17552b965ed8343067a2b925edcb51067e2b9a59accc3098a120a591d39f166a2e7c9c0833f16452e7e1a1833d26052cd60398231273e116425d8483166a138c2624ab195623a2c19f8e1695e714f46454ae1a67e150429f8a9e92bb14e429e8a7e84db09b429782311ef624e43168459273610922f7c6dd225a17cc29c85ee927317ac9be47578a8214fc560426d9ef609b2262c5f3098a458a2f9d14d10621e6487792c306a913162628af10c2e2bca262c61b0c3e2e7a136c0730d7a0cbc13644bba7ce458c9228637099a097c2a98eb289073a949b18c1c84db120c570826d27ba1a8c039869514c24d441a587bf21220b743be823b060d09b6039848315c20b2c530935104da0d2c3ab907d155609645314483898a17cc5308eed00e60d2c11893e120fa12ec2418b2b08b21d9c9b5866289070b7434e86950f7e20dc922916323c21df442492410aa613344ae8eaf090517ce039834b14c20b2c26282310d3a17cc31b8f6727ce33f459545f384da41f425d8a611a7a47ec16584c50462431c2f989390c2a2cac22c854b084a490c6ae925505f124e634a883710421d5c8f092410e8a4f14a058b1114d6305a2f9c69526064e048b9861f0be6) (ReplayFast.packedGroup 6 0x5e4151536d8b9e521a9b5ca51079e28ca867c93b219d4d8e1a1828928563d82128c1f304a10c2e1ae830b214113f62a484fca0fb0ba483e53618416084417882b0965314ec29c8b288977015425d525989e24962050c62f01414cee3df877d28c5078699d81e0a0ff1a8c16e907ea6bf08cc183535184124432776c465099e3bb299fc22d215e5282874c4f121d1436e15a90db0fed4ce612788ba802f0dd400b51258e6a0be41058f78a16f13c426c89f8950b07545424c678c3e1884633506f89e244927b8d06f202e4ef41199279216d38867b881631c414cd607d8460a663352c90050db8ef6518a868d4b90161408609a8de095372a6c556834117693ca67ae94f89cc70bfc2a78f29015206c258bd0db21a2398c58b4c658d32300249dcc65127520e634b883890bf408442f4a9b868a0cf454d532b8c1a183c2ce83e6a64f044401a531b8a020f1a635c50118d531d63a08c750069125e24b930aa61b200c41b41cda1660732981c671221917262c385c8a60312c420d431da0da4a848a441e7836a04140bf831d03cd4bfe29c8ba8a5df14f44d652e585964e52969c61d0dbd4b0e901957b175e18745d352a78c8a165c99552a1849e05bc71f526783b6294a931c1db242549169b6863929f62122910c61d0c3e2c2a0e6c7410399484e50a81d31559469e31684592a3543de29e89c2989f14fcac64c3198b630c41e78c4ea1e30cf43df86df0f261e34ac750d78aa618dc48f500f8a7e4dc262fcfad18bd37d60b681651be93afe7aa815d1f2537ae90989c287470e8c86b8dea9ccf403c75f43a5987e0e92651cca31cce39941d390f09ccf0ec41cc8e669bcb28646f28a1e9f93469c8454f69899a32ac26b43a59ea63f2439d8e6e872f0e941cb8f68874b43c473283a521ed0e5e1d783971ccd478e54781d113e943f69208ba6a103488413085269e0343f40d8427ba1023ffc13d8f00a1fb02cc06091c8a01f0cfc1a18bb49fd7285419e8a029e8f318431c844e9d7f2c1c19e8b188b8317042df90449b5f1b5c7a3439f9b5e0e7c87883a921f936be88191e322153446784910b080643ea243c8211b5e40a43fe84869a13167463acd091a2130ae8078fea96431aa43798ebf10951f5e3eb8c2b0c422c82079c0f3054131966328c8d06de0dcc63a4c6586e20dcc632485990b22392489c61f1225338634b8699147114b6293852d0dd63e7c9b08ce0a46f1694745521383aa28528f2c5a501d1478e1ca90fa873f0e7c1cc90f4a2ef47d45f24f299e8a3424794510d8d2e4c9a6cfd10d1b3d43fe2ac8a0ca0c74e3c5084f699cda0e6c87f449787ca125a794c68f1e8a34461ef8d1087670ecc293429b87c60a6a791c69109953c6e3458ecd99aa49ec17f4da7853e0a9c31494c2864f12e41934ab1811e02246d3894c92072ac410582111205024e0498f869d2f1b9436b86e30daa3c6c03b4ddb9d2e376c54d4e9b8ab228725a5cf6916963a6a72fc471244923a66bd82130d1e418a15cc2b925890eb61048b268747059c0b18f22837b0eb40de83a31cbd0e861d088e907360eac87e43a1a1ea39941d090f09baf1b542cb895e90cf1ba4a48409f90ce30c2004c09f1bae0e6c7668f2900114376311866892bf257c950803490fb1b542cb887c9a33346406743d58b1e0f5286bc15d1c05425632291e32131424e1a38eac9f4f150c55b48e99cce0e5473544d789ae23a27bccf4522ed135e9d684d69c73152c21145e38bc6435a716ce2d0b82170c86e4e2da06a16fc8204095812a38b42df8e389e731834307808f0e8108e674d81631f4d018e79c823900c53ce679c815f1ef1103e20792ee812b170404a4f9f881e4cba722d09521260e6c7224f1b884a0faa6fbc031003e04da01bc0371bed397e0de8f1a91e71a34341921289df23cc7cf92ff1cbd135e27784d714910c0693d8cd5060145de98582faa1af435c8674f9f9f3e4b921a9c1cb06a62b52135c69704d5453617c82fb00ae45da86bce610736435a29bd14d17e614dc54f4a97978a150c54b51e1a3e24fbca274bd197a23cc28dccf571eba40328d6c065187a0adca6151a18db24d249b683cd277d43be27890ee9abf51349334c638a722bb253bca771abd2b3e29c8ace889f14e4631436d86da113a2d4c7f90f9e16a433b848e835f262c08f81aea317023404482a4a2cf4ac47134fd78b123f5c983491b86e2246a8a6c5430a6a2a9289fcbef1e222fca050c8f51a72028406c4919a16624625e0c53b1781449e30d86191399449626c89d0a21b0d141a189aca1df138c50450e989b226e2653c213194d439e30b86191459431e0ed89ec94bf074452f50ad8b1e21f283ec20f288d41ee958927b036141e611087dea0bf1af419780b106964312817c1db1a55407e29e94baa027076c4ec4c638a76318a807c33d06862bea7f5cb0b067e2e9a731c4dd0736398a2dad0970c6616d43478f849faf080c7594f4b9e9654ec0d54fc19ed2059c74d4f85a7ca3e1253bc345067a29da7bbc61b2b3d3516980802d0b6e56a2653d24f1a8a418c3478734928f138c4a347bb8f76329a001c0e5000515468ee855090f7166c43d4f678386063a5e8c54717a13d0e0188fea9aa7164cad6498d810626324c3c695130d0136372804d009e06c2356c6ad1aa53a1e2a38e869a0714e4681413f81c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x92436d86dd09da49d478b854b261637422afc4590cc617442af4249a3be20948a888270f0a09244d19149150d268e27681d51bf22a0a124d1df104a454441387e320be041c4d1824929ce2eb24d1cb6314f22d440bb851084631a7436088250ef645441c28231134626d4a318a8783aa539c54a49a38d3a1b044129151136a1b04412915103aa33b454142318462268c54349b583aa26d2543cbb1155247d460a49a399da3fd45d6423194f2074c4ef41fb8d7a041c82f81fb08b208c4322909903ee198c92a855f8522511a118ca610d3a1b044188799104a1dec8a883850abe08c48d58355059e268c2ac8b409347518c6768afe84630e14118855f8d3a1b04413938526e64e020fdd05f212a268c34e86c1104e1fe42af882522a2417c08393050c6e07ec9c7834b14e3440c2e2904e83f708b480881fb1ed5268e34e86c1104e1fe4118855f8d3a4e045388a8e870b417c083838508b2464a1c2d05f020e0f8482e8a8b21362a0434e86c1104a454482f810714fa041c2d185130d3a1b0441787f3104a454482f91410abe268c543834b070a440a2afca7916c214f4855855f245d29c68728a7095172a2c82f81070d3a1b04412915114f92a3e30f90e517d248c45544a8ba0be041c1f0905d0d3a1b0441387f9151608c6118869d0d82209c3fc90e5150f07545434a8b96ce4394573433b863a34343c6863706752a061f08547232a189c23c92b320b2358c0e28a81084202944598c4923ad2a06313865523ae4bd253ed30521ae46aa4d1c1d5150124762a9891e917714f475648b1815634a23bcd2f70eda49322d8c3e10c4e11cc67e8d3b2a7a07147d1455f8d1a454a24bcd0d1ac618dca3d4249a3be209c3c287472af618dc1278f6a820f17ac2d8905f0c52033c10184970d3a477c41388250f0a454408391610cf2390c1278cc3066a45945784107a3be209c3c285a3092e417c2d887470c6e446436d81072b26093c96181d50af229f445d8a8e820f477c4168761019e125c2d88747223210ec13982030abe041c0ea891d12422d745fb82210c82091c3bc8248820f44642af914323be20943bd882d0ec21d1c21d80cf040629f44588ac3153e44f4110864103b651841688305020e34da2d8c5eb019e080c24b8d250b622bc48d88af28b63168c4d184978bd616c45458ac120be033c10582030c3a49bc34e91df00b220942c291511a5642540e984969583033c101861d0a762bc2545c0cf0406187429d8a6115e116c630e80cf04064d0c2d84a678ab62b4a24bc3d7136a125c0fa49b5950e539c56c49a38c3e488453381d1122116c6578869d0d82209c3fc85b106ea3c5a48dcf1522ba1fda455cbf503aa2b02453d339213121c630a86db104a20c48a887990de64b941aa433b90a24c12067d3c91d160cec661833b019e450c2e640cf867640bc43888a7019e0cec45582e705fe04d423886bb14c2445437586e501e607f4176c2ed26fd22ae17382ff026a493c36a928926f62982453c33b019e01cc6958bb71e2d21c606786bb06760b9c17f8073114e11c4927813510e234ac3238cdb09e20dc49484871925221c40e988aa914f033c19d86dd0db601cc48d93b72666220e504856383a62a82247c375091d0cee2b1833b1105158e19d8a9f0a6f076c4da433b8a76033c30e80e180e63ab2067c0e11986038453b833b20be17ac8ef8747104a18dc8a889471e2e29849648345067a229ca7380cf13450cee82f80e114c217ac53b86a30d8220943bd88270f0a14dc78b8a8b06820b743a38ff51552446418386370b2e154c10c9593049e0cec0b78f97154a158c99085cc9517038454581d31a5514de2f5894681c33c8c29b80e123622b82070c5371e4617ac7568ae10bd6477c4188799104e1e1430a93c901c2563c8f14ae183aa29f229bcf230bd62d748ef8ba7104a2b8487e8536974f3c8c5ae85eb20be4f248ef8ead104e48843c28ba725861d1c7fa824f0c6e564c5fb4f238a7618742f58eac9bcb093c8a34c3986e230e25ddcbbb1bc916a608f85a88aab136c2aa4eab8bc23aaa71ec549210108062cd82008b6b084c2da4de3a322378a2aac53d0aa924d619e8e3c8e1b0e6438645298a5224d271ac6a71e5530d600c9394978b13346e04b2d89b213c45234afb806204a461a40cf8a8a125c0674af1a6064a5248bc3750b61086e5788ff51601038636d821b01c114a6045808f0a51244e33190dd258d244648b891312212ac62778ab08027053c009476d8c6e542a176c0530ed904c62a6813103610806176820095d73c8c4af4a9783923e5a52fc0f7054d1db60798d210bdf030c138421b9656187430f8afb15d655ec7fa824f21322cb2070d1df104a1a740c280e104364a52118ca5f138903861188a970bde4904070421ba3be20c43cc905f178a38d48ef88250ef6209c3c28747223210ec34e85f11fea0b74abd8307049e086c84c876d0c4231c271ad2031ec22bc25e2cbc50c422c024f7c1d313dd32f665e8243046e38d28b2c53b22c924a636a8928a0ef0b3c83b53a5841621fc1b18174a73b34b431d8ea8a737335c780c1ab036201547805395818e02f406480cb252645e412d53898dd2549a9c0c9c914c7074c531514d826e45340898012a6f718a43a0808d01e541be3a0862729c52cf68378b3ca6ef11641e153718336) (ReplayFast.packedGroup 6 0x154ca8a891f17422d245c192491076101c2d744d3866e511c12c8ba3049e0d2c16785491c7e06ac5c1813305ee18845c68d81189d0cde12c8ba3049e3d843c891510f261e141a582cf067e152447c869105b61a1434783370eb605bc5c185270a5618842a9844307ca1bd4687866b1a9a563429f8b8c8513082430f833f059e0a22251c33d1041127e1a5807681270d2c049444593b6096450144379a460a9a1dcc827104a1f8c8a88778872f1acc36843498df24f8a175c3951cd106469089215095e10dc26988b482b3055c0ac801b018245e2065cdf52345006619780cb0d620064343834b00ee487c2eb8445058e561c6ac401980320cbc17580cb03220e5cab984a30d1a1b241a44397a51a34b2179c02b2016429c11f8e70805700ac72382431fdd0bae00c82f3032207d466a8fa319aa0baa1a4c6b111e63392179c019019608a694682fe832313fc0c841eb859e4d8a00cc019032204cc27f402b8482091470a4019a4f60bdc065832f03d600ac00c8029019204dc1148b3b0932142c12d41eb85ee0bcc19780cb0d62064427f924f026a3ca20c8c32f1676032e065818f8d163b34079c34b0e59032e07980cb29ba0bdc61a88f52995032e07980c701920d240148157003201ec010818f065e03cc00c807b03220bdc06584990a1630d2065c32f01e6006403d8191196a42cc06580bd08c207ac476887912a6255c47f8555115d064606380c9069200a40ab8021003204dc0c7c3a310bd03ce197818f0df203cc17b8191283a0e5c76383a58a9a0e7e66b81f51e010e5e27f80f319aa42bc1a58c331cda412c11e910e832303cc17b819119aa13fc0fa8fa305d70bac61f834b0ad23be405c822d9f2205747a9419181e60bdc66a822d1b2a127c23b8191072e0bae1a583a4845b03cc17b8cd518660e5c1a58e6d1ea2059c77c40f381e608b403e80c3018203e41a4839e845b3e8c07941f9a56e4cba079c32f0df208b46da80f307720bfc1a581f90a1e0bac2a48569187e3e6a175c2eb02ae13fc26a8ef88a1f18bc6f643b9a4f63094079c32f0df208b46da854d031e03cc1a58b4a81e70cbc37c822d1b6a151461f85690a9a0ee4317927b026a03cc0fb8cbd20323a7411a9070874b15a41d2422d845a15cc0c7822d0a1e0d2c27f8b4b83ea15a461f90f9222248dc804450f865e08b4363850e8ae7155c27f450fa4f613fc24a84992a32096c69e91fb1a46143a116c22d0aae379c612422d845a0cbc258c6f905fe1a14365422d831e54ec93d94a30962448c1168c3304b64ef469e91fb0ae2552c65e44b19b8230fc25841618a9a3742031c5731696018c0b0816b1be208ec6f7406380c638cc11d8e4e96972d2c0b0816b1c05309661984ff18493fb60fb8d61053d379e93d819b00fa379c17f80c10a924fea7cfd2b707cd3e6e65e91109cdf4134737823d2221128e24f84a30d0638e637486ca9bdb066c52f807c984b0d2c8879007048639b2258ce8b096208246f644b1939627849ef8a04831f063c31d84ff1f35063e86a88e9065e3e6c36494b9184a0854178862b1b52480434685931a963fb42588f9f09fe38e40fa93fd02b2063c08e4d138186344a7f6d34b04fe36aa7d1c34b19453e6e1978d998df236621cbc34b072d379e0cd81b089ab379ca2c81d109a93e5e93d8cd518493bee0e990b49df328146e4c1d513650e6e77d8dc907363be27b5d1b71625045e34181169eb340d421b903c9e6301cc3a349aba99602344a588e520ee216642c89aa9e5745e428b91cf0645004e8e08057041e004c73b4f23859e025a70fc2130ed133fe17386b505fb0bf48e0812d064a1da2009c68d0d0e164c0094a678ab2299a009c6bb1e62004c01a447d8d7633fa177c2ef08f91346268884f24e5372e2c88d0c9b3b04b48104ac38d722b0a118c6971c3d05de2ac823102ee3fb269bc2650069324629c8c90952f1ae484c84150fd925ae1128a9685fb0b9c17e91c112d6082c3b44c99a05219dc85444878d2e121a17ec2e71a6e326417e8cd7064b445c8e88d89064a034c0aa4d3785ce1da48e0812f02521c0488b4c999b9625ae4b58c9925aa445a4b5c325064625ac43a4cc3929e141c6614cff85de537a661c93b1eb131e695b83ec94eb276c0e98a74987302a46944c158a7631e254bc6b5022f1a3434881168767045454b83b2802f1a5c29f801687770dc41dd8f88976314e460347f18fe242aa44eca8111392e9e02a84b096a3168c94d837518710ece2a283b295e707f40794af18a964c0471c4ae19ac634343ad953d029a071488e43b388e60eca569c6bd09da14c49d48a1d19fa3f9a534c53914d12b0e9ab810d222d14a629c852895831b5c96c4a8f84ca144a23ec47d23690a8e04680890545109607c84248263029c0984a8b8daa18a41b1874a950f1b541b1905c8c9f034c06a864e87bf109c1ef808f12052a0e84a87ba94f317ac35e89b586960cbc86249a38ad225948754903865e240a4b7c54f271517463468741031254f22afc3df006914a62988bfe8a2715249118528892f153c6ce445b88f2125a229c45b238d0f6606c845307b10e1635e84f112dd092630f9350846305dc7cd41fba39a435ca7441078bd61af4083905f0c4e1b542d1838503f608c467f86450b2e417484c889125920f3412782630abe144c08391df104e)) (q (ReplayFast.packedGroup 6 0x48433186032401048631592f127920a4436b81210a3a042ca8a83e9042647ea09fc55b1d690486900862b25e21a342c893d7271214b2074c62b29724bc499740cba912032c122823d2049032e723823b1c51027662c863918b5014690085930b224cbc1e240058c561be4002404780c2021c21892348087010c075819b008e43ec7848051108203e48858d110196402c04e872b22061f2c17540cb81960bdc028c04721f6066c78480450102010c0a980cb02b23afc7aa80bb062a06748858d11209e33d402f82ad0e4607a48888e1b220636e47e54047808603ac0a980cb0336090411d805101d2145c82188551e6a3b840ce90450176011c2018cf5254a0baa074cfdd062a2382028c0430476090407582cb02a6032c0cd884101f2011c17b8ed71ffe3f742018315200204fc17590110f9216f40a54047a00a145c82440438086054c065804724f205e4479831510aa255c11b8158808f010c85281691e82210407c85812145010e0cd80bb008605e428b90a31de24274853909f204a170c18f81d3269a1e9a021c047019602ec0a9819b0086402c8028ed71fde40047ff9279080623847978ae3062a1c9c7ee92330b860c7a023c0bb0336225493d807d00f6428c778909d1e82030400d840302ba2b8c7c1872702aa48cc252838d213d010e06580bb02a6010c88590a324f23d3c0ae8f8d062a08dc82440438726032c05d8153033603b4090805124f23bc484e909f00861694201835901d20dfc2de85c30f4240943938315202208b4023405180a251e2090d0fb2206429c7848d1100960d6493c80811eaa3afc0ce8ae3062a1e8c391904f02423fc213dc6e715a108b66ef91d5027d054e0658051065d032e0cd8ef701be032c05d90bf2176100c0a98f4915c61cac3e582eb2179054e05d90bf03363bdc85d840324f6013c1c99179218a42f4061842b06b20bac3e492330f420e2c6fe85bd2ade36247fc40cba18205a40b28f491f0e205407c8e8280a3032c0a980f9217e066c02880f728da3bdc7fc90bb008e100c39387a1218a42f41ac8dfc82a7032c0cd8ef700a23fe48bc804f21763d240b490c1017642fc86290bd06b2554a028c0cb00a233548bc80f92836053485f857b2185032e0cd80cb0b7a1ac40a980510a2e33548bc80c501f23a5c11683c122064b442eb841f0d1a09cc669422d9ef62cec0cd805122f203e40628e970182145c35886c90bae1a346988cd282a70cb40a9422983b62f9a0a9c1530452032a0a9c8ed02a6032c11693cb01761ac42de819b108249e4061829f0bae165c2cd827104f50a7e9e585bd033607dc13dc29f027e09ec7b585a50482427213dcddf04f6421c84191e51dcd23b659d80ca90ab412c0b48f34845b032c2de819b1e12402c11690a7050208cc8278855083e440a42ad10f11da059418a8f92883f066c78480bb2216107c87d422da4f23afc7aa8169221e0cb40a940cb8336032c47f86c901760cb40a989a909f22154116884124f2244a116c1a905fe06c42a48f63038a08b40ed93a290ab23fc06580bb0d92066c0bc82f710aa06c24d4ccd51bcd23fe19680cb033623fc47980b90351255e80381691e5d2386797815d1ed904fe8028fe920023b5c7b68fff11c2377c09f4159a21e05a47aa40cb865a032c36480bb02a6056475f82f7108249e480580c3214e08cc117904e82b323e40ac85e11d1624f63159407279123e60e9917482b33e5c74585e10bda4e3c5f4415382b213e403e807b0182006c0a940cb865a2cec06588f311f202e40cd8f2722ea23b42f08d991d15032e59d80cb11ff210493c80c3018a03e437c90dd2915032e19680cb26a654ea47cc8f91c9a3d4247cc16902da3772479c8f302ba05947a848f39e3a05a47c748eda21e05b40b481651ce23d54aa78f928eb30754589445d86864de21ebc3d7016201cc84a43d787ae417c22ac6b9025704cc095854d0b461af4a3c836719ae3aa47804367826647740b0412b87ae0d9c36b847321664c5482f812b2ada40321b3c36702571a34343868f262a47740958d790b46334c69643678eb223b422e845506ce477498a900d14f111563ac83d711da117422a8d5506c629e222ec459262a117403c877491db1d6498a862d11da1d647098a7891db1b843ba918d0cd11d66316854d0eb24e342108a791be608942eb485fa61e176a210c089011e10823acc4750c5a0f5c22a8d5508521d648ee8df28eb34bac53c43d7a12a2a1c2cb864507ae1b5454b887b026226a2324cc870d72425202ac7591f3a015402b83910c911d66a5c8f208ceb119c49e464983e209a41488f210c92188c33045af89b24c8a2b9c25914d635a4a0a45558a722e3221bc6170d2e4ca4410820310223aca144c28913de2a22144cb59032a52e421b828915e9135633c84d48a171a5c29d823110721b7c42486790f1a13566f28e42886f2a245d08e3107be1b54056862d0a9e197422c845d086e492c5bc8759069607dc2f6948889a7133c2ad853908ca42aca2488490f9e057487944078d324d6a19bc6970c421fe43b887bf225e101c147428996d60cfc7b087930f221dc43c29151066e451c144833905b619d45d0816f288e1bd483e82150aa638f219bcf610f2245443c987850ee21fe4139824f04b22e8c19b94470406134c0b78fe30cf219d437986f50c6e) (q (ReplayFast.packedGroup 6 0x1404187901683e3029c0f88c9123be14e44188c050f324c220ecc0a703b223b412c874483b3029c34e91df26ce20c40ec87568e8b029c36c8bb10d9a08240f5444fa3a6113a27ed36f21c9113e227866723be20c43cc8529014e4c24377444f80e6474c3334325a9920c9446780a7059e113c70b807323be20c43cc9299111d113e19288cf2992029c167827302e61b74181835520be1e5441491df23ee17ac63092e1083e4f2a192c0a727861b5c297832504124e849704325814e53241678325089e223c53587450f2e4a62192c0a729920b3c9e181730a5e1b6436e84fd29ca0c9470b81eb049e223c13e909918c10c9635a832d05ce1da48e0805711c224a423c8324863b1b5ca0e4201a47243920f8c5391791079e0568d2882f731d40f88cf2814f08040bd831d1122079c9e188cf02e614bc0538f43232a1d1c31b8f4705ce146c43d8ac0814f532418e86292786233c0b986dd23be44643a388310aa618dc3cc92c906aa144c16580a704220a9a0f3c89127861424a648201119e05ec18e8173032a417c70b85f10d461b0441388250f0a1dec447907f229241b40f394fc9123080448188910ccd240e100817b063a240c448c6d702e605ec48980ad28ba14bca728db51122082c0328d23157d244e0978d78920705cc36e852911fe1bba448c17302f6080418e8035157e197422c86552496019466a894f0a0e22447d68f5e91ff477c41388310f0a1e6492f8355059605bc916924a8b33076c51c431d82e60c742da85990d9b14e4646459982e60c7446780ad0cce1b5c010852f0b3236d4173945d0bc21b2435c86cd0422082c96f46cd8d720b9c0568d7929e64bb22ccc31d02e6233c33380210bc21b342cc890291db14e45e5431d80e605cc2da8a79236226920bdc577040223b434e8b33165205eca6886f510921e144798c63063a417a479c073223123b629c8b3891c30cb417386d723722b0459a896a916f0624240953c914714e45af488f8a722f02326c629054e32e40538a8e84031be432682008ddf14e44d0464d82e614bcad586d727861a2c37c8c7f0a3617e41a5872d135245e416b8cb08bf31a2c33f832d1cfa3cac398420182e62ccc8ce8b2882f714e457e417382e60804ad1810702f61bba19dc6a90dba1bcc42487852af64a84934420182e625749a18ac9225a05ec377905f0b220cecaab417b95921b5c740934282e72b2436b93430a5e505c377807323be20c43cc817314d2555c984912c82e72b2436b93430a5e505c377807323be05cc41291512386435c798417382f6568c567858915921b5c9a1852f282e1bbc31686d9055a080c0b9888f01560a9c691942c82e705ecad18ac90dae4d0c29794170dde01cc8ef882522a220b4403882723e2162436c820102e61f7c31c88a3043219342fc4201805e162429786d9044a08041278cbf0bf20f3431b8d0b1bb1223e9a18ac9116e2f4436b852f282e1bbc03991df104a454441391f10d3a09844518173111e3d74a668ac90a5e55d417f48a38a5e1b644c99528911f4d0c56488b717a21ae4158417b95924d0c0bd8acf111e3dec0b9488f95921b5c9a1852f282e1bbc31c8f3090ab1ad49aa48098d621b2a3d1c8f920c50c2e030808706151e8634395508edb4ba48e5472b840643c2366cc150a72125c64746c99842076c52d46578a623aea301c6a921b1164e2ac91ef0eda4f6a296c88f29cd1476298883d0fce4aba20fc05521310fb62ad931d21550fa6290952287830d6c1fc8d912732026a1c5c43f26310476346868f02390b1e0428d1681e7352cad6401f803e03cc0a9d2b100f2031407c91d91d2d052e354830728de46aa090c14b0c6e04847988c588243052c31b81211e623152090c14b0c6e04843dd81531e1a0fa462d415382964b1c327863702421a9c3dd82e7040601f417f887507162fb462d83c102a64b3c163844725250f0611f82350fbe20243cc9299177d0e2e3609129105a40ac40382350b91054e32782e704b6194c32c8657234a111c17f8875259d052e3dd814b02424a0c28291388297048435387bb013a1b04412915124e604860a98c4307160fb431b81210c72052c622412182a60f041a5838b024233fa1f6c15318860f041a5838b18821784090874719fe311a1f4c6390c2e246a1e0c15318860e2c62085e1024243121c5c12102a6310c1c58e1f267e2dc4110834b20610e2e5f1815318862c7c1a182cf07162dc413e8bb887172f8c0a98c431ec21e548e98829071504865f18019065a286c09081d101462aca090c153114600641968c4700e61b04412915118863f540a98c4300320cb46238073188218dc31c812118890e361968018871747dc623415382a618dc32281e9188e02c43a341e98d62474c0f442ad8162432214fc6f90cc1054e0a9822d188e0a4684a905e82a7054c8e98c47029601cc1484159865a165c36a86b923824b245458e7d00ae4c9a0a9cc4505ce1ae45f191d3188e02c48ef869d104e20c43fc8799052231049b39307163e080c31782ff143605640a942918d722f8c2c794a72792174c58f820304324aaa116c6b103d31be400c86cc82b32ee47d6933d2531054e4a985d31b8a0744559414b988e31042f5812197c6477c4129151104e470c5dc8553067a30fc48f8231184d03a631592f101d252e41f640e981d2) (ReplayFast.packedGroup 6 0x3b40628053272e3d14139922705f20a54921901d05a6408a005c039000e1c643cf87170662484401f805b00a20e4c008811f018a351c4db885d1a363b7c0298d21026e49741f880ff1f5e05140bf86af001646620b4c039206600440628d49032a346c76f81a3034e15ec81e80f702d21402028c01106920142005c79b06b6002c667837f06fa1bec2c4846713160b7c33e416992a236a2028c0510022141a028d03b0022253c1cb903b18660046028903b0022036a08ac9791ee501460089039090a0314819811500a20fc40b4817d9082389a0b4c17d007205a208ac011207206041f881148303004481c903302fa121401c80c529d6389c0b4c03f02d2001a0bec3952069045681980c5022901460289033002240e401c80c509ea28a408ac4031dbe04cc6904051a066004481c8485007212940288393206a0d640be81811c4e00fc08a800683030314420417da06640d41c980c507fe100c1f984011dbe014c690819503463ebc0be91791c4d05f60da84a50072351c01f80070e361c5c198857b207a25e47b984ad02fa558c19e916880a340d48198499002240e41ca8050822b3e2c38c4051807203146a48a170a0a100c76f80532b5602ca008c039018a00440288115291a40f469d831d20d648fc74d41578af240ea08ac051206e06040ab8dc1022906061c9903306b612142529115179a3b7c02283f906fa1e7490a95172069055e0288495093213d408a81571a7501460088039018a10f42308181207641ac27a84fb00a240fc81a8199107e4cbc72581c707663dcc2578745207906660c0903b20d600e400880c5087a118481f805109f613d41e68199016207845198a5d0a76292427d84490ab60fb49ba86370baa1b220ccc3e5022b00e42b4811483030044062843d08c213346e083e723fa4fc41b2849b0dd2133404783c70f5215e481e834d2061055e6ea94ce822f06ec7d740f3871e4232008c0111a923ac2008c6e707e2060481d854b0072352481994e30f023704341868d08e2044c08b81571ee606640088e27009e03cc81f86d1206a175c25581c7948a2c0c5244011872640ec1f88485007e266c38b871924221e7c1be8011103212a42b4903c833340ec01c84dd206a178caae4181890a41ac7139033247a039401f803900e205a681a87190f3e219208ad419207904366d4850681c7038c464809a8073031401c8e27021a3dcc0ae88411e65043601c8e27018a04347998169022a40ea092c0c5022b347c960903d022a0efc0874115818a01f2086c0391c4e031440a403980d239fc0c0811500d205b481d844f1eb2049481e81b902ce3ccc73f810d01ca016c6a4826702aa1aec25284b9097e00e476f808900a6352c81a8d4905f20a546698299203a408c819923f038e4a1a01ccd49021a055425f84b90d763ebc81e80e5007206647d782f903be008481f41df9a923d941b29033078240da08ac06902da40ec2278f59024a059c7998e7f021a03940e092b51dbe261408a84b9017204340348039094a1aec04590351a920be402b935d19a640cc91f827306d233e20e3d23319f104960348e7f024a06060e39030824b0b9c133410f8af640e207ec581207503de3879034818b031481d832501b7160481c40c58e06031419280f70aaa198a062c0c5206a1c0c76f8e2700720c9481c81250e1e03f422787270e9e1d543dc82cb064a40e406d8d470afe3274284810f07ea101481b85211f5e06640da81df2b1a0602087c0db01822b8c04d90a1021d03c6215840308a1031619290390e0640d40788e270e1e03143a2cad520611c3e25284bd00063dca227c44f1c4d1c0e19286ef8d9a40e2333cfaf0a12411c7b94125807201a433383252072030405e8d4924661c14846899b1cfe059c133903b1e66043443a84a50d7612e409283571eca1da2087cf33021e40da366c57b2079199e19290390c4f40d41ca90328b2b3ebc70d8f728aab383c818410f832a06647d7810f1c8114a66628fae8a17260c81843a7874e40fa227ce7f02ce12f44bc8f32864b03ec81180f91fbe389a18ed03b0af240f2133ce271cfe059c3a88f3283b33b449e7417b83aa26da0b9c33d0c3a0dd428540a7814e05ec18181d920be0c940b98529063a2ec2053c267014e113c12c817b059e1e0a227c17b0606076482f832502e6321418e8c9086770b2c658426782e607640bd830320be0c94377831d11d90766192817b03b2099c0bd80a70dba14a437794110d520b3c3c188ad25b9099e133817b06060c9453c86670daa3a02133c17b064a07660ec83e10c4e1b7419d8637123e183c2a9824f235607c693f957a83b305ec19280a725fe3d8496d8a7c82f707c40ec817b064a230436b852f282e4e7c2aa8a79134907c60bd8325014e23040f886d70a5e0b3ca0b855523ee4a7cac441f182f6228a0ecc17b0a722e220bdc44f23a605cc19280a704e605ec03988ed0a5e076436687450bc209643648a97192105ee19281730a5e05ec0ecd1950c5a028c6a98459240225bc2ca80f310fe527a0bdc52f232a029c36e81d903e205ec3ab86cd059e31dc387417b82e60c9445b83e1014e09cc684862d0a5e082463f879704ce398c02a817b0c1e19544b74267830e22dc1f0862d025e21fc0d18ccd04ce4bd43814797864a0f84053827302e614bc71f905900aa)))) (q (q (ReplayFast.packedGroup 6 0x2343b54011a066001c799800d07fa0044713809b1dbe4ac40038f330202002c81b843300720e4c06e90348023461438e80b7007500360059037001a10c481a400da062003481d903d001640dc0038f33018a072c034843f1e324074819804909120d6c06d8e2700b60ebc07280110e2e1c64382879b0f3e0df41fc8edf0112340482082c7106606d40db866681b7001c799800d207640cc244903d001640dc01c80c501b641046758d011dbe022c1fc885702063eba06dd03d03960314034843f1e324074159800b206e17d4819903f206a23742df87ac80d3036c006c00d206a03cc819400da07a003403480d981be03948b38ede80d3045c0059037206a10c41ae800d01b240cc0348061010e031407b92bb055203f4044838b206103f606280d9022e10fc01c80071e6640cc024800b206e40d4218835d001a01a438c80711c4e018404380f725760aa40938f7308c218b41f88edf0846067407e854f115e04da093c1c9252d045e0059037206a10c41ae800d01b240cc03487c7207203b446640f7836a06dc2ca40699b0a002c81b80c500d240e421f846107e216841e840699b0a01a206cd035001640dc00380d91e65003681a800b206e001c7998393001a036625284bd2a2e069c7b9400d801640dc81a8431206600341df8e2701ee40fa034c5a1199d0036819800b206e40e41f980ed206a40fc0068faf038a0bac3e487c72466361418f8ccf1c5a14249fb400da07203b40038f33007200340cb810300923cfa006c00b206e0fcc175400b801a3b7c0038f33033a045c819804900d200e400583f10176389c91f8098801b40d40be84112072001c7999033007200347d78083020606d40cb80d90332060404780c5024d064e303874c81b310ac03080ed0092064a006c199030205f4208903920660e5421580ed00d2023c01c80c5038a0364154897f094a12f47b981b7001906660be84110ddd06060be8411033240e20bec17d207206040ccc4430d9906060be9039206601a40038f330302066425284bd206a3dcc215839519f2069e8c383fc8333066471383ef0302001c4bf81ab0a9215ac0e59030833305f481c86270302001c799897f0e763eba0c0c17d0ddd04960928f7282fb002c03441698a123552079c399207d037645a84af0e921ebc67c4069863a001c79980f31f5e065c81980071e6640ec0798faf020600e4664873d0b0240e406e81c900d103ce06d80f31dbe0c742088521038a0fa401891c881e7055c81e852902ae40f40038f33033a045c81d80690392037439e80f2828b0e3c038413780ba001c7998041018a20d4093c2a9263240c206dc0db207504562158114822f40d481c80071e6601042159033022b100c1ca80e281fb001c799819d0082112401c8f730202026c08a873d024e03f41f88ae30e46133c3cd93b1214240d207ecf73022a1cf404d80071e6604040ce80392066332481d83bf018a03f208ac0071e661c9c57183f9206503f6a4695028137001c7998101033a010401c873707f9002e21e80c5001603f4713400b822a40d408b8717242a0314819903f11ba410404d800b1a81045e072803b800e3ccc01d903500720e9c0384115a06a045471380e5000e3ccc01d8faf099a10f422483cd00720314230839300e2383481987170e0a451490a921101ba06ec67c8f7303923d6208ac43d018a03f61df846081e7001c7998197020600e481d8cc9206503760628d4101ba408c15d903081bb03146a0809b208240d40da808300c210e41e9409b859240c2034c0071ee63ccc08180392066332439c92112ad640d2028d07527da3322008c03f1335002e0e19030800f00e406280510726001c819800b00d2065400883f108223b7c02280991c4e41ac40a903b206a3dcc25580dd01361c9c391922b032206ec294903c81bb001c008800b0822037c76f4099a11a03746994011a07e001c0798edf00d206548198051072600e481a8359002240ec8358e27211a208c38b8273242a3d34820865920460a0413b8fdb00aa4072008d03300a2002c03480c501e640d41ac80611dbe037c81f8045010206541c98039099a0f1c42188151ee612ac0db8011098633147d781050376349c38387430e92487439287af2ac602647a6850904aa41049fa860720390046008830e81e701a400390331a92014c5e681a308321bb46918faf036a40fc32a90230106410407582af0e1a40d2034c00b000e031403484111a4101a6062806902f903c660685e1181501a676f8051072600e48468717207e485403480072066105c32c904111ba40d2005c00b206e001c81a8431207e031440a8e27206600e4072865b1c5a196420b400b9ee640dc005903b01e2013c02b84b68017001c0288393007241ac713903501fa03cca8b8edf0f56105c25b91850016490a07ec007206a10c48358e27207e40cc25284af207a03de81a803901ca196c2858e2c81e33dcc07884ab206903c67b99037206601441c98039206a545c3d387ab0e4a46140dd8faf01e206540d18edf008a037c44240f1807201441c990352a2e1eac8c281bb1f5e004492e400b8346045a003d03901fa40e4062817d02d21b3407b811501ee55240db9033099a01440058007026e3b7a003c039000e1c843e580ed072603c481a413783aa00448718df7007240cc003871f0e12) (q (ReplayFast.packedGroup 6 0x6d68de85e10b0e055451286f9001a288c36a81e11b6a14bc0da910d0c3a285ca0e8cb5213626cc50c8a1d02ee27ca0f0c1b502aa289437c800d1446272c0d783430c3e28842c385e1219644320dac20302aa289437c85a30d2e003451186230daa06d46da8e7d03c214bc4f081a113e60d2c510833d21e209f42d3823f1cc905562d185eb23be05544128831040645443cc81b503c21af40068a230c4621dc43989f320ca4a648e18f3105960b34168843b03720a84073878f0c8616f4808825a82ab477c4129151104e1e1434e800d1446188c01d89cb13e60cf426a8059142e23fc77c403b868600ea006c3310be21be419b8637001a18bc31c8a211676197c2668a0508920d2434381d5136654940ad8729143a055433a8a1886930cdc31b83310c72487c510400d866e18dc19886f910f20d24114862b00190d264e58209140a27cc092c61b024900369a586610c7228849a38d3d23f61ac42c7800c866f28146e48349066e28144f9833d0c5e08a430b86970662549450e85310ab24f621a4c337036a272c1148a05059e15cc4f9433786620cdc4e58a05008e474c4f043378b6a3be2198c3310be22894058887923be209c05187f923e208a493b958b0c2e162415689cb04063acc0778bba8667185c3e94331936617c451280b1140a477c34e88310f320cc494c89f2866328141a285f101620b3c4e594b50452185c866432780663802192c62b0ec9004e009858f1ced046e9cf811a863b14d449c41af8c8a06ba023c6a9008d0bae36b876c85a71a842d742c9a15e3fb2163c5df07750b1629f848e857b00a457d42bb8b364baa159c1c31ec50aae48c80a68553112c1b642998d6e2baa149c393162d0a3e23d84c6851713c4728418da4120632144c215266104567b4894e808b011408a428189ca02fc1ba92f284ef2f7400c886c84cf1b5436b801f298d095630b8fd6849b01cc8ef42298452287a0f8c32719a503f607e906883c3335428741df858a001a0ebc7cf0fc6026206cc0d92af1071e30c90d2835f165c37c8623027606bc33041c18726179c03793831c6d06ee23981f51a52381c0d1953c836f3d841a1828b0f2506d650f8209139506bea60934683574ac4212807c81b74cfc06d403b904e0b3c01d9372834f50340f441a18df2188c32288bd086a19820ccc4f726a5036637c845901b1058627d84f5016e292445081990a9a13140998a5703ea058434b8a5113b6187c28e833f1405066605b84fb1bd5065e0968135266106062c48838827f0fc406740b789ea02dc03980b121a204fc08389bd148627a44fe834118a227f484c824f03e249ca09fc0b700e6060205bc13f279213340cc86c509ea02dc17b81f5032d04fe09f84f5148613340c8c1910d89066609f84f5099a417c36294b9104a54d4521413f827e29e20c0c4fb173d04fe0d0819906660f340c084cd09ea069c3d986c5104e47c43fc93070c2e32fc1018d2b049e407c39789b9136226bc165813e834f1b144129151104e367c0d38617203e49cc4dc41a79382276429e8ab68343066422c862d0b4625bc55f819d8a9613d42ab81330e02335c0fa92fb2296373c6ff81aa8333060426686c5104e1fe40cc83d70aae1a7410193071462542452c41998d8a209c3fc80cf04064c1c51889c10c3a31ec5094181899a1b1427a81810b62065e0c88df914810646a9a88248303188c26686c5104a454427a819107ae06042a688270ff218742ab886d0266080c58a95af1e2a1a3423983b9149906464129151104e34ac1188181a4e628a20beceab1e1e36c20abc63920f221349824155943a288c1e78a16828b4dac52e40098112258400488c2826f1a1c6bf4127a68e197a092c25903d5045e30d8eac821f1a9496e4103946655644e14101a3f6182a07ec6230aba545207bc6b709961c2c344868d12bd03ce1448b9a81cb02c43ba40df8d560e1c25940dd8ba2343206dc221000d03663159406818b33640c189aa816f48041ea91c0813730e42e8845a8133119c0d74071a67e001a034ccd51bd9016e0398051814e3ab2023c343059e4b7201fc62b23a61d9201dc61f104e20b43fc8771066e1d84897828f049a00fc0d08098807300e401d8e9f047e406a01dc2450482388a01cd0b91caa090c7fb4011818e071408e8034801b030c15e959c8017111c1944007801a043c00681b9001640dc0038f33007240cc024801100a200ec1c983bf1c4e40d407280710e0a011a01dd033001640dc0038f3300b63b7c1fc8ae30e4a00ec81a405b80a240d402d8fa1247d016e00880071e6640cc024800d0372002c81b803901b2011c919870500e2545c02d8e26807700440059037001a10cc0dc808700c2036495d4011802200ec713903500b7003425384af024a40ea01dd033247a40cc00690350072001c7998049016e01c438b800b206e10cc32d81911ee600ec81186591c5a40fa008c0b7000e3ccc8198049001640dc01c80111c4e40d491f814480a3055c006401180223dcc00685530016001c799805101fe040c7d781c1208e075ca49815480a300447b9803b2046014480e82b30cb24102028c0111ee600ec8119033001a002c81b80071e6600e432c9041206a016c028903b1f423b7c1fc903f15c61edc46e405b800e3ccc0ca819d05263b7a01dc0c505560abc818901d2082) (ReplayFast.packedGroup 6 0x277435481d521b208fc4d7433781fa047401d42c793e208b44fe89c70c3e1a5c1a4803b1cae0b3c16389dd27be45cc2ad80a709ee27e2163d1d3007508b619b80fd86ba27fc11689f501fa0b1c316803b0df21a941a484cd0a9e0d344fd85590de2212442787f30b0611241b289fd23c231fc5004365869a27ec2ac89ff045a27d407e82c70692133435286f1109e1fcc2c1844900761be409580d91b56003444a8d2e869b08b44fa862d2a4a00ea163c62d007614c41a6823faa4a27ea07ec9ff045a27d4316886b0c6e18e450080fd014e14c41a689fb116e34341f084290e8103f6116823f0fde1fe401d89ff0c6e18e450080fd13fa1b5411689f50df243944e3815b06b908fe4fa863713fe18e4500823f069213342c18449007618dc37c89f50c5a197a11fc5530ab2247c4fd422d93fe0d24266803b0a760da431b8639140208fc006844d01fa27f43e18f89058e0f343ff89f9045a0d9207ec6f901f908fe311803b0df20d24266941f1a0e197c07e89f913ee11244fe855b047d0da629d803b0df20d24266836908921134006941f1a0e27e44fb87f106ea24f44fe43698a7627fc3528349099a00ec1f689f909f200341b485530de23bcc7084369869200ec27c800d0a760fc44ff8365079a1f0c07489fc86cb0d2401d84f713ee13e40068fe513f611e424984ca86930d241aec9af03aa27c21a4c349138e04ac01d91bf13e20d2c4ee93df0af2443a1a4c12b00760d2437485490d9e27ec2ac86cb069645f48884349807604ac8df834b1b3656aa198c1ab0ee908b63f985531c21069e0b08fe0825704ac01d81a71bc605844fe85e1167627fa0d3c12b007600342f381a713fd04ae19889f7033e27f426780a70256280401d822d001a03644fa8619066e27fc2ad863926ea1fc41f983ec866f00fc01d422d80761be419884a50726179c42a822d13fd0cc60cf89fd007627e4a0f800d0bce18ac8e9876513fd067e01d86f9025627dc2f685e1001a394c4ff89f9014e00ec2ad8b3b099a119450086170b121a64353823f08920cc431b93db0fe2361c4068375033e0f344fa89af0c5a238a198c03b0df23dd432f89f50c5e403c72b89f0847f00ec2c183ed0fde18dc3e78f75091627d2095c03b297227f42f089ff023b1ac4643403b807627e48a18a02813703a4671403b940600ec0958a00807700eca5c89fc8077047472f8a030662047411f91df104e47c43fc803b138e026c12a8a0081370cc408e803b138e27dc501823f23be209c3f187cf10d6026c4fd853324b2026201dc9f7140608fc8ef88270ff20824a20803b13e10cc608e8a03047e27d41988a0323be209c3fc8a01260e48ec101855713ed0cc64fa811d140608fc8ef882706620cbc1a5886d13ee0dd485d43318daa27d417382d113ee04cc2a6839d25110b4630e87f90a7e0dd42d48f2c823b280c11f91df104e1fe443589af020e0b9c08e89f5019e18747d38203138e4c1c78a820b042228046eb89fe823b34ac4d78a03047e477c41387e30f9e04744fb85411ede4dcc30b89c71402496444e8fb313f504765018107135e08fc34e90cd08e21aec173886b0c2e187c50089c70daa1cd49448929113a04b40a7818d023908fe05885dd254e27fa100c0730d8107860b08504825704ac2f880b10402078488c420182560cc430b94b5137a0754507412b8662185c36d85f101620cdc09585b505a227f2095c5f1047e04ac1988617066e27549cf820113ad0cde30c8617224e52d45164331847e0cc42f887f901620cdc1a49307040623d41ae80ef014d0d7611f91f1066217c43fc80b1066e0d247eb930704061a543df855706ba251c4fb833d14110d764fa833d140d0d262f880b1047e1a541a4834d1a561efa1a6c53d135d0d2634e86951a56340c3df90cd136e14c44d889bb178a24d219bc23f0ff217c40588331260e080c0958695066e1af44e38557139223f449a4331847e04ac34a833110c627541a484c5014e1efc72b89c8869308fc09583310d2a0cde9778d9f0f7d0cc6198823f0d2a52d4516853b0f7e0cdc4fe4331847e1a54a5a8331137a17cc8cf89fc866352d44fe85f1296a08fc058869506621efc19bc33d141d0cc6a5a86dd05a323fc507423f8d3a17c405892d6825717c482f82730be209344129151025607848e1412b8be21a5430d823f067e1efc05382730ece04aa11fc6951eee47c430d82730d3a17c4058823f049a20948a8886b135e04ac1688d030f7e27dc23991a1098a27fc22a89fc847f17c482f412b8c3602c411f8695025627ec29887bf05a30d0c4f8412b8f0a186c34a833f12b21efc0538ad30a6223dc44389e70c72293426286b90256292a11fc69d0d2a15644e989fb0c360cfc6818a37047e209c3df8ad3126a43fa11fc69d0d2a093435f89e715a63fea0f0c5590d2a367c11f89bb13a607844fd853d0c36209c41b824d24a225644f3423f8d3a02c496b8553016247c4100823f1b3e1a7494a90cd014e4bbc4d789bf1a7609641e68f7b197e17ca11fc6170c3627547bd89d6840302c431c874683c326ec7bb89d2836b178416782090401056619e933a82ab13f47b0400d801a055411480a31df10036502800d1446055411490690df2474c10989e11396011c31b80fc82ab28140068a2310f2055451281e1036a28840d0864502b1))) (q (ReplayFast.packedGroup 6 0x21c288414fa08e1acc38584cb1f3e035474a41479b7e240203bc1a5151a01dcad540afa5d24c4c8e44077810e020404286d7004e01dc66f80af19cd01de01392050dae02b40a382c104e201dc06b83ea828f009c04380851ace4a0492b8d6a827f3c8413782e905fd04c646286a928ad02de47d93df11cd02be98982ea8053474c36480730262470402b82e7005254b409f91d30d9202dc3808147234e02bc67891cf064102dea96867f0d06053c374849b11f202da0a7c62f1b6a3e9424c8ef51345051e0478bf703b628ba09fc2e705f900a60148031224a335a098d3ad1701031e9338c1a817b00240998505232d002e23b847308ea002c0988034815313640c84097817a09cc35e8097018e04fc2a685a3026606c405480cd033a453a09fc0c7017a025c2a682730b461af409982e712aa51e49ce939a818f025c71d80bc812f041c30f869d00e609cc5309295017a025c2d1808f018e2a7c9c2936703762aaa082c9350aea470a063c107049a20c43cc869d017a025c98493672b4245940dd8a98817b031c04b8273017a0d0c19f8bdb1bd102f605e8a78818f29e405e834321de29e405e80730d8a209c3fc827322be439458292a715ed02f603980a70c3e3ab204bc195020e187c1a380731175023e047810700e6187434e853b14c24a52047c6bd011e1d64537408f8c420fc49be8185027e080c34a86df0f7e1e6441380bd012e023c06382cf120e458a063c0cf1d521a6c3608073002102f67b08aa6811f07546098cc7175d012e72f8009002305b40838e8a801700cc314859f04ca01e2004c00905ce0734005801109ea1aec23891151ae23704372805703e6012c12884c1051e462415f8cc10785012e27a847123b609b47ab814f02a2460c2b7401186ce002417381cd001600440c6801d2512161410180bc803b1eec66a87748023002c108801d0022012c23e82f70015012e23892fb00950046008804b0c6a152c1738de10842348c151404b803a11c417380111eae1aec005804b094204b4317808e817b05b47458eaf0559012e23882e700223d5c00e800b0d761bac025812d011f3d9417b80c705464834191404b8012004435d82e70a8a153429784711eae073400e92890b0a002c0f9820300f6012c6f09183017a00840c18461074208a462986472219012e35d814f05de3d9c195401d88e21aec005801105ce3d5c944804b0a96151400e86e90dd6173c17d83151cb24624a46865e803b07cc02b82f7003a3de2025c2e70022002c23884a11b3a0bdc00ec18306d9004600584710dca335458a87308017002c639800b09ea11c424d800b1ae233f400486bb08e21bac372808e80170b9c17f862f05ce1cd48c586bb08e2002c008801d238a4c2a00ec01d0d760b9c195800b0022462c23884c7152612640e586ed261607f49069540802300740c686bb051e2a4c266855306ce08e2005c01d0022002418184a50f8a265c3de804b00ba002c019835726fe49ac0138787257e04143a186ff03c6079440992851039002e39886d70dc211c40a3827522fe01dc18890530016374c39f42758d762a4a0a3c7310d76132c36b86870d7645fc03b831120ae176a00ec1cd031a00241b381470dae1b9413a801d194a0bb213ac68700221cc43ba831504ea1eea0a3c36700121aec238808f0a961e0425e90b1051600443b48315195a348c0a3408f811e0bb2145c54b194907361738d7b05ce1e8494486330426462c2db418d831a13dc655418d89ee1aec71c408f803a2bca045c08f0abd01e630691e90c2100469588a5f00f1002631486d50d7611c417387351d3221f42cf859d011600240e6814f05de0044662818d065649948f3860e831b1b54808936d0c1d022e36a84711d3216742cf82e710fa1cd4314812d2616460c05e80c70192462c0c1929305ee3a9c6b94009a2f61b542388e990b22167c17387350d7624a48ee82e70daa11c474c87350c521aec0c692e722f64bf427a82f5125201ec045808d108e3ce432c810b0a9600dc0048229129a191c145800c831b1b542388e990b3a0b9c39a86bb070e0734177818d0a3217a20e6c1cd12510e1e2ce812d261607360e693a685eb1b5435d84f5093212548bd838700ae0bdc17a8301251224a48378ab11a46211a1c3d17b09322a3435d84950c260b9c39a8928847344d40b6d2631bd5059611c816502d90df628b873086db008486243698b0e178412441f783ee3584150416d82da380a162c0bf0cee0b121b2c6e520f62b6a026c813009a054a1aec4db1c690d061ae84cd01621af44ba8341165a50ec2a894b521d22cf430d909286832cb44ba84cd019a185c1ae80b11d5a43a41a090b686bb029c26686bd09e214ec29884d91452370c7f34353a0b63c44520434d84260be219bc4f709f60e32163c2c7066d0d261968d0709ee006219bc9ad03aa2722163c1db14c508fea658c34845b1a5c632417b82f628220d0c54f151903be1ba833f068206844ca8c83168203bc56c41a1867a0dd46018767067a0d04554412b82560d2401d80fd0d621acc35a86c713fe27744fc855b04424cfc8388353218903f6095803b01fa08b44fe82c7047e34ac37c862f2a4a474c4fd89dd06960684a738d9b14022124763941d0b121fe44fb80bf13e908fe163862f045a27f419b8a010c2e27c434b803b23a6) (q (ReplayFast.packedGroup 6 0x80c3b880af0102021414340ef8ee202bc0408085050e235203bc1310ee202bc0409249010601da06ac003015e1a5406a80fd0a7e040407793c911be0d0c18b40ef81061dc410180ef00ef1e14057808500ed04060418785015e0214a5a811081fb1dc44bb93c9040603bca5a88d481df02bc0408085068622e206ac7b501de1e1405cc0af010602146df8904806700cc001905f01720352019c003015e417c07e8083010a09344138785006503f6001905f01fa203c414824c81fb000c057905f01fa224c0418085020204fc126811b104d04fe001905f0b1e4f2c9d780030162021c042921901d2423a080c00320be18b408085850ce219e410088270f0a16cc0578085228e243a080c00320be03f44498087010a17fc31b81010262209c1264131815e020c042811b8f0a04466df890e8203000c7d4905e81fb021c042913081df021c040861d1b15035e35c811106c600d205cc24d19ba3412057c003017222a403f80ef040602bc07e893714f201cc17382ff1a5a29b408f8129049a249405387110e82209406b815081fb080c9e440af81de080c4a180af104e47c468293c9126d03be05c88a900061af403f8087010a03bc4a180b101fa24dc057882723e24f24a5a80a3042a3c849988fbf211e44c40c4811b112502be057886e81fb4c1c6d98d0481df000ca5c893714f2025c46580b91152000c0398083010e21bc34e824d09e2209c3f18511126223ec07781e7124103be3da8003017222a404380810a760164751861d0462161c492840d07ae03ba057c00309e23594362807311d5000e05780b90005035e7ec892a80ef36fc4634003800601dc45440b983a621ba057c1d5015d02de34b92d2815f000c03bc1db10b900ce6df8914805f133c9a74027810602146df4003800625240ed889e8007000c1968003004e020c04380811dfa02e47e14003804e000c04180870102127c1a5802f0066231c1a18fc71e0a364c0d28087010a1be46bf941d18fe243c5958901122a162429d8d6e8067000c013802f0696127c0418087010202146df878d1f8e42147828d9310a2069401991070dea147c34d86a500ee463a019c083010a36fc3c6833d0aee1b7c30a8da8805f020c04388cb11f623ac19f92690f161e343f388510a2246ac93989310aa6524c49540278006020c0178553004e00cc46588fb11d60cfc934927f235500ce013834b006600bc66285530006020c0438081010a02bc05b8dbf28ae1e2c33986a91d961f9c28a82972a4a23ba057c083010a04c44634027806600bc66286b5004e01fc041808127d604a419682e71cfa3b2495b8e93052900ce0178cc501060214019832d1f6900ce041808506963eda017c085015e00cc01780811dde068c9f5834b211102be00180af1196076c43040af815e224c06b88fb0d62076c07e40d7806602bc4498083010a0cfc19c87891022021c042909901aa186c2fe85fb0b0a18dc90f40d59286076c44b40b983464faa057c02f01ae02bc0d180330d4a1acc041808527d60d2c79e80b91efe057443780fd01aa3c7a06bc02f006602bc04080851dce0d2c0e18e951dca32dc6ba40af815e020c042855b0d4a242478f892a815f00cc05780d5810a420c2df908a815f00cc01780af03464fac1a540af8102021477485c51dba33bc7734033805e000c0409271082a064c9888033015e148c8c786b1112603547858ee10b8a3c0a06ac003034604fa019c0330c02000c0c986f90cc210f419394bc8067182400186f91f9e09a401981011c0100be001802f0326000c017841501aa09bc0ff8ffd1126035c8f580831f99035e8f584150106035c2e28fb081af47ac0418fc481ab00bc00180830102180430480d71daa0354304814f0df21ea48b840d7805e180400180d7053e0adc9a3414f8822368206bc02f0c1218040018083010215ec76980d58df219947e792b8805f020c0428fbd20aa000c0418085005e15ec7dd84111b4255f4abb94d911a23eac7dc8f251f7e38142d28167111901de0d78892805f41540418085044615ec7dd4003805e01dc001898d0102021c0428eeb1e0a473c7ad402f80ee000c040808701ae26349298f048007000c0c28077005e035c06a834f032206a482380af0daa0f6c0a7402f805e064603b90550102021466f818503224ab41a582b324960d7c35a8c78832301dc0c8402f8006061403b802f0d661ad41a581a9208e0672017c185005e479c0d48f631d2a02bc36a90e0835301dc04180811d9500be0c292e90daa00bc36a941c805f000c0c2807707ce3e7c018802f208e37fc0a7c14f033b02047838f031d8612bc2ac8980805f01dc04180811d960c347644003830a01dc041808122fa00bc06080d5038a07244c6925f035206b47608ecf0ad212948cd84f929d6103c6e380031da500be0c28077242e45f4043808119ce26348e48f630a3e00bc349856f031b020404380851dd6035c2238e91031a224a0c8c081010a3b9a0c6c3fb04563b8a0c2c6d70a9256aa03bc62f2a4a01dc01386f91d8e029c05681510f9a06144b38931121625cc19e8699106e186430e89991aee263a0c2c6f90106021c28885590fce213c0c289252356119c6be88ea830b020c04385110fd21e340428dbf03b621a203bc6f900ed0546041808524a2054449881839b7e242a0a8c7e10106) (ReplayFast.packedGroup 6 0x49ec73e87690026003401586810d761ae418c93ab0f76048463f81650932140a015c02b1cfa004c0068941013a41a43f68c7f045214bc08180af164d02760098e7d001a02749e58229021b040c07a409d80260b9c17f927b04b639f4006827f117e02749e48103045100ae17382ff24f639f43b48013062204345f68b27059e105401591fb1a7a35747e4811101ea08a431593cb1d79044684c90690f75043600993c904520034081c09703b62c22015c02b214d03d61d68bed18b62c9c0928bbe81933bec006406980260034044806909ae46a44a740898a0a397c2834069a1da0bdc7e0403785ce0be473e82ff00d2004c00682e705fe39f417c80090a0a135c01b406980260034283894f006f3dc418a81648027004c19680370d121b9403485050a0e397c00484a105ee015a034c013065a00dc37281151b5a2b6c6d18395132236ea01bc03700d233540de4069806e01a44d481bc80d3004c196803702da015c067863500d206f201bc013065a0b9c28285071cbe0024944803700af4f2408140378a0a141c66a82f712f600dc23884a10dd6397c6899347020642b42c8886680271da48e080570222178c277873101920e6c04480f5174e04cc27f8013023503d63b481110e6213bc2f191c101920e6c07a82e7069a02b408c40f580ae2f3407a9341016604cc14e810c8193470406481330222178c8e9850682371aec173870103e1032606481110bc6133427787310ed2046470f82c7268e391414182cf050a474c909850522c625a40094119a3823a2c2f6829281931da48e081110bc613bc39881190192015c689811b0a0a05b428380130012040208dc62d05ce1ad465a9393229904668e081110bc613bc39881331a265074283411199aa1da2081c16d02030b1c04b8e8a81ff42bc0fb40fd88ca156c40240ef8c2e18e40be40bf83a6075450640b9a846122a05ac7351be5022e105822504ca4b2a043c221060640b40e040858c5a153c198916c81070504833855b0cf649f2020ce371d12171474f402d994e18ec02090b3005a23944618cd9133a25c442c896c8083065c31d8ca70b460e4c6b881f50ad22b749ff8d19041e08546f9800125f61bac37480b524b61b243529201266252e466580ff27222d3c02090730c6e376c9ed4041800633a467d8d571b4a36dc020805f043a0d6c1fc93cc80ab015451f816d0d32021c04580850c5204ac50a8feb010616d45198a57016e05cc30e82310f1a128cac6884909aa1ff412080be80ab01540b64085811628547f580b9010a020c0ea89c28173022c2da816c811728547f589db059e022c51f86990172297430d808722e502e605c94b914ad02e60458a3f0172285409589db26121e4c3d282090c3e055429980ee811702e450a812b13b64c243c980551386022c52b86970412187c0aa892f01df04940f586c914a2297412785970eb5022e05c854b00aa276c50a812b114218c46a28203042a083c000812515e204b40458a5c8173285409589db26121e643c982cf1fd628cc31080b914ae035451f80551386040c2a1919f036e19ac127844525ba258c52e40d58d3233da05cca33142a04ac4ed93090f26168c3d280b90a7e28fa05ec34306d102e652b8055138602e44ed4087a1ee01540534083942a015405380bd0b6a295c51f80830d323fac0438a5d0c2e162490d9173048220e2043c0a708b2109c1e68a3f07c2294404391ef061e1f9c953884f19da1b2205ec54f0b6a295c3178055147e003483d85ed014e141c4a78adb22da021c7f584d104d629245408a5c810f2944a12807f83ae2afc3f78d4280ab04cc02a8acd01aa0bec19780bd0266015406a8a151142131452b800d0bda2b3469689db00fe2004ac590e514ba107c36440559142131452b81331466187402a800d06e217b4a3c82031fd614ec8c04055914213142a6855702c2020412f80552a42021c66b82170e82188c03c40d582c2482a040c55710da0bc404040b9841228cc34b8f23142902be1b486c8810f276c042833f025502160018a330a76295c52e85890c2e1a5c44d8821106e1ff43e088110fc2021451f808713b60824a218839144a0de40b08dc1019a29440a294251386040c8b581c70a22102c237825304ae05c4154408794ae29745198085147e185c34b853b106e1f840258a4903c2156c2358dc114a1021629d86170d2e20843fe82310f26121476c923b0482285494c819e81070dd49b28a3281031cd4696820b034d01fe3cc9309025501de61f8569226e44cc0588c308067186c7124027865e001a001c003004e21248e188270af23542013c033015e000c35e8077296a009c03f8133114a074401d407f8fc6000c35e8083010e012c4848d1d03ea242a03bc0770ee202bc04080852792080c0138287118d009e3c2802680671e1401980b8804f009c057403381aa03bc3f187850106021c65d80fd0202044401980af010602140c14033806618a403f83e10416084484d82612a7a358c0e28a81029a2b842b88c49031a0a5430741118f0a02bc0418085028d04060418785015e02140a3808701061f8c65d8785015e02140c18033020204443488e8705fd04461f085472a7a3764705811905fd04060f3803281fb52d4077c7e30066020c04380770b224f2410180ef197603f446988db1b961d6c1618fd281fb))))) (q (q (q (ReplayFast.packedGroup 6 0x741a585e101e6019c80540bd81e6001400681150452048405e801d15d217840ab8b250d2e049c3eb815915f1049e07986f90daa040c8b68a64824304641148b09022a25041b44119800a03ca08ac52f01e6045408c801d15d2046e1a586f91b6a31fc345872d0a36054a08cc3030a5e040c07986f9031e1bb208ac11501e600141148155003a2d6a08ac0f3022a00141144115a1ca139c3fb877b28c62e92086c6cb0da61acc1c64103820603cc37186eb2b55040e31186eb0dc603cca0b810d04521a5c4a086150232208408a87fd0236040c09082cf16362c9491d82411a6904865848bdf17d6082469a411b81e6474c13b80c8823303cc8e98aaf04ee029a08ac10d04521a5c4a0861522e61b7c5848beb0eee2e92086c6eb0dc64e840794103963a0b3c01f40f5803a417a079c03d01e5009e110802681e7007483240e993aa186c52a40d981e62e8a069c0a70f7d0256a5c905e807b52e400e905f000a028c0b640058df2001406c91d3064a52d404a803d0c5604346548102800b474c19280950df2034c074934b088e00142b0857081d3034c8e98325012a1be4a67843f0ac20012069d1d3064a52d437c862b01a603a408c80f4821b034c07ac64f01e9040e04a86f90c5632ca002c095000a00f437c862b08c24cd4a554095a3a6040a020c0950081040e08194b51a7a3e0437c862b0b763deca5c91b302f209fc08685610236549408a812112ca39ba090c08520a2170c889411baa9639ba086c62b2972040ca5a91fb0df23dec8d2810d0b7634f47c08179266a153c65180c8823341a4a5a949a822b4414880808512c9040e31586f90206365a088c0e92935043637c862b026e16ca081c62b0df219848e981d90cd202ec220832529720ca40654087948a076c60640858b8229c202cc30b0b8d00fe0438c07007e0214a5c803f161a021c60380a7180a186c6f487d2807f00fc1018058807f04342ad8bfd0ab22ffc2a98087180e249c0888103007e44240438c07180617743a34111913a033c326854911e20a6c69c410d810e301c01f8c030bca446202cc059296a3002081d3c91801021e0438c0100b20824586862f1412040c2ac8bff2a4a158a081c03f1806474c5af822117520b740a54087807e300c31591d316be2824043810d17c1016601f8c030bc200fc60180590222161c36d85ab0fee20043b188030206301453c8c070df231fc5af8221281e456c123411180b22d7c53c8c070206301401f8c030b0e1b5437c80a7221a187c30e8b0d17de056c550909b175247d45ff4103a60e1fdc3bd8059007e300c5af94631751016602c91d3180d016601f8c030b0e168c34f85dd010a01645f7801d08b22afc441408598022c3430f803f21be300a01fc1030df22cec08e84cd180a28240888be100de00fc60085890bda1f645f780850ac504460818a0923a62d7c086d41f17fa3ae45d4410382063dec6004103980e29e4173810d0ed2040c17f410d94f2043443d824d104e1fe417386b9012e2c342f58927040608449838c0520ba165c95383cd05622ff41698bfe8207301c08682f7020504362f590028207301c8778a79003a249c43d81030892116499b80cf17fe04bc0948ac08207301c331927914f20f1400e40f5824e1982073c4bb0b75035e173808b016902be11085bd0d161a1434895190bc2413a033c209040616f434b8ae916b602bc03386910d160b6c347951916a60cf431795ab0a5e035c12783350f1a1e1436f87930b4e4a64119904281af1a9415082cb25ba18dc31c835116ed019e5ad820915d2080c2de82ff24f62d4c396833d0df218bcad581f70406082457482ff24f61cb4033852f001a2d6c34b91730c3a2db40ad8efa815f1a14359838d05f1027e2de822103be4302001c0030e0d027600188d68113000c907407780064af200ac003002901a600186fe80c7000c073405780061cca01bc003257500ae00192348043000c31f401d802603248e9802b19aa01a400e91d3006e00ac0098cd5082e0bdc006808900c60c4c065401da3a6028c3dd86b9006e1fb40398021002600ac114801d0a9203d404e928a803b00ac8e980a30f761ae401b87ed00e6004c00e800d05ce01dc02b823d000e0bdc04f8c311e6e05ac0449060813f00ac8e980a3006e007404f40778fda4c3c2ea4057a3a6028c3dd805700423714346802b006e007403b809f8c5a45b42a7865d083501de8e980a30f761ae401b87ed00e6004c618802b19aa0224a1f894f1d1d015e8e980a30f761ae401b87ed00e6004c015801d19aa0b9c9d785d310be4a74329865923f2027a00ec67f0d0e175c00e40378056335401b80af0e6100de00991d3014608a40158cd500d21eec02b802b19aa01a4010808903de08447f0802b19aa01a43dd807300420224009800d05ce253c01b82fb1af2330c18a893b1cf6057c7cc403785ee4e94867402b85ce00ac73e82ff24f601dc06b80a30f7600da06bc013019102be37e872c80ef004c0068efb057600ac17382ff1a5a39f44a7850706ca18bc8c58dc5025229b4009887f15820c6c06b8a8702ea01da04ecdc50bad00ae0098e7d00564f2c11480578026003454b810c805700ac37382e705fe39f4009800d00ae08649e4822902062fb459381b50d91015e11f80571a5a3e14283894f0f763dc2015c2e705fe) (ReplayFast.packedGroup 6 0x1ac49718349099a016c05f800f0c5e153c0ed8a2b06ea015a02dc1db146d015e00586f903b62904a19835280a356ac00f9365025d00de01b800a801f002c37c800f0a5e014463f8b43015e00dc5a04051801e02fc7b087930ee2492404880a70266387201bd2e316760cdc053400f809a4fe2005c1410016417c00794b9172a2f4c01b8ff5193d00de0a0800b20be00dc13990990c8a2d3201bc051006e003ca5a8bd280a30504005905f017e00dc0078051296a2e548a18c931cbe3fd46408c9f09c6229a028c00f017e16d46094037801e0504005905f29722cfa007c14114f2002e0a0869d0016003c9b3800b001e050405f8037022e014431d80a680a3003c139814100ae093201bc00b001e186c0a080bf175a24345e98343098a016a007c00f00160504126882723e21fe403980bf296a007401b825500a2221c0408a2b247628da01bc141020e292a007caff1622002c2f88141049a20948a8833d1e62470c31b8639168215e403a893527a604c2005c141049a20c43cc882522a220b440388270f0a01cc181869d017e065400580611622236457f92991e62470c0dc82af01d610ec01080371d0a487400781ed02fe3f8a030c141049a002c03094b9012e015a030c00b028209344188799182e2f5c9848b4280af20c43cc80f4801702fc02b800b015a469c00e400b817e015c72f8141049a20948a891dd00c2002c9398c9680c3489405f405780ae02fc9b2801c80af015ca5a8bd3028201cc02b82e7049a209c5e182d1178d015ea5a80bf028201cc00e805718264d940a64057a96a00743178141049a20c43cc882522a220b440388270f0a01cc181869d0d2a02fc0ca833d25323cc48e188ff01d606e41658637055e10ec33180a708ae1efc010824f265631bc6504021867a451c19c867905ca0b8c0bf87531b1a1fac01080570c8601842e5414d8282283401f8bb717e5006600e8018828f122c72e9272828b133c71a4141983204fe0ed8054826f0dcc00641318db20ccc9c3412f8c5e474c37c8da90d16127c28d93f1295e0b5c8ab412d8d2e187405b917321524604389867926bd049e315957908b248049cf8d530b22396c13d934481eb2f4c07a8b3e81cb35fc63f80e4817f049c05f81db1375049e55281d31419048675b85ca823301bc3ec41178be202c419f8116820f01440ed8c1281eb4c2460940518c2e03d4083811900a2076c55240518be202c434e86c1104e1fe498382030c2e47c412a855728160cf402841198be202c434e86c1104e1fe498382031fa2033c2ab811506ea076c5f9411583b600fa083c5f120be1a7405886c1104e1fe4983820305ce185c3e78107019e155c17f811f17860b145e341078be21a7405886c1104e1fe4983858923e2041c12a8aff134e502a083ca9501eb17c434e80b10d82209c3fc9307040603d434a8195019e040c2978ead233e0d145d6410388b24da4a1640f3811e3492064c8f314ce50640e893a2804f0c0c0838027175e0c0c82f8ff5212a306a03bcc0b175e137c50740278606417c01381d5020e425456f40638c86017e3c787eb00c601dc02f8304804f0c0c2f281070b7a1a8c82f86bd0d824464412915103aa156456b8a7d019e42bc013402d805a007205ec375090d024e63b80972a3d01fe21780e280e31394029406b8a9218d405683dd0845019e909836700ce155c099854d005a0e7a033cc73182204cc2a6802d183e1a5c24b81f51cce2c6460c861f0a39003600e800c80a7156403f4023879e1f92006c0c900e20034011803e801b1534006402380e22d6c354802301e62e9416e806b294e08a4033810301e61624029952517c9014e34c855900a501ae5d280f3161248a4033c11d17d5007e24f801f25523562006c0f317ba04cc83d800d071a3d2c049402380462dd45f4811904521a5c354806b00ce0cf45de406b80462dd407986170c3a315c61686d5282e50745de8547157247d462540678046040c07990d903aa312ca928ab8809b1a5c30f845c804701ac026802300cd01ae03588490c723f52035c04d0c8e03cc00282290d2e013401181150f7e185c033cabb17d60744006404d803a040c079952502422dcc2ac80f3020602f4a92812116e6013431c85bd000a08a42f0858701fe019c36d86a5101a49141e7806b283a2db2090c04d01e6001411480af8bc2055a026c0f30b7a02f40118005045217842c3810301fe549437c8b77189a0884026941d1d8e30bc61d82810019019e033802316ee18e42c580bd022a040c07980052a4a08a45b985e104ba0f3c21b8b6c80cf040c2de80bd01fe008c110800700ce2fac038c1db0019019e08185bd017a03fc110804d004604540798639071a397c002941d0452314c61b930d1d55008e01180bd00ce03cc36a86f902b6007484d8a9d16b645dc5d2406781e6001411485e100461b5408a801d16b60d2c5d29463015e1df45ef80f3000a08a434b86f9020618743df82d10c8e1ca45f0405388ce2012011c6d5017a04542de810301e6007408c82290b0e178437c834b0046080c029822116a60cf4886861d16da45b484d8ab514f62dcc0bb8b6e80a70074857904e8047007407980bd06961be436a8db50bc216f408188f500ce0884057807105fe0e343598023086a413a011c6d500460a840298bcd04ca363c302866480cf)) (q (ReplayFast.packedGroup 6 0x29e4173809300e6093441387f900ca4c1c10182ff23e2185c2c48eb3002600bc891809f01a618d49bf80ab006a044c0cd80a50d7a116406d83cd082632fc127872f05aa01fcaba83d90ace0f2a06dc11f1c16029c00580e11e2e38bc695407f805e45fc9bb917b0a010196009809314f2027c039824d104a45443d982e7158e036c032918d00fe30f40568fad0a9e534c0ca839307e2116464a80e3085e10b437b40e39e12559c071407f80ca02b42a7819507260fc43e2810b08b23b6c80d90152ace01fa06dc0ad0a9e082c68a40d38126093441387f900e618d48c58203260e22640ed8944813f027c53c40a191620ac204fc24d104a45440398f31238645bc31b809e812f149400540938126168c080409381b6024c07880a10d2a025c75280d2812f025c06d809301e2028434a80a70f7e185c80940db817e036c3b3800a81b7168c0498b2b14f2093441480a10d2a32ba049c09301b603c40508097046254c2049ca7901e600bc2d18073012603d60fd8df9001503ce00e8a7881e3209c1268a7881b7028453c8097049a2c2c1188826817f00bc00940a18142093441382e700e6004c05f86db0d7a29846f4869d05a230ac07884eb01b62bdc937820305fe18b422c811f11c61b0c1e6800b2242464c58240db817e37a435e80f109d62984050824d104e0b9c03982d11856153c34e87cf0ff21b7406d82ff14da047c09486c3091a002c23186d729c2353a078c03b1cae2c8a06dca6104064c1c20f8b048143028457240bf8b46004c01780f3016f155c09983a4815f187448b40a1860629e204fc91d001502061b7800c80c3018460f4077aa82098c050407588ce14e41fb406183b6295a028c20b224500f601e85cd00d6474c0028c0b00ea18bc37c805117e236bc030834b0ad24e8c888407580ea00f2028c03d0db601ac5d585cd067e153c58786350df2505ca9291d318fe127c0288c0f079a47cc043403d80d602bc03b803d0102302c34b806b0d52027c043811d03d2303c7ba86170c6e211204fc03d0102302c2c385e1013e0924587409f8442020460585e10b7a0c0c03b862d00d61be407f8a0b1ab645b4aa34077813e2c3c317808118162fc430e803d0d2e01ac8e98b61104202dc40d88070e261f4406d8c0f01e21ac49718b3b017e13341a48a0b00ee00fa078c08701e241e206dc06b23a62d8408e808728c62eaa04fcbf10102302c035809f023a1ac49718b3b181e0d2401f82091db102fe1ba8371007e341c00640afa3a62d8204fc0811816021c2c380f10102302c5f8861d26a200f601e853b17e100f604f803d0019027e01780a6807b14bc03586f90102302c1c991d303d20e341a58b61010e2eac6c1946309921df401e8b0e81030014035407782463c445519525001501ae608805b925a1af4aa48081049a01cc41387f923e201dc605805b007e13cc7518bf117560b9c04f800b007a2c3c12a8ac7015a01ac60785d128ba34dc3ad403d8ff20824872803d010d027e299883b03ae2c3a02dc07700b6302a040ca79181601de35e807720be2d84197862524b6036c04340778d7a552431d84f3296a2c3c03980a700ee52ec30d94b9181d01dea5a8075961e0cfc5d5405baa92168c02d8557005e017c10191df17e2209c30e803d24de021a030c05f182218bca92836723a6002c02f8c110b4600fc1ba80f116c21be440484cd0a59017e0398a7880af17b4006403d8fc61fe401e930700ae303a02dc01d001d015e08e8c1123be20948a886230b2e1b54496809714f22c3c17386b90d26118c06b84f30a021de4635901726c2002a01ed1f10ff21a5c2f685eb001a30443588d07023a00fc0538c0f0c2e34d43df8bf108b23dd43168637289e0f3447185cc802700740094037a7a24562017c4591245009e2a3800a802700f4007ca790026003c0138a84801f1af45cf800e8027003c5b280271cbe01da007c0130d7a003c507833d0075004e00684ed0d7a35444188799104a1dec8a8832f20be17c400789e9141e46ac8aa8355150610ec1578ea101d6017c283809f0c85003e00684ed0d7a0cbc180806f0a0e3982005c00b000a00dc0078013001a00bc2268bf2805f002c37c8013005e02fc316834b0a9e45b40d5872c806f003c609800b0df2283402d803700ad016e009800d00de17b400780bf007e0dcc27483bd0f621fe43e78ea324ee44fc7188c1680af003c5068013001a002c05f838d060221b4037813d007d00de0058bdd017d004e005941f001e28340078c090016474c0078b631d722eb2007c00b000a003c0ed8a4a801f004c007802f16a9004e00591d3001e004c0058aef041205540928b97023a2e62009c00b23a6004a017d1d30015004e05f800b002600341b3800f005e153c05380370c2e22045cc403780161a5c19d958c805f02fc0058013001a0d9c0078b85067a1a5c5be8d5f0c3a1efc37c862f283e00bc5c74013801e0e4c00981db13cd003e007862f060600dc2de80ff0bc208841a5904e806f02fc0058303001e015c31786f90d2e00dc36a811d0e52056c6418c6d0c3a2f54395817280af18bc37c852f1bf6046c68380a6806f00dc0ed8a4c806f00dc02b81db149d015e2c4800b1676133497186b1001e0c0c05f834900a2153c02b941f001a17b402d8a370232317202dcc29069643ea02bc00b1676) (q (ReplayFast.packedGroup 6 0x51c204cc001169d02560008970812700044be408f8002252a046c0011725022e0008bb480ff00045c1407980022cc203bc00118d101ce0008bfa80cb0004562405f8002308a02dc00116d501660008b8c8097000459c403b80022c6201bc001160d00a60008bca802b000455640138a76139405e400fa446002a000c00f296a00543748013001e000401486bd29ca016463b804b1aa2209c3e780370016017c01d9479023e0344992805a80bf00a402c8c771aa2004c00780010422082c05540379aa2209c3f187cf002a1ba400991ff0ab2119c08f803680b3004c1b3800e809700a42cc803e802b012c009800f000218a436a8729002a00a435e91f72a9a3542025c013001e00043148daf0016156438a403b8c5236bc2a4829b11e2008669c8076801f0164025803b0052003c5ab802110621e649848b64801f016401d804b001e004c00a800100521af402f899f17b20cfc8a1808718e655340538e8d22c645542ac86210c6e002c6388c3901b9017e02c804b005247dc7fa88310f323d845d74059809600ec00a802904362d12025c09500770004a5c803b0052000463b804b00e603d2025c029131200ec12688270d2a029c3df8911009618840ed8b12809700a40ed8bf4807702fc0008013297202da010c015005247dc5ce40138042004c014803b011e22aa01dc013019e044400040138042004a018ca3903a62b2a009c0290026049c7454021805252d4745401585220b9c00a8a970001005600086290062165c35c86d50d26118c12680150076012c05380590b2e1ae436a869309020d840458021158101664129151104e1f8c014800b262e14341e692f90e95012e1b085970d721b5406b869280770004018801506c2165c35c86d50d26118c126882522a2209c3f180290116035c05080a700164c5c28683cd25f206ca018d2a7000100865638211019d00560008645273e026a000c0150c56417c00a94b500021ba4297802100620384a5a8a61160a30ac31d854900b237a2018d05f049a35b434e8870804352d4009854f024d000600a94b5002600840938021002a4f24107804b296a000453094b520be0934418879901c235b401d81db224d000615580008043417c17380152792083c02594b50042017ca6c8517198234540d880c1239e00c417b832080bf017ca728021002a4f24009828908be04a47bd92c70cc6039c0d8405fa9ca008400a94b52792012c059828901ca04a41c84021802a4f2400984531982008201dc6bd00764c248094021a256004a00ac01500523a2a00ac01300ca4d9403c8065005200546e68bae802b417c126882522a2017c4168807104e47c43f187cf072618bc35e8029032a02c40108c1d12662fd434e86190aae0b9c01f890700fe51e428d846d0016016c08f81290a922cd47ec913b091a306c2c2837706d611a431c93490fbe171c10e895b0029008612688270d2a0cf43df824d10621e644129151105a201c413878506060654058869d1e62470c94c81db087645bc2bc8ea103ba0b2c16682a1049e439c010405f80521b6402f407980ca0d9c05380650c5e082c82f809300f202340058549232a084413082e70dae093441787f30d7a026422484590b06154ca3581f90d764c6a04cc0650c5e082c1e28093998217bc9b8408d80f237e203fc531005200fc60e809919a22fd203cc029099a0d048d48c7680cb417c0098029049a209c412915100f200bc4c4806480f301e4126882700521a5405389890f7d01e601480e903b6120a032c0290d2a2cac3df805f8a764a8c0828bf480b333440054001814e065c000404b842a4f22014c09300ca0164014868d0d2211d4239807f019e012c314820b00be01e2025ca7900e6093441387f900ca01fc0678203260e20a402c802908e6002c025869519b6216a03fc05906ce024a014ca790096187402c80650126168c039824d0012209c3fc82e7011a033c10185ab1e2a161405491c100521ae403f8ac281530164025861d00e6093441387f9011a019406782030b56161478a82e7162a1b9434986b90f4502362a68557162a54b203fc37d0d25017e04680b48097012c02c806500fe397c02f80a917e101fe03280d3009701642d186bd0126012c53c81db002605840668dc10191016653c824d10521a5403f8059015e18740538f17103502be02c803f00ca01fc0ea8abc80b301fc02c8073049a209c3fc820300ca02bc06d81d50a6d036e032805900e6093441387f9040601fc05780d38ca22a7a03fc073049a209c3fc8059040601fc057930700ca034c5fc81db1461034e02c820301260844105807f00e6093441387f9015e01941c280ab904a45446fc800b0a26154c8e140a583b604aa02cc09300ca033c47a824d104e1f3c03982e705fe29b415e811f014e029436b807f05a20e1424684631a9e029c12688270f9e01941c2849106f61234234867b0ce619dc23182790a921af43c28059015600ee0ed803a80b31424126882d100e209c3fc8073007a2fdc35d892917f24c1c8908639040a0162055d1351fc6076c2a9816f1c3228a203fc065049a209c01f80ab067a01fa055c1db13ed0296005807322dd027e93c819b054d01fe11893c680cb29e4126882723e21fe4039809300260b9c017809f00ca01fc9b287b280ff185c2c4930704060bfc7598df680cb) (ReplayFast.packedGroup 6 0x20f400887d5040600da005c0290c5e02641f8853f001603c405580d50f321c4c019800106ea00ec02f80112436080c02582e700a20bfa025c23704824a6402d86a929f900ee014800b07e200cc000810106ea026429f80f10156101c3e086e920ba0f342048449027500ce10990690065002e014800b00be00ec6bb80008077002c02f853f0d3202641ba803b067a101c06a87bf107a1ff43c688490faa0ad40589099049e012c8a49273254e0232025c59701d20b9c95386b90d260c3c7ca403b86ea168c005805f005218bc07486ed0132023c01a803b0162053c15a80170ffe02ac3ea848b00d6008607180208077417484c86b9259900d61ba809900b6436c84a80b0801714fc1f8802901d217c4019800106ea00ec047800b0406082c1088d351db2028c3fb87ff015645443bd87d5006a016c35482dd01ce46ac18480b1001f154c09c800f01b900d607780e905ce1aec02a84e50922047c0af803523724adc05893c1012d002e014803b011e0fc42f8803300020dd40748059029e002c69a8ed901461fdc05580ef22a21dec070804b05ce146c6a7405987e217c401980010b120dd491d8eed0fee01ac8a8877b00960b9c17f8055023e1394936404b80b6511c35482dd01ce0c1c37980b1043218dc645400b805200ec04783f10be200cc0008375029e08dc12082430096016c0a382dd029601ac2a986b701de54ac005404b81d218bc17387690a360bfc02a809f09ca38ac7248e7b044a089cac182d70a02054407b403b80520fc42f880330002026419e840701aa1ff43cc8ed923da48ea01bc2ff00aa047c2728490806718bc07c4029817a00a4054862d013200ec01f8699006e0004053883d106e1f9c4058f7b01621a94019805f0b22164c07a4033806609640454037816a00a4054804b00be00dc048803b01160964316854f014e017c78983cd0845012e01f8699007600a4054862d0132029c1b480b120ba165c09e810a806f162401d8209007e00a431680990116096414687730ede1fd440588170bfa3bfc09b83cd0c6e116416c882a805302d404c8113015200a401b862b016638247c282890eba02fc0b7866c806f000405789870002026401486a90152029c3df86df0efa1e4c3c6804b1ec245cc03c803706ea53f411d812c809702a4045803b28c62564abd80b1235e017a014c0a10d32261c049804b005200fc02c862b05ce52e47c2805f04060492050c0a9015a000405780a7014102be025803f014e0132056c0a90c5602cca5c80a71c123e1402f80a10406012c0148125007d02860ad8099107a1f9c3ea87bf0fb61e4c088930900b6015404780730132044c05084e5071203a405f80ad0002004e1048012815b4d749e440a180aa00f427986a708ca43cc0ae855b0969026605680af0132028205fc0bf0eb903e610682130b6a0bb447440e38d7603bc1738211125204a405f91b4804303bc07180ff01f20082071c0f1012e002c0838105004102be05681530c3a18640008d7700bd02b605780010c2e017c07180ad150626d2056c0e30039014e2a78053015a042c211412788b20f7a071c0af0002187c0718111817a00ea071c459157e02d2057d4b900be186c0718103003a4fa40574103a96a049a071c0e30a9e040a07ac10b19c6164430882c31fa616e2079c16f01ea04440798034817303c437640a3807e00f405c8072805b009c085841a8023060402f4009833200b4004832f10da0042016c02d0332028a016c19902c90026004802d1bc60072016c02d00130074639847100121aec0ac813502c202d20b2cc73016905862fc8cd31cf9057e05f82ee82b335c400e4099a9720262089c0f10a9e15340ac815f017a01d601f80730d32044c03a415f8ab203c20acc15902b702f40454159815205642da800082b3153c19e80730a9a00fc078810106ea015427287e5079a0f3c82e805e820302c408080b482af075401f41018bc2161c078854f0a9a054c0aa8101005105560a986a50c3a1a5c86c8ced067a212401f87f91cf1054e05e80728227139402a41018502015207ac0f502020442029c5310226014a0a8c0f901fe22ca028c05105d9028e05180b4829f02c42f08000829b076c01e408389b6020a0a0c5e1172104fe5b381db13d504f641b87e10b2647bc35283cd20ba02c2098c39306fd00361c0800c825f0e0c006412387560032036c06d001904761db800c80df01bc006411b8bce003208cc3a90019045e1d8800c82271384006400b8a4e002a088c52b0015042e1f0800a820f0f8c0054105830e002a080c3e5001503fe2b2800a81f3159c00540f588fe002a079c481001503c62a4800a81df11e400540e98dae002a073c5e101dd039619e827c818b115c06240d9899e0362071c005014502ce84b80b281c3006c15e40dd9eba0a6206dc57d1115000e02e800281b314e43f840d7899e0fb204dc5530136156c73a803c81771a645a28c1b18e20d0ca2f404f81f245e405d8cc1009e12c2069c3710019033e0cd80bb0839033669a940906390326226800c818b192c32f40bf8312002a02fc0bd00bd01860e980548003000403040bd800204fa016c0010059019e0008066816f000406c40558002015205ac00102d902ce00080c48163000436440af800229d2055c001153502a60008e66814300045a4409b8002)))) (q (q (ReplayFast.packedGroup 6 0x4ac0788027240e5632005c0a70c2a18b431780a50d2e117419e958d1042076c3fe89cf13b2002c4e64041809a18dc0098063005e00fc053834b00961aa402e86150c5a18bc02086970ab6051c6159246802f04dc00b405d80c600bc053834b099a014c02586610cbe11240008e350cae1cb401e80ef00ca0ae49969335004e01c2026c063005e029c31b834b099a425402580130d5201345078baf045a307475c8ffb007a2c4c032862f003e197c37684491d16195c078404d8c6e1aa4026805d067a029202ec1db014e012c670845d0c06275474580e901e236d2026c04b0c2a197c224800103b6075432b872d017226f2009d3d50c6e000c09f909500c600bc05386970096004c33082cb009a076c4f6812b0c2e5632026c04b00c600bc009865f0892029c266834b1c6a010601e8065005b019c00bc05721f5004e05386150c5a18bc572801713be00fc5ae801315cd005e02681db1389003e0ab8a908007008c00b86390006431c00740178696012c2de86232b220212007c0030b7a18dc0118b6913be188c025865f2b221124000800f00ca01ac01e8b5d09b614ec71a400f80de0102001c5bd0606000c1a5801b0442046c8278d61215e0bca006c06f1ce1000e00186390022003460e86970b0e08845d982dd001d0036181807d0111000e00b86390c8218dc35293df1ec2139c11082cf01ca1e543af877f0ff65184182866f05be0b8402e81bf00fe44f41258121040e12bc016806f00da0034001402d807601ac016407f9ec21e543bf94610cde1e448a882cf01ca139c025811b00ca01ac939802d802215b464d8c67005a14bc22e40178c72005c03f8b0501130c0c311804b0b7a18dc045401781120c0c31c85bd0096005c31795910442178401a904e80fb012c317807c802f18dc00b408bab22198432f80fb1a7e021200bc3030b7a08842f0808b0c5a188c59789d903a2005c5398b37026600bc8cb408b80965644330865f209e03ec69f4089802218e431b804b00fe2d1c311866105960394580407f809618bc181807d8b7a56441a5808480cf002401d8137007d003e35283070efa1c4c0a4885108c6003c0338553029501ee03d807d0232048c738407d9cd6045c885407ba1ea399408e90fa803b110400e85d480ef03c403b404f807e04dc0408bf48003013c0004079821a000203bd5ab000101d6683800080e750740004071a82e0002035cf750001019e930800080cb1584000406396760002030d1bb0001017e27c800080b71b2c00040598d6a000202ac6b30001014e358800080a313ec000404b8df20002003c2f7000d001600080430df200145c3861f0c2e18745768b8b03422dea021c15714fd00de0218035004600dc28b804a808700d402190a31cd609148854043806a00dc01191b3006a010a01dd41f000100de01b9005209208dc885403780460d2c80280370bb200ea025ccc102f2476482490a30476442a021d0491cd608f4885403ba146090488540379cd64014121910a806b008c1a54003811204bc001403380120062017c001001213ec00cc019000d00b66de80008053000400383370029008e8e98000803b000411792c50d1a487a003c00123a60d2c00390c5043208dc11d83b51ff205e48484007800e4cfc971800080370c0400092b1003a0d2c00c8cd5135249ec03d807d1e362254359801b018603040c582ff0d22369cab08f271fe6010c4d64021807e076c0bd401580021ba408680010dd61ba400a86690d961a0c49f918d0791005600086e90da6002400c804f078d0046002800180aa076c00880730002002401e853b002a207c0648e34802b019c0004011816a0004017800902662b3400c82fa801f49cc01e400ba476090476c400182b602d402a800b0052003c4c380010132029c008814d002a00fc038814700e5005619e931e8023029c05a80550132044c0058029001e261c00080110596008419e8015007e4a9c272807100be01cc1ba80228043029c04c87bf106e20f43c987e10faa4a640104011816a01540058029001e004405380990226261c00a8837107a1f843ea81db004300fc2728388802b02c40538001067a00fc0a7807102a9004600880b500aa002c014800f00024a9c02f82bb18be492ca9f8203002a0cf42ac803f019a01ca00ac0990ab2076c03a40118052002c00789870002026405e803f00b6119c2ac82dd0c061aa4402858900be00d400a400b8052003c000800b017a00fa007d3e90b6a00cc081801c8017002c34c8029014e18bc04c800f0be2004400a87bf106e1df43f7884924a200848b982cb01d60a8c016807f039e036c8d5930528c60b34aa18062805b17c401380b7021643c4836820b042203ca010c07300b6026c8d54015805218bc055833d00e6049c0294011801600a400e803b003a003c00586990052029c04c87bf002201cc22c810b084e02d2008c01d0c5e004422c802c8023212404a81d524e6019403b8113004231fa007c00b0052003c09b80bd00e6116455f80610029003e02f800b0d3200a40538099006e003c3df801124361df43c9804a801f017c2c4869901d202ac19e811329ca01cc02d86a905ba039c07e80b100d603bc35b91ad0406082c10888170fee45443bd91ab001e0c2201bc00b0052007401b803b81560cf49b28072806f0b9c34c80a70132) (q (ReplayFast.packedGroup 5 0x2200ac01100fa008c00480150026290a00ac64900fa0044011800900ee004c4f28a470d52185c03a4013800a53d406b400f800a004403e805f0026014403280550c921a9c2ad805b00e216240118009009a1bc41f6880d008e212422483cd00ce1f8c213801908d60172006c00909a5002e736806100b20d2a002c00500460044005800d141e2844095801513bd003601a801b0e5a00440068073009e01bc732400b8046007c008803f001604dc0278a0f0c5a01b4006400b802200d400d8e6521f601bc02b8a0e800b00d400d8023000a002c133807b1a26007499a80350036008c179911b0195002e00280230c9218b400f806d00220084017807d001a34ac7458eaf026e015c64c4005806a006c002800b0e5a18b4036800f001b004400680571d15003e0ea89be8017003c005400d806a006c006400f8236004401a801b004600a4007800d13d1003e31681370b0e046c01480030d4a00d400d80230e5a1bcc0368849109629dc3fc87fb021e4a3c2d6400b806a006c011872d002218b403680430016003c00ac0030029001601880410022046c01186a500061bcc0148849006601ac00287f901a636c2020c031002200d408d8041026e43ea020c11b005200d400d802313d22dfc03780811cc900c601a801b00620194008806f008201e47324031804600d400d8699002200c4732806f14a627ac51780090d52187429f807582560cf44224031810201d200ec0530039002e0058030809f002c027400580160012021c00b0085008600580208097012c062407d8016029a03cc00b16a101de0058ce080eb002c94d40718016447a036c04b22d900fe005803e80d7002c5bd400f8016003a033c00b139d01960058a3a80bb002c513405b801628f202ac00b146901460058a38809b002c4f1404180163222019c00b170d00be00584cd18660154030402da56e05a2014c00304424c14590884b0cf239ca00cc0e900ed005e0058b87010631f200ac5e10b0e1ab2009c17b001700cc02880150096016c341849a8013004c001800b003218b4317801714a602ec64480090106021a00bc0190dd6002c00980030d2e005c01d8029005e01d4341849d02661e8a014c003010e029c31786150d52000c57b9358803318dc0018013001600a200bc0190696002400b8115147500a60638029014e012c1a5802d0076197c0438449028a0d7451d402d8052029c34b804b0d52006400d872d0dda01e4330865f099a0b2c224805d005900a60258029005e37ec030400b8096004c354863700c64254266802f0696029c02686970082002c330865f05961124000872d0dda01760ed81d50cae) (ReplayFast.packedGroup 4 0x3e0088007001a1aa4005800f00064c140238001006e066c52182211096275416484cf0ab6075406c87dd0966011401a8ee0801f0044529400d80760012005c0050022008c00580510076005a005c00b00c600fc2de81db099a003c01f400b801601942f0800c800f00540ed8006802b0014003803b007e007401e4007800e018c2668014803700140088023003300ec00b80050076002600e814c800f001400380090076021c00e800a8027004400c400b83b600fa004c011000a001c01d808700ca133c0058015001201640304007800a000c0038013001a00ec005801e8027001400880070006178401d80511486002e03e8012800f00140088023004200ec00385e1028200740194007800a002c00d803b0046001c01a953b02ce3d52003c00b005208d41d180071c4100a6002803b0052058c7be4029804654ec0b38f3a8043002c1108003260a212c3bf81630609006e01180031ac242bca9c8038801b008c03280290099002e0028bcf00220014005805f0036008401f800d007900860ed801a803b0044006c0230019006e0058015800a004403e805f002a00fc00d803c802b0014008807d00be00540018023003e004c028801d0099007e00880231486279400ec5e100510056008800500fa017c0078015010e006e00980198046))) (q (ReplayFast.packedGroup 3 0x291c3548047204e2744127862f26e20a92000c007000a018c3248053000218b4a1680cf00961b940168026802f001c000803700260044006800b00fa1a9c2ad846521560364a24884910960dec3e787dd01a2042425981d5004900560028007033600ec006800b010e051c7628a2f10a61e8a008c0050016133427284cf00c600ec007c01f010d0036011800d001e00444f4400f80220064002400d803600445078011000a0034354800b00fa003c2de8063099a19244448a4314aa156c93981452afe3b1407681cf1092212c0a187cf23e21f7482d84b300920c7c1ac842b0f4e48cc3cf8069005604c42c6863d0bed) (q (ReplayFast.packedGroup 2 0x400186a5000a00742ad846521565124424884b0bc21f3c3ee87fb01a2037c75585c913be087c0e781dd0139001600280010b7a00ec0a6800e8003001401d800b0012001c002803b004600340058017007a004c00a80d903360dd4503928d0001005e00280070076008c006801303360054324801713ca) (ReplayFast.packedGroup 0 0x2c00680230022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35346 : (runProg 6 (evenMask 217) (s35346,get4 s35346 0) p35346).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6157 := (m.poolC false [9, 46] [57] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 46] [57] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6617 := (m.poolC false [33, 46] [57] 0 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [57] 0 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [34, 51] [57] 0 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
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
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h16 h20 h28 h31 h48 h63 h64 h76 h84 h90 h93 h94 h96 h98 h99 h112 h116 h120 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u26 := (R u90 Z1288 90)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s35346 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3783,(R (R Z7532 u31 31) u99 99),(R u1 Z4 1)⟩,⟨Z859,(R (R Z4822 u76 76) u93 93),Z859,Z859⟩,⟨Z1936,(R Z5611 u96 96),Z1936,Z1936⟩,⟨Z2755,Z6761,Z2755,Z2755⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4012 u76 76),(R (R Z7652 u31 31) u98 98),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1088,Z4957,Z1088,Z1088⟩,⟨(R u121 Z2128 121),Z5762,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2955 121),(R Z6863 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4379 u93 93),(R (R Z7779 u31 31) u99 99),(R u1 Z389 1)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5229 u93 93),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R (R Z2291 u76 76) u112 112),Z6180,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3320,(R (R Z7001 u31 31) u98 98),Z3320,Z3320⟩⟩,⟨⟨Z623,Z4591,Z623,Z623⟩,⟨Z1768,Z5459,Z1768,Z1768⟩,⟨(R u48 (R u16 Z2472 16) 48),(R (R Z6533 u28 28) u31 31),(R u48 (R u16 Z2472 16) 48),(R u48 (R u16 Z2472 16) 48)⟩,⟨Z3579,Z7232,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3840,Z7572,(R u65 Z24 65)⟩,⟨(R u20 Z926 20),(R Z4844 u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1974,(R Z5645 u96 96),Z1974,Z1974⟩,⟨(R u62 Z2792 62),(R Z6804 u116 116),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z287,(R Z4044 u76 76),(R Z7699 u31 31),Z287⟩,⟨(R Z1124 u94 94),(R Z4981 u96 96),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2187 u98 98) u122 122),Z5824,(R (R Z2187 u98 98) u122 122),(R (R Z2187 u98 98) u122 122)⟩,⟨(R u57 Z3021 57),Z6884,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z444,(R Z4427 u96 96),(R (R Z7813 u98 98) u116 116),Z444⟩,⟨Z1388,Z5252,Z1388,Z1388⟩,⟨Z2336,(R Z6256 u28 28),Z2336,Z2336⟩,⟨Z3359,Z7049,Z3359,Z3359⟩⟩,⟨⟨(R u16 Z667 16),Z4680,(R u16 Z667 16),(R u16 Z667 16)⟩,⟨Z1825,Z5497,Z1825,Z1825⟩,⟨Z2556,(R Z6612 u98 98),Z2556,Z2556⟩,⟨Z3635,(R (R Z7276 u99 99) u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3878,(R Z7596 u28 28),(R u1 Z40 1)⟩,⟨(R u20 Z983 20),(R Z4868 u76 76),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u71 Z2013 71),Z5674,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u63 Z2843 63),(R Z6822 u99 99),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u71 Z320 71),Z4114,(R (R Z7737 u28 28) u31 31),(R u71 Z320 71)⟩,⟨(R u71 Z1169 71),Z5006,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2236 u99 99),(R Z5992 u28 28),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6901,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z503,(R Z4454 u96 96),Z503,Z503⟩,⟨(R u62 Z1510 62),Z5287,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 Z2367 62),Z6400,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3422,(R Z7119 u31 31),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z742 71),(R Z4747 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1865 u98 98) u99 99) u116 116),(R Z5532 u93 93),(R (R (R Z1865 u98 98) u99 99) u116 116),(R (R (R Z1865 u98 98) u99 99) u116 116)⟩,⟨Z2620,(R Z6704 u116 116),Z2620,Z2620⟩,⟨Z3675,Z7347,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3983 u76 76),Z7619,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1046,(R Z4923 u93 93),Z1046,Z1046⟩,⟨(R Z2078 u112 112),Z5712,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u120 (R Z2926 u116 116) 120),(R Z6844 u28 28),(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩⟩,⟨⟨(R u7 Z337 7),Z4232,(R Z7756 u28 28),(R u7 Z337 7)⟩,⟨(R u57 Z1251 57),Z5043,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u48 Z2253 48),(R Z6068 u31 31),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u126 Z3195 126),(R Z6962 u31 31),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z550,Z4508,Z550,Z550⟩,⟨(R u1 Z1678 1),(R Z5434 u96 96),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2412,(R Z6456 u28 28),Z2412,Z2412⟩,⟨Z3512,Z7158,Z3512,Z3512⟩⟩,⟨⟨Z811,(R Z4801 u76 76),Z811,Z811⟩,⟨Z1905,(R Z5588 u96 96),Z1905,Z1905⟩,⟨(R u20 Z2670 20),(R Z6741 u99 99),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3733,Z7496,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3792,(R Z7536 u31 31),(R u1 Z12 1)⟩,⟨(R u20 Z877 20),(R (R Z4828 u76 76) u96 96),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1945,(R Z5617 u96 96),Z1945,Z1945⟩,⟨Z2764,(R Z6772 u99 99),Z2764,Z2764⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4025 u76 76),(R Z7657 u31 31),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1098,Z4964,Z1098,Z1098⟩,⟨Z2151,Z5774,Z2151,Z2151⟩,⟨(R u121 Z2959 121),(R (R Z6867 u99 99) u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4387 u93 93),(R (R Z7785 u31 31) u116 116),(R u1 Z402 1)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5235 u96 96),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2295,(R Z6196 u28 28),Z2295,Z2295⟩,⟨Z3326,(R (R Z7007 u31 31) u116 116),Z3326,Z3326⟩⟩,⟨⟨Z632,Z4604,Z632,Z632⟩,⟨Z1787,Z5468,Z1787,Z1787⟩,⟨(R u57 Z2512 57),(R Z6560 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3594,(R Z7253 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3860,Z7582,(R u65 Z28 65)⟩,⟨(R Z964 u84 84),(R Z4850 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1981 7),Z5655,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2807 126),(R Z6809 u31 31),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z291,(R Z4071 u96 96),(R Z7706 u98 98),Z291⟩,⟨Z1129,(R Z4986 u96 96),Z1129,Z1129⟩,⟨Z2196,Z5858,Z2196,Z2196⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6889,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4434 u96 96),(R Z7827 u99 99),(R u90 Z472 90)⟩,⟨Z1392,Z5258,Z1392,Z1392⟩,⟨Z2345,Z6272,Z2345,Z2345⟩,⟨Z3378,(R Z7060 u98 98),Z3378,Z3378⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4704,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1830,(R (R Z5511 u93 93) u96 96),Z1830,Z1830⟩,⟨Z2581,(R Z6632 u99 99),Z2581,Z2581⟩,⟨Z3645,(R Z7290 u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,(R Z7600 u31 31),(R u1 Z44 1)⟩,⟨(R (R u20 Z994 20) u28 28),(R Z4874 u76 76),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z2030,Z5681,Z2030,Z2030⟩,⟨(R u120 Z2855 120),(R Z6831 u98 98),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4200 u93 93),(R (R (R Z7741 u28 28) u98 98) u99 99),(R u71 Z325 71)⟩,⟨(R u71 Z1175 71),Z5013,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2240 u99 99),Z6008,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3116,(R Z6922 u28 28),Z3116,Z3116⟩⟩,⟨⟨Z518,(R Z4463 u96 96),Z518,Z518⟩,⟨(R (R Z1600 u93 93) u96 96),Z5301,(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R u126 Z2384 126),(R Z6412 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3430,(R (R Z7128 u28 28) u31 31),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4771 u76 76) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1869 u99 99) u116 116),(R Z5547 u93 93),(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨Z2635,(R Z6721 u28 28),Z2635,Z2635⟩,⟨Z3691,(R Z7367 u31 31),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z141,(R (R Z3995 u76 76) u93 93),Z7623,Z141⟩,⟨(R Z1070 u93 93),Z4927,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u57 Z2093 57),Z5723,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u120 (R Z2930 u116 116) 120),(R Z6850 u31 31),(R u120 (R Z2930 u116 116) 120),(R u120 (R Z2930 u116 116) 120)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4318 u96 96),(R (R Z7761 u28 28) u116 116),(R u7 Z341 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5210,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2257,Z6089,Z2257,Z2257⟩,⟨(R u126 Z3202 126),(R Z6975 u99 99),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u16 Z559 16),Z4524,(R u16 Z559 16),(R u16 Z559 16)⟩,⟨Z1714,(R Z5439 u96 96),Z1714,Z1714⟩,⟨(R (R Z2448 u112 112) u127 127),Z6476,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,⟨Z3522,(R Z7168 u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u1 Z825 1),(R Z4807 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1920,(R Z5593 u96 96),Z1920,Z1920⟩,⟨Z2680,Z6745,Z2680,Z2680⟩,⟨Z3741,(R Z7503 u31 31),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3806,(R Z7555 u116 116),(R u1 Z16 1)⟩,⟨(R u90 Z907 90),(R (R Z4833 u76 76) u96 96),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1954,(R Z5623 u96 96),Z1954,Z1954⟩,⟨Z2770,Z6795,Z2770,Z2770⟩⟩,⟨⟨Z247,(R Z4030 u76 76),(R (R Z7688 u28 28) u31 31),Z247⟩,⟨Z1103,(R Z4969 u93 93),Z1103,Z1103⟩,⟨Z2162,Z5784,Z2162,Z2162⟩,⟨(R u121 Z2963 121),(R Z6872 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4400 u93 93),(R (R Z7794 u31 31) u116 116),(R u65 Z421 65)⟩,⟨Z1372,(R Z5239 u96 96),Z1372,Z1372⟩,⟨(R Z2319 u61 61),Z6216,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3337,(R (R Z7020 u99 99) u116 116),Z3337,Z3337⟩⟩,⟨⟨(R Z650 u93 93),Z4628,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1791,Z5475,Z1791,Z1791⟩,⟨(R u121 Z2538 121),(R (R Z6576 u31 31) u99 99),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3614,(R Z7262 u31 31),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3864,(R (R Z7588 u28 28) u31 31),(R u65 Z32 65)⟩,⟨Z969,(R Z4855 u76 76),Z969,Z969⟩,⟨(R u7 Z1990 7),Z5661,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2815 126),Z6813,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z295,Z4079,Z7718,Z295⟩,⟨(R u7 Z1141 7),Z4992,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2209,Z5956,Z2209,Z2209⟩,⟨(R u121 Z3046 121),(R Z6893 u98 98),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z484,(R Z4439 u96 96),(R Z7831 u99 99),Z484⟩,⟨Z1455,Z5266,Z1455,Z1455⟩,⟨(R u62 (R u48 Z2351 48) 62),Z6352,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,⟨Z3385,Z7096,Z3385,Z3385⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z4738 u76 76) u96 96),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1834,(R (R Z5516 u93 93) u96 96),Z1834,Z1834⟩,⟨Z2586,(R (R Z6645 u99 99) u116 116),Z2586,Z2586⟩,⟨Z3653,(R Z7323 u31 31),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3886,(R Z7604 u31 31),(R u65 Z64 65)⟩,⟨Z1025,(R Z4881 u76 76),Z1025,Z1025⟩,⟨(R Z2053 u56 56),Z5693,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u120 Z2907 120),Z6836,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u71 Z329 71),Z4208,(R (R (R Z7746 u28 28) u98 98) u116 116),(R u71 Z329 71)⟩,⟨(R u20 Z1199 20),Z5019,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2244,(R Z6024 u116 116),Z2244,Z2244⟩,⟨(R (R Z3121 u116 116) u122 122),Z6926,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z538,Z4478,Z538,Z538⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5418 u93 93) u96 96),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R Z2396 u112 112),Z6425,(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3446,(R Z7141 u31 31),Z3446,Z3446⟩⟩,⟨⟨(R u16 Z770 16),(R Z4775 u76 76),(R u16 Z770 16),(R u16 Z770 16)⟩,⟨Z1893,(R Z5555 u93 93),Z1893,Z1893⟩,⟨(R (R Z2660 u99 99) u116 116),Z6725,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3710,Z7383,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4000 u76 76) u96 96),(R Z7630 u116 116),Z163⟩,⟨(R Z1075 u93 93),Z4932,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u121 Z2112 121),Z5738,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2939 57),(R (R Z6854 u31 31) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4348,(R (R (R Z7769 u31 31) u98 98) u99 99),(R u71 Z361 71)⟩,⟨(R u90 Z1316 90),Z5216,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u48 Z2261 48),Z6116,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6983 u31 31),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z603,Z4548,Z603,Z603⟩,⟨Z1724,Z5445,Z1724,Z1724⟩,⟨(R (R Z2452 u112 112) u127 127),(R Z6496 u28 28),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3528,(R Z7213 u116 116),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4813 u76 76) u93 93) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1924,(R Z5599 u96 96),Z1924,Z1924⟩,⟨Z2719,Z6753,Z2719,Z2719⟩,⟨Z3760,Z7516,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R Z7564 u116 116),(R u65 Z20 65)⟩,⟨Z917,(R Z4839 u76 76),Z917,Z917⟩,⟨Z1966,(R Z5630 u96 96),Z1966,Z1966⟩,⟨(R u62 Z2780 62),Z6800,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z268,(R Z4036 u76 76),(R Z7693 u28 28),Z268⟩,⟨Z1114,(R Z4975 u93 93),Z1114,Z1114⟩,⟨Z2175,Z5794,Z2175,Z2175⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6878,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4416 u93 93),(R (R Z7800 u98 98) u99 99),(R u65 Z430 65)⟩,⟨Z1377,(R Z5245 u96 96),Z1377,Z1377⟩,⟨Z2325,Z6240,Z2325,Z2325⟩,⟨Z3352,(R Z7025 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u16 Z654 16),Z4635,(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1821,Z5484,Z1821,Z1821⟩,⟨(R u121 Z2547 121),(R Z6592 u31 31),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3619,(R Z7268 u98 98),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3874,(R Z7592 u28 28),(R u1 Z36 1)⟩,⟨(R u20 Z976 20),(R Z4862 u76 76),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u7 Z1996 7),Z5667,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 Z2836 63),Z6817,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z306 7),Z4092,(R Z7732 u116 116),(R u7 Z306 7)⟩,⟨(R u71 Z1161 71),Z4997,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2219,Z5976,Z2219,Z2219⟩,⟨(R u121 Z3059 121),Z6897,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z493,(R Z4448 u96 96),(R Z7851 u116 116),Z493⟩,⟨(R (R Z1471 u31 31) u61 61),Z5275,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u62 (R u48 Z2360 48) 62),(R Z6376 u99 99),(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨Z3412,Z7103,Z3412,Z3412⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R Z4742 u76 76),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1838,(R Z5523 u93 93),Z1838,Z1838⟩,⟨(R (R Z2611 u98 98) u122 122),Z6672,(R (R Z2611 u98 98) u122 122),(R (R Z2611 u98 98) u122 122)⟩,⟨Z3665,(R Z7335 u98 98),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z88,Z3966,(R Z7612 u99 99),Z88⟩,⟨Z1032,(R Z4894 u76 76),Z1032,Z1032⟩,⟨(R u120 Z2068 120),Z5700,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2914 120),(R (R Z6840 u28 28) u98 98),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z333 71),Z4221,(R (R Z7751 u28 28) u99 99),(R u71 Z333 71)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5031,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u48 Z2248 48),Z6036,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u62 Z3191 62),Z6955,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z544 u76 76),Z4492,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u1 Z1663 1),(R Z5429 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u63 (R u48 Z2404 48) 63),Z6440,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,⟨Z3503,(R Z7148 u98 98),Z3503,Z3503⟩⟩,⟨⟨(R u48 (R u16 Z776 16) 48),(R Z4780 u76 76),(R u48 (R u16 Z776 16) 48),(R u48 (R u16 Z776 16) 48)⟩,⟨Z1899,(R Z5572 u93 93),Z1899,Z1899⟩,⟨(R (R Z2664 u99 99) u116 116),Z6735,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3716,Z7490,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4004 u76 76),Z7637,(R Z190 u84 84)⟩,⟨Z1081,(R Z4953 u96 96),Z1081,Z1081⟩,⟨(R u121 Z2121 121),Z5745,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2946 57),(R Z6858 u98 98),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4364,(R (R Z7773 u31 31) u98 98),(R u71 Z367 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5223 u93 93),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2276,Z6152,Z2276,Z2276⟩,⟨(R u126 (R u120 Z3301 120) 126),(R (R Z6993 u28 28) u98 98),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z615,Z4576,Z615,Z615⟩,⟨Z1731,Z5452,Z1731,Z1731⟩,⟨(R u48 (R u16 Z2461 16) 48),Z6516,(R u48 (R u16 Z2461 16) 48),(R u48 (R u16 Z2461 16) 48)⟩,⟨Z3550,Z7223,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4817 u76 76) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1931,(R Z5604 u96 96),Z1931,Z1931⟩,⟨(R Z2741 u61 61),(R Z6757 u99 99),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3776,(R (R Z7522 u28 28) u31 31),Z3776,Z3776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3784,(R Z7533 u31 31),(R u1 Z5 1)⟩,⟨Z864,(R (R Z4824 u76 76) u93 93),Z864,Z864⟩,⟨Z1937,(R Z5612 u96 96),Z1937,Z1937⟩,⟨Z2757,(R Z6762 u116 116),Z2757,Z2757⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4014 u76 76),(R (R Z7653 u31 31) u99 99),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1090,Z4958,Z1090,Z1090⟩,⟨Z2131,Z5763,Z2131,Z2131⟩,⟨(R u121 Z2956 121),(R Z6864 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4380 u93 93),(R (R (R Z7780 u31 31) u99 99) u116 116),(R u1 Z392 1)⟩,⟨Z1341,(R Z5230 u93 93),Z1341,Z1341⟩,⟨(R Z2292 u76 76),Z6184,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3321,(R (R Z7002 u31 31) u99 99),Z3321,Z3321⟩⟩,⟨⟨Z625,Z4592,Z625,Z625⟩,⟨Z1770,Z5462,Z1770,Z1770⟩,⟨(R (R u48 Z2475 48) u64 64),(R (R Z6536 u28 28) u31 31),(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,⟨Z3589,(R Z7239 u31 31),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3854,(R Z7578 u28 28),(R u65 Z25 65)⟩,⟨Z943,(R Z4845 u76 76),Z943,Z943⟩,⟨(R Z1975 u98 98),(R Z5648 u96 96),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u126 (R u120 Z2800 120) 126),Z6805,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨Z288,Z4056,(R Z7700 u31 31),Z288⟩,⟨(R Z1126 u94 94),(R Z4982 u96 96),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z2188 u98 98) u122 122),Z5828,(R (R Z2188 u98 98) u122 122),(R (R Z2188 u98 98) u122 122)⟩,⟨(R u57 Z3022 57),Z6885,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z453,(R Z4430 u96 96),(R (R Z7817 u98 98) u116 116),Z453⟩,⟨Z1389,Z5253,Z1389,Z1389⟩,⟨Z2339,(R Z6260 u31 31),Z2339,Z2339⟩,⟨Z3372,(R Z7051 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z683,Z4688,Z683,Z683⟩,⟨Z1826,Z5504,Z1826,Z1826⟩,⟨Z2560,(R Z6616 u98 98),Z2560,Z2560⟩,⟨Z3641,(R Z7281 u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,(R (R Z7597 u31 31) u98 98),(R u1 Z41 1)⟩,⟨(R u20 Z986 20),(R Z4870 u76 76),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u71 Z2018 71),Z5675,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2848 u56 56),Z6823,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z321 71),Z4116,(R (R Z7738 u28 28) u31 31),(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),Z5007,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2237 u99 99),(R Z5996 u31 31),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6908 u31 31),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z509,(R Z4455 u96 96),Z509,Z509⟩,⟨(R u62 Z1515 62),Z5288,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u62 Z2368 62),Z6404,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3424,Z7122,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z745 71),(R Z4749 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1866 u98 98) u99 99),(R Z5534 u93 93),(R (R Z1866 u98 98) u99 99),(R (R Z1866 u98 98) u99 99)⟩,⟨Z2623,Z6708,Z2623,Z2623⟩,⟨Z3677,(R Z7356 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3984 u76 76),Z7620,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1053,(R Z4924 u96 96),Z1053,Z1053⟩,⟨Z2083,Z5713,Z2083,Z2083⟩,⟨(R u120 (R Z2927 u116 116) 120),(R (R Z6846 u28 28) u116 116),(R u120 (R Z2927 u116 116) 120),(R u120 (R Z2927 u116 116) 120)⟩⟩,⟨⟨(R u7 Z338 7),Z4240,(R (R Z7757 u28 28) u116 116),(R u7 Z338 7)⟩,⟨(R u57 Z1253 57),Z5047,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u48 Z2254 48),(R Z6072 u98 98),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u126 Z3197 126),Z6965,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u16 Z551 16),Z4516,(R u16 Z551 16),(R u16 Z551 16)⟩,⟨(R u65 Z1703 65),(R Z5435 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u63 Z2413 63),(R Z6460 u31 31),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3515,Z7160,Z3515,Z3515⟩⟩,⟨⟨(R u1 Z814 1),(R Z4803 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1911,(R Z5589 u96 96),Z1911,Z1911⟩,⟨Z2674,Z6742,Z2674,Z2674⟩,⟨Z3735,Z7498,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3801,(R (R Z7537 u31 31) u116 116),(R u1 Z13 1)⟩,⟨(R u90 Z895 90),(R (R Z4829 u76 76) u96 96),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1948,(R Z5619 u96 96),Z1948,Z1948⟩,⟨Z2766,Z6773,Z2766,Z2766⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4026 u76 76),(R (R Z7658 u31 31) u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1100,(R (R Z4966 u93 93) u96 96),Z1100,Z1100⟩,⟨Z2157,Z5775,Z2157,Z2157⟩,⟨(R u121 Z2960 121),(R Z6868 u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4391 u93 93),(R (R Z7789 u31 31) u116 116),(R u1 Z405 1)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5236 u96 96),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2310,(R Z6200 u31 31),Z2310,Z2310⟩,⟨Z3327,(R Z7008 u31 31),Z3327,Z3327⟩⟩,⟨⟨(R Z646 u93 93),Z4614,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1788,Z5469,Z1788,Z1788⟩,⟨(R u57 Z2518 57),(R (R Z6564 u28 28) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3595,(R Z7254 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3861,Z7585,(R u65 Z29 65)⟩,⟨(R Z966 u84 84),(R Z4851 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1984 7),Z5657,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6810 u98 98),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨Z292,(R Z4072 u96 96),(R (R Z7710 u98 98) u116 116),Z292⟩,⟨(R u7 Z1132 7),(R Z4987 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2198,Z5886,Z2198,Z2198⟩,⟨(R u57 Z3032 57),Z6890,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z473,(R Z4435 u96 96),(R (R Z7828 u99 99) u116 116),Z473⟩,⟨Z1393,Z5262,Z1393,Z1393⟩,⟨Z2346,Z6284,Z2346,Z2346⟩,⟨Z3380,(R Z7061 u99 99),Z3380,Z3380⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4716,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1831,(R (R Z5512 u93 93) u96 96),Z1831,Z1831⟩,⟨Z2582,(R Z6636 u99 99),Z2582,Z2582⟩,⟨Z3647,Z7308,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3883,(R Z7601 u31 31),(R u1 Z45 1)⟩,⟨(R (R u20 Z995 20) u28 28),(R Z4877 u76 76),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R u48 Z2032 48),Z5682,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u120 Z2857 120),(R Z6832 u99 99),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4203 u96 96),(R (R Z7742 u28 28) u98 98),(R u71 Z326 71)⟩,⟨Z1182,Z5015,Z1182,Z1182⟩,⟨(R Z2241 u99 99),Z6012,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z6923 u31 31),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨Z519,(R Z4464 u96 96),Z519,Z519⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),Z5303,(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨(R u126 Z2391 126),(R Z6416 u31 31),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3441,(R Z7131 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z751 71),(R Z4772 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1870 u98 98) u116 116),(R Z5549 u93 93),(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨Z2637,(R Z6722 u31 31),Z2637,Z2637⟩,⟨Z3696,(R (R Z7368 u31 31) u116 116),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),(R (R Z3996 u76 76) u93 93),(R Z7625 u116 116),(R u20 Z157 20)⟩,⟨Z1072,Z4928,Z1072,Z1072⟩,⟨(R u57 Z2095 57),Z5726,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2933 57),(R Z6851 u31 31),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R Z4319 u96 96),(R Z7763 u28 28),(R u16 (R u7 Z342 7) 16)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5211,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2258,Z6100,Z2258,Z2258⟩,⟨(R u126 Z3207 126),Z6976,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z561,Z4532,Z561,Z561⟩,⟨Z1717,(R Z5441 u96 96),Z1717,Z1717⟩,⟨(R Z2449 u112 112),Z6484,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3524,Z7182,Z3524,Z3524⟩⟩,⟨⟨(R u1 Z827 1),(R Z4808 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1921,(R Z5594 u96 96),Z1921,Z1921⟩,⟨(R u20 Z2681 20),(R Z6746 u116 116),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3756,Z7506,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3823,Z7557,(R u1 Z17 1)⟩,⟨(R u90 Z908 90),(R (R Z4834 u76 76) u96 96),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1959,(R Z5626 u96 96),Z1959,Z1959⟩,⟨Z2771,(R Z6796 u28 28),Z2771,Z2771⟩⟩,⟨⟨Z262,(R Z4031 u76 76),(R (R Z7689 u28 28) u98 98),Z262⟩,⟨Z1105,(R Z4970 u93 93),Z1105,Z1105⟩,⟨Z2163,Z5790,Z2163,Z2163⟩,⟨(R (R u121 Z2964 121) u122 122),Z6874,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4404 u93 93),(R (R Z7796 u31 31) u116 116),(R u65 Z422 65)⟩,⟨Z1373,(R Z5241 u96 96),Z1373,Z1373⟩,⟨(R Z2320 u61 61),Z6224,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3339,Z7022,Z3339,Z3339⟩⟩,⟨⟨(R Z651 u93 93),Z4630,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1818,Z5479,Z1818,Z1818⟩,⟨(R u121 Z2541 121),(R Z6577 u31 31),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3615,(R (R Z7263 u31 31) u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3866,(R (R Z7589 u28 28) u98 98),(R u65 Z33 65)⟩,⟨(R u20 Z971 20),(R Z4857 u76 76),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u7 Z1992 7),Z5663,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2816 126),Z6814,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z296,Z4080,(R Z7721 u116 116),Z296⟩,⟨(R u7 Z1145 7),Z4993,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2210,Z5960,Z2210,Z2210⟩,⟨(R u121 Z3047 121),(R Z6894 u99 99),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4445 u96 96),Z7837,(R u90 Z485 90)⟩,⟨Z1464,Z5269,Z1464,Z1464⟩,⟨(R u62 Z2354 62),Z6360,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3386,(R Z7097 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z705,(R Z4739 u76 76),Z705,Z705⟩,⟨Z1835,(R (R Z5517 u93 93) u96 96),Z1835,Z1835⟩,⟨(R (R (R Z2607 u98 98) u116 116) u122 122),(R Z6652 u99 99),(R (R (R Z2607 u98 98) u116 116) u122 122),(R (R (R Z2607 u98 98) u116 116) u122 122)⟩,⟨Z3658,Z7326,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3895 u76 76),(R (R Z7605 u98 98) u99 99),(R u65 Z66 65)⟩,⟨Z1027,(R Z4889 u76 76),Z1027,Z1027⟩,⟨Z2057,Z5694,Z2057,Z2057⟩,⟨(R u120 Z2908 120),(R Z6837 u116 116),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u71 Z330 71),Z4211,(R (R Z7748 u28 28) u99 99),(R u71 Z330 71)⟩,⟨(R Z1206 u56 56),Z5021,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2245,Z6028,Z2245,Z2245⟩,⟨(R (R Z3123 u116 116) u122 122),Z6927,(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R Z540 u76 76),Z4480,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5419 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2401,Z6428,Z2401,Z2401⟩,⟨Z3447,(R Z7142 u31 31),Z3447,Z3447⟩⟩,⟨⟨(R u48 (R u16 Z771 16) 48),(R Z4776 u76 76),(R u48 (R u16 Z771 16) 48),(R u48 (R u16 Z771 16) 48)⟩,⟨Z1894,(R Z5560 u93 93),Z1894,Z1894⟩,⟨(R Z2661 u116 116),Z6726,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3712,Z7385,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z180,(R Z4001 u76 76),Z7631,Z180⟩,⟨Z1076,Z4933,Z1076,Z1076⟩,⟨(R u121 Z2115 121),Z5739,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2940 57),(R Z6855 u31 31),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4350,(R (R Z7770 u31 31) u98 98),(R u71 Z363 71)⟩,⟨(R u90 Z1317 90),Z5218,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2262,Z6120,Z2262,Z2262⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z6986,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z605,Z4559,Z605,Z605⟩,⟨Z1726,Z5446,Z1726,Z1726⟩,⟨(R Z2453 u127 127),(R Z6500 u31 31),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3530,(R Z7217 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4814 u76 76) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1925,(R Z5600 u96 96),Z1925,Z1925⟩,⟨Z2723,(R Z6754 u28 28),Z2723,Z2723⟩,⟨Z3762,Z7518,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3833,(R Z7566 u116 116),(R u65 Z21 65)⟩,⟨(R u20 Z919 20),(R Z4840 u76 76),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R Z1971 u98 98),(R Z5638 u96 96),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u62 Z2781 62),Z6801,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z269,(R Z4041 u76 76),(R (R Z7695 u28 28) u116 116),Z269⟩,⟨Z1118,(R Z4977 u93 93),Z1118,Z1118⟩,⟨(R (R Z2183 u98 98) u122 122),Z5803,(R (R Z2183 u98 98) u122 122),(R (R Z2183 u98 98) u122 122)⟩,⟨Z3018,(R Z6879 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z431 65),(R Z4422 u96 96),(R (R (R Z7801 u98 98) u99 99) u116 116),(R u65 Z431 65)⟩,⟨Z1381,Z5247,Z1381,Z1381⟩,⟨Z2328,Z6244,Z2328,Z2328⟩,⟨Z3353,Z7026,Z3353,Z3353⟩⟩,⟨⟨(R u16 Z656 16),Z4636,(R u16 Z656 16),(R u16 Z656 16)⟩,⟨Z1822,Z5486,Z1822,Z1822⟩,⟨(R u121 Z2548 121),(R (R Z6596 u31 31) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3620,(R (R Z7270 u98 98) u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,(R Z7593 u28 28),(R u1 Z37 1)⟩,⟨(R u20 Z977 20),(R Z4863 u76 76),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u7 Z1997 7),Z5668,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2837,Z6818,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z317 7),Z4100,(R (R (R Z7733 u28 28) u31 31) u98 98),(R u7 Z317 7)⟩,⟨(R u71 Z1163 71),Z4998,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2221,Z5980,Z2221,Z2221⟩,⟨(R u121 Z3060 121),Z6898,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z496,(R Z4450 u96 96),(R Z7852 u116 116),Z496⟩,⟨(R (R Z1473 u31 31) u61 61),Z5277,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u62 (R u48 Z2362 48) 62),Z6380,(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,⟨Z3413,(R Z7105 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z716 7),(R Z4743 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1839,(R Z5524 u93 93),Z1839,Z1839⟩,⟨(R (R (R Z2612 u98 98) u116 116) u122 122),Z6676,(R (R (R Z2612 u98 98) u116 116) u122 122),(R (R (R Z2612 u98 98) u116 116) u122 122)⟩,⟨Z3668,Z7338,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3974 u76 76),(R Z7615 u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1038,(R Z4896 u76 76),Z1038,Z1038⟩,⟨Z2069,Z5703,Z2069,Z2069⟩,⟨(R u120 Z2920 120),(R (R Z6841 u28 28) u99 99),(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨Z334,Z4223,(R (R (R Z7752 u28 28) u99 99) u116 116),Z334⟩,⟨Z1235,Z5032,Z1235,Z1235⟩,⟨(R u48 Z2249 48),Z6040,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u62 Z3192 62),(R Z6957 u116 116),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z545,Z4494,Z545,Z545⟩,⟨(R u1 Z1666 1),(R Z5431 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u63 (R u48 Z2407 48) 63),(R Z6444 u116 116),(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3505,(R Z7153 u99 99),Z3505,Z3505⟩⟩,⟨⟨(R u48 (R u16 Z777 16) 48),(R Z4782 u76 76),(R u48 (R u16 Z777 16) 48),(R u48 (R u16 Z777 16) 48)⟩,⟨Z1900,(R Z5573 u93 93),Z1900,Z1900⟩,⟨(R Z2665 u99 99),Z6737,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3718,(R Z7491 u28 28),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4006 u76 76),Z7639,(R (R Z191 u76 76) u84 84)⟩,⟨Z1082,Z4954,Z1082,Z1082⟩,⟨(R u121 Z2123 121),Z5748,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2947 57),(R Z6859 u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4371 u93 93) u96 96),(R (R (R Z7774 u31 31) u98 98) u116 116),(R u71 Z370 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5224 u93 93),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2282,Z6157,Z2282,Z2282⟩,⟨Z3317,(R (R Z6994 u28 28) u99 99),Z3317,Z3317⟩⟩,⟨⟨Z618,Z4582,Z618,Z618⟩,⟨Z1732,Z5454,Z1732,Z1732⟩,⟨(R u48 (R u16 Z2463 16) 48),Z6524,(R u48 (R u16 Z2463 16) 48),(R u48 (R u16 Z2463 16) 48)⟩,⟨Z3572,Z7224,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4818 u76 76) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1933,(R Z5606 u96 96),Z1933,Z1933⟩,⟨(R Z2743 u61 61),Z6758,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3778,(R Z7525 u28 28),Z3778,Z3778⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3787,(R Z7534 u31 31),(R u1 Z6 1)⟩,⟨(R u20 Z868 20),(R (R Z4826 u76 76) u96 96),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1940,(R Z5613 u96 96),Z1940,Z1940⟩,⟨Z2758,Z6767,Z2758,Z2758⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4018 u76 76),(R Z7654 u31 31),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1092,Z4960,Z1092,Z1092⟩,⟨Z2136,Z5764,Z2136,Z2136⟩,⟨(R u121 Z2957 121),(R Z6865 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4383 u93 93),(R (R Z7781 u31 31) u99 99),(R u1 Z398 1)⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z5231 u93 93),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R (R Z2293 u76 76) u112 112),Z6188,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3322,(R Z7003 u31 31),Z3322,Z3322⟩⟩,⟨⟨Z626,Z4598,Z626,Z626⟩,⟨Z1773,Z5465,Z1773,Z1773⟩,⟨Z2507,(R (R Z6544 u28 28) u99 99),Z2507,Z2507⟩,⟨Z3591,Z7244,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3858,(R Z7579 u31 31),(R u65 Z26 65)⟩,⟨Z958,(R Z4847 u76 76),Z958,Z958⟩,⟨(R Z1976 u98 98),Z5653,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u126 Z2803 126),Z6807,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z289,(R Z4067 u93 93),(R Z7701 u31 31),Z289⟩,⟨(R Z1127 u94 94),(R Z4983 u96 96),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2189,Z5853,Z2189,Z2189⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6887,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4431 u96 96),(R Z7823 u99 99),(R Z461 u26 26)⟩,⟨Z1390,Z5254,Z1390,Z1390⟩,⟨Z2342,(R Z6264 u98 98),Z2342,Z2342⟩,⟨Z3373,Z7056,Z3373,Z3373⟩⟩,⟨⟨Z687,Z4696,Z687,Z687⟩,⟨Z1827,(R (R Z5509 u93 93) u96 96),Z1827,Z1827⟩,⟨Z2576,(R Z6617 u98 98),Z2576,Z2576⟩,⟨Z3642,(R Z7285 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R (R Z7598 u31 31) u99 99),(R u1 Z42 1)⟩,⟨(R u20 Z989 20),(R Z4871 u76 76),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u71 Z2019 71),Z5676,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u120 Z2852 120),(R Z6829 u28 28),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u71 Z322 71),Z4195,(R (R (R Z7739 u28 28) u31 31) u116 116),(R u71 Z322 71)⟩,⟨(R u71 Z1172 71),Z5010,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2238,(R Z6000 u98 98),Z2238,Z2238⟩,⟨(R (R Z3097 u28 28) u64 64),Z6911,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z514,(R Z4456 u96 96),Z514,Z514⟩,⟨(R u62 Z1516 62),Z5298,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 Z2380 126),Z6408,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3425,Z7124,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z746 71),(R Z4769 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1867 u98 98) u99 99) u116 116),(R Z5536 u93 93),(R (R (R Z1867 u98 98) u99 99) u116 116),(R (R (R Z1867 u98 98) u99 99) u116 116)⟩,⟨Z2632,Z6713,Z2632,Z2632⟩,⟨Z3689,(R (R Z7363 u31 31) u99 99),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3990 u76 76),(R Z7621 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1056,Z4925,Z1056,Z1056⟩,⟨(R u57 Z2086 57),Z5715,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u120 Z2928 120),(R (R Z6848 u31 31) u98 98),(R u120 Z2928 120),(R u120 Z2928 120)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4248,(R Z7759 u28 28),(R u16 (R u7 Z339 7) 16)⟩,⟨(R u57 Z1254 57),(R Z5208 u93 93),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u48 Z2255 48),(R Z6076 u99 99),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u126 Z3198 126),(R Z6972 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u16 Z553 16),Z4518,(R u16 Z553 16),(R u16 Z553 16)⟩,⟨(R u65 Z1704 65),(R Z5437 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2438,(R Z6464 u98 98),Z2438,Z2438⟩,⟨Z3519,Z7162,Z3519,Z3519⟩⟩,⟨⟨(R u1 Z817 1),(R Z4804 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1914,(R Z5590 u96 96),Z1914,Z1914⟩,⟨(R u20 Z2675 20),Z6743,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3737,(R Z7499 u116 116),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3803,(R Z7547 u99 99),(R u1 Z14 1)⟩,⟨Z897,(R (R Z4830 u76 76) u96 96),Z897,Z897⟩,⟨Z1949,(R Z5620 u96 96),Z1949,Z1949⟩,⟨Z2767,(R Z6777 u116 116),Z2767,Z2767⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4027 u76 76),(R Z7661 u98 98),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1101,(R Z4967 u93 93),Z1101,Z1101⟩,⟨Z2159,Z5777,Z2159,Z2159⟩,⟨(R u121 Z2961 121),Z6869,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4392 u93 93),(R Z7791 u31 31),(R u65 Z415 65)⟩,⟨Z1368,(R Z5237 u96 96),Z1368,Z1368⟩,⟨(R Z2316 u61 61),(R Z6204 u98 98),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3328,(R (R Z7009 u98 98) u99 99),Z3328,Z3328⟩⟩,⟨⟨Z647,Z4616,Z647,Z647⟩,⟨Z1789,Z5471,Z1789,Z1789⟩,⟨(R u57 Z2525 57),(R Z6568 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3596,(R Z7260 u31 31),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3862,(R Z7586 u116 116),(R u65 Z30 65)⟩,⟨(R Z967 u84 84),(R Z4853 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1986 7),Z5658,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z6811 u99 99),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨Z293,Z4074,(R Z7712 u99 99),Z293⟩,⟨(R u7 Z1135 7),(R Z4989 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2204,Z5890,Z2204,Z2204⟩,⟨(R u57 Z3033 57),(R Z6891 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4436 u96 96),(R Z7829 u99 99),(R u90 Z476 90)⟩,⟨(R u90 Z1424 90),Z5263,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2347,(R Z6288 u116 116),Z2347,Z2347⟩,⟨Z3382,Z7062,Z3382,Z3382⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4734 u76 76),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1832,(R (R Z5513 u93 93) u96 96),Z1832,Z1832⟩,⟨Z2584,(R Z6640 u99 99),Z2584,Z2584⟩,⟨Z3649,Z7314,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3884,(R Z7602 u31 31),(R u65 Z62 65)⟩,⟨(R (R u20 Z996 20) u28 28),(R Z4878 u76 76),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u48 Z2041 48),Z5683,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u120 Z2858 120),Z6833,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4204 u96 96),(R (R Z7743 u28 28) u98 98),(R u71 Z327 71)⟩,⟨(R u20 Z1187 20),Z5016,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2242,Z6016,Z2242,Z2242⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z6924 u98 98),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z531,Z4472,Z531,Z531⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),Z5305,(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨(R u126 Z2393 126),(R Z6420 u98 98),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3443,(R Z7139 u31 31),Z3443,Z3443⟩⟩,⟨⟨(R Z754 u80 80),(R Z4773 u76 76),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1871,(R Z5551 u93 93),Z1871,Z1871⟩,⟨Z2652,(R Z6723 u98 98),Z2652,Z2652⟩,⟨Z3707,(R Z7369 u31 31),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z3998 u76 76) u96 96),Z7627,(R u20 Z160 20)⟩,⟨(R Z1073 u93 93),Z4929,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u57 Z2099 57),Z5727,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2936 57),(R Z6852 u31 31),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z4324,(R (R Z7764 u28 28) u116 116),(R u16 (R u7 Z343 7) 16)⟩,⟨(R u121 Z1276 121),Z5212,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u48 Z2259 48),Z6104,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z6978,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u16 Z564 16),Z4536,(R u16 Z564 16),(R u16 Z564 16)⟩,⟨Z1718,Z5443,Z1718,Z1718⟩,⟨(R (R Z2450 u112 112) u127 127),(R Z6488 u116 116),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3525,(R Z7206 u31 31),Z3525,Z3525⟩⟩,⟨⟨(R u1 Z828 1),(R Z4809 u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1922,(R Z5596 u96 96),Z1922,Z1922⟩,⟨(R u20 Z2682 20),Z6750,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3758,Z7508,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3824,(R Z7559 u116 116),(R u1 Z18 1)⟩,⟨(R u90 Z910 90),(R (R Z4836 u76 76) u96 96),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1960,(R Z5627 u96 96),Z1960,Z1960⟩,⟨Z2772,(R Z6797 u31 31),Z2772,Z2772⟩⟩,⟨⟨Z265,(R Z4032 u76 76),(R (R Z7690 u28 28) u99 99),Z265⟩,⟨Z1108,(R Z4971 u93 93),Z1108,Z1108⟩,⟨Z2166,Z5791,Z2166,Z2166⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6875,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4407 u93 93),(R (R Z7798 u98 98) u99 99),(R u65 Z424 65)⟩,⟨Z1375,(R Z5242 u96 96),Z1375,Z1375⟩,⟨(R Z2321 u61 61),(R Z6228 u116 116),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3341,Z7023,Z3341,Z3341⟩⟩,⟨⟨Z652,Z4632,Z652,Z652⟩,⟨Z1819,Z5482,Z1819,Z1819⟩,⟨(R u121 Z2542 121),(R Z6580 u31 31),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3616,(R (R Z7265 u98 98) u99 99),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R (R Z7590 u28 28) u99 99),(R u65 Z34 65)⟩,⟨(R u20 Z973 20),(R Z4859 u76 76),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u7 Z1993 7),Z5664,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2818 126),Z6815,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z298,Z4082,Z7727,Z298⟩,⟨(R u7 Z1148 7),Z4994,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2212,Z5964,Z2212,Z2212⟩,⟨(R u121 Z3048 121),Z6895,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4446 u96 96),(R Z7844 u116 116),(R u90 Z486 90)⟩,⟨(R (R Z1469 u31 31) u61 61),Z5271,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u62 Z2356 62),(R Z6368 u31 31),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3388,(R Z7098 u31 31),Z3388,Z3388⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R Z4740 u76 76),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1836,(R (R Z5519 u93 93) u96 96),Z1836,Z1836⟩,⟨(R (R Z2608 u116 116) u122 122),Z6656,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3661,(R Z7333 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3899,(R Z7606 u98 98),(R u65 Z67 65)⟩,⟨Z1028,(R Z4890 u76 76),Z1028,Z1028⟩,⟨(R u120 Z2059 120),Z5696,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u120 Z2912 120),Z6838,(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u71 Z331 71),Z4215,(R (R Z7749 u28 28) u99 99),(R u71 Z331 71)⟩,⟨(R u120 Z1212 120),Z5025,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2246,Z6029,Z2246,Z2246⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6929,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R Z541 u76 76),Z4482,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R Z5423 u93 93),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R u48 Z2402 48),Z6432,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3471,(R (R Z7143 u31 31) u116 116),Z3471,Z3471⟩⟩,⟨⟨(R u48 (R u16 Z774 16) 48),(R Z4778 u76 76),(R u48 (R u16 Z774 16) 48),(R u48 (R u16 Z774 16) 48)⟩,⟨Z1895,(R Z5561 u93 93),Z1895,Z1895⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z6729 u116 116),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3713,(R Z7386 u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4002 u76 76),(R Z7632 u116 116),(R (R Z188 u76 76) u84 84)⟩,⟨Z1077,Z4935,Z1077,Z1077⟩,⟨(R u121 Z2117 121),Z5741,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2941 57),(R (R Z6856 u98 98) u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4352,(R (R Z7771 u31 31) u98 98),(R u71 Z364 71)⟩,⟨(R u90 Z1322 90),Z5220,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2270,(R Z6132 u28 28),Z2270,Z2270⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z6988,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z606,Z4560,Z606,Z606⟩,⟨Z1729,Z5449,Z1729,Z1729⟩,⟨(R u48 Z2455 48),(R Z6508 u99 99),(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3531,(R Z7218 u31 31),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4815 u76 76) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1928,(R Z5602 u96 96),Z1928,Z1928⟩,⟨Z2735,(R Z6755 u31 31),Z2735,Z2735⟩,⟨Z3763,(R Z7520 u116 116),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3835,(R Z7568 u28 28),(R u65 Z22 65)⟩,⟨(R u20 Z921 20),(R Z4841 u76 76),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R Z1972 u98 98),(R Z5639 u96 96),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u62 Z2789 62),Z6802,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z270,(R Z4042 u76 76),(R (R Z7697 u31 31) u98 98),Z270⟩,⟨Z1121,(R Z4979 u96 96),Z1121,Z1121⟩,⟨(R Z2185 u122 122),Z5812,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6881 u116 116),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z436,(R Z4425 u96 96),(R (R Z7806 u98 98) u116 116),Z436⟩,⟨Z1384,Z5248,Z1384,Z1384⟩,⟨Z2330,Z6248,Z2330,Z2330⟩,⟨Z3355,(R Z7044 u31 31),Z3355,Z3355⟩⟩,⟨⟨(R u16 Z663 16),Z4644,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1823,Z5494,Z1823,Z1823⟩,⟨(R u121 Z2550 121),(R Z6600 u31 31),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3632,(R Z7273 u99 99),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3876,(R Z7594 u28 28),(R u1 Z38 1)⟩,⟨(R u20 Z980 20),(R Z4864 u76 76),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u71 Z2007 71),Z5670,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u63 Z2840 63),(R Z6820 u31 31),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u71 Z318 71),Z4104,(R (R (R Z7734 u28 28) u31 31) u99 99),(R u71 Z318 71)⟩,⟨(R u71 Z1165 71),Z5002,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2222,Z5984,Z2222,Z2222⟩,⟨Z3071,(R Z6899 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z499,(R Z4451 u96 96),Z499,Z499⟩,⟨(R u62 Z1504 62),Z5283,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u62 (R u48 Z2364 48) 62),Z6392,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨Z3415,(R Z7109 u31 31),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z720 7),(R Z4745 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1844,(R Z5527 u93 93),Z1844,Z1844⟩,⟨Z2613,Z6680,Z2613,Z2613⟩,⟨Z3670,Z7340,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3975 u76 76),(R (R Z7616 u99 99) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1041,(R Z4899 u76 76),Z1041,Z1041⟩,⟨(R u120 Z2072 120),Z5709,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u120 Z2924 120),(R Z6842 u28 28),(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u7 Z335 7),Z4224,(R (R Z7753 u28 28) u99 99),(R u7 Z335 7)⟩,⟨(R u57 Z1248 57),Z5034,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2251,Z6052,Z2251,Z2251⟩,⟨(R u62 Z3193 62),Z6959,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u16 Z547 16),Z4496,(R u16 Z547 16),(R u16 Z547 16)⟩,⟨(R u1 Z1672 1),(R Z5432 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u63 (R u48 Z2409 48) 63),Z6448,(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,⟨Z3508,(R Z7154 u99 99),Z3508,Z3508⟩⟩,⟨⟨(R u48 (R u16 Z778 16) 48),(R (R Z4799 u76 76) u93 93),(R u48 (R u16 Z778 16) 48),(R u48 (R u16 Z778 16) 48)⟩,⟨Z1902,(R Z5577 u93 93),Z1902,Z1902⟩,⟨Z2668,(R Z6739 u31 31),Z2668,Z2668⟩,⟨Z3719,(R Z7492 u31 31),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4008 u76 76),(R (R Z7643 u28 28) u31 31),(R (R Z192 u76 76) u84 84)⟩,⟨Z1084,Z4955,Z1084,Z1084⟩,⟨(R u121 Z2125 121),Z5755,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z6861 u98 98) u116 116),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4372 u93 93) u96 96),(R (R Z7777 u31 31) u99 99),(R Z386 u80 80)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5225 u93 93),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R Z2289 u112 112),Z6168,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3318,(R Z6995 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z620,Z4584,Z620,Z620⟩,⟨Z1734,Z5456,Z1734,Z1734⟩,⟨(R u48 (R u16 Z2467 16) 48),(R Z6528 u116 116),(R u48 (R u16 Z2467 16) 48),(R u48 (R u16 Z2467 16) 48)⟩,⟨Z3574,(R Z7225 u116 116),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4820 u76 76) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1934,(R Z5608 u96 96),Z1934,Z1934⟩,⟨(R Z2744 u61 61),Z6759,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3780,(R (R Z7529 u28 28) u116 116),Z3780,Z3780⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3789,(R Z7535 u31 31),(R u1 Z7 1)⟩,⟨(R u20 Z876 20),(R (R Z4827 u76 76) u96 96),(R u20 Z876 20),(R u20 Z876 20)⟩,⟨Z1942,(R Z5615 u96 96),Z1942,Z1942⟩,⟨Z2761,(R Z6770 u31 31),Z2761,Z2761⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4020 u76 76),(R Z7655 u31 31),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1097,Z4961,Z1097,Z1097⟩,⟨Z2145,Z5766,Z2145,Z2145⟩,⟨(R u121 Z2958 121),(R Z6866 u99 99),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4384 u93 93),(R Z7784 u31 31),(R u1 Z401 1)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5233 u93 93),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6192,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3323,(R Z7006 u31 31),Z3323,Z3323⟩⟩,⟨⟨Z629,Z4602,Z629,Z629⟩,⟨Z1782,Z5467,Z1782,Z1782⟩,⟨(R u57 Z2509 57),(R Z6552 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3593,(R (R Z7248 u28 28) u31 31),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3859,(R Z7581 u99 99),(R u65 Z27 65)⟩,⟨Z961,(R Z4849 u76 76),Z961,Z961⟩,⟨Z1977,Z5654,Z1977,Z1977⟩,⟨(R u126 Z2806 126),(R Z6808 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z290,(R Z4068 u93 93),(R (R Z7703 u31 31) u116 116),Z290⟩,⟨(R Z1128 u94 94),(R Z4985 u96 96),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2194,Z5855,Z2194,Z2194⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6888,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z462,(R Z4432 u96 96),(R (R Z7825 u99 99) u116 116),Z462⟩,⟨Z1391,Z5256,Z1391,Z1391⟩,⟨Z2344,(R Z6268 u99 99),Z2344,Z2344⟩,⟨Z3375,(R Z7059 u31 31),Z3375,Z3375⟩⟩,⟨⟨Z696,Z4702,Z696,Z696⟩,⟨Z1828,(R (R Z5510 u93 93) u96 96),Z1828,Z1828⟩,⟨Z2579,(R (R Z6621 u98 98) u116 116),Z2579,Z2579⟩,⟨Z3644,(R Z7288 u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R Z7599 u31 31),(R u1 Z43 1)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z4872 u76 76),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u71 Z2023 71),Z5678,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u120 Z2854 120),(R Z6830 u31 31),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4199 u93 93),(R (R Z7740 u28 28) u31 31),(R u71 Z324 71)⟩,⟨(R u71 Z1174 71),Z5012,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2239 u99 99),(R Z6004 u99 99),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3107,Z6920,Z3107,Z3107⟩⟩,⟨⟨Z515,(R Z4462 u96 96),Z515,Z515⟩,⟨(R u62 Z1520 62),Z5299,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2382 126),(R Z6409 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3427,(R Z7126 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4770 u76 76) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z1868 u98 98) u99 99) u116 116),(R Z5543 u93 93),(R (R (R Z1868 u98 98) u99 99) u116 116),(R (R (R Z1868 u98 98) u99 99) u116 116)⟩,⟨Z2634,Z6715,Z2634,Z2634⟩,⟨Z3690,(R Z7364 u31 31),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3994 u76 76) u93 93),Z7622,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1062,Z4926,Z1062,Z1062⟩,⟨(R u57 Z2089 57),Z5719,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u120 (R Z2929 u116 116) 120),(R (R Z6849 u31 31) u99 99),(R u120 (R Z2929 u116 116) 120),(R u120 (R Z2929 u116 116) 120)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4315 u93 93),(R Z7760 u28 28),(R u7 Z340 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5209 u96 96),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2256,Z6080,Z2256,Z2256⟩,⟨(R u126 Z3201 126),(R Z6973 u31 31),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u16 Z557 16),Z4523,(R u16 Z557 16),(R u16 Z557 16)⟩,⟨(R (R Z1706 u98 98) u99 99),(R Z5438 u96 96),(R (R Z1706 u98 98) u99 99),(R (R Z1706 u98 98) u99 99)⟩,⟨Z2440,Z6472,Z2440,Z2440⟩,⟨Z3521,Z7163,Z3521,Z3521⟩⟩,⟨⟨(R u1 Z823 1),(R Z4805 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1919,(R Z5592 u96 96),Z1919,Z1919⟩,⟨(R u20 Z2676 20),Z6744,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3739,Z7500,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3805,Z7553,(R u1 Z15 1)⟩,⟨(R u90 Z899 90),(R (R Z4832 u76 76) u96 96),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1952,(R Z5621 u96 96),Z1952,Z1952⟩,⟨Z2769,Z6793,Z2769,Z2769⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4028 u76 76),(R Z7676 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1102,(R Z4968 u93 93),Z1102,Z1102⟩,⟨Z2161,Z5781,Z2161,Z2161⟩,⟨(R u121 Z2962 121),Z6870,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4399 u93 93),(R (R Z7792 u31 31) u116 116),(R u65 Z418 65)⟩,⟨Z1369,(R Z5238 u96 96),Z1369,Z1369⟩,⟨(R Z2318 u61 61),Z6212,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3333,(R Z7016 u99 99),Z3333,Z3333⟩⟩,⟨⟨(R Z649 u93 93),Z4627,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1790,Z5473,Z1790,Z1790⟩,⟨(R u121 Z2535 121),(R (R Z6572 u31 31) u98 98),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3613,(R Z7261 u31 31),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3863,Z7587,(R u65 Z31 65)⟩,⟨(R Z968 u84 84),(R Z4854 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1987 7),Z5659,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6812,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨Z294,Z4076,(R (R Z7716 u99 99) u116 116),Z294⟩,⟨(R u7 Z1139 7),Z4991,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2207,(R Z5918 u31 31),Z2207,Z2207⟩,⟨(R u57 Z3034 57),(R Z6892 u31 31),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4438 u96 96),(R (R Z7830 u99 99) u116 116),(R u90 Z483 90)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5264,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2348,Z6292,Z2348,Z2348⟩,⟨Z3384,(R Z7086 u31 31),Z3384,Z3384⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4737 u76 76) u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1833,(R (R Z5515 u93 93) u96 96),Z1833,Z1833⟩,⟨Z2585,(R Z6644 u99 99),Z2585,Z2585⟩,⟨Z3651,(R Z7322 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3885,(R (R Z7603 u31 31) u116 116),(R u65 Z63 65)⟩,⟨Z1023,(R Z4879 u76 76),Z1023,Z1023⟩,⟨(R u48 Z2045 48),Z5685,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2877 u127 127),Z6835,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z328 71),Z4206,(R (R Z7744 u28 28) u98 98),(R u71 Z328 71)⟩,⟨(R u20 Z1193 20),Z5017,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u48 Z2243 48),Z6020,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3120 u122 122),(R Z6925 u99 99),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z535,Z4476,Z535,Z535⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),Z5308,(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨(R u126 Z2394 126),(R Z6424 u99 99),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3445,(R Z7140 u31 31),Z3445,Z3445⟩⟩,⟨⟨(R u48 (R u16 Z768 16) 48),(R Z4774 u76 76),(R u48 (R u16 Z768 16) 48),(R u48 (R u16 Z768 16) 48)⟩,⟨Z1879,(R Z5553 u93 93),Z1879,Z1879⟩,⟨Z2657,(R Z6724 u99 99),Z2657,Z2657⟩,⟨Z3708,(R (R Z7370 u98 98) u99 99),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z3999 u76 76) u96 96),(R Z7628 u116 116),(R u20 Z161 20)⟩,⟨(R Z1074 u93 93),Z4931,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u57 Z2102 57),Z5728,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2937 57),(R Z6853 u31 31),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4339,(R (R Z7768 u28 28) u116 116),(R u7 Z344 7)⟩,⟨(R u121 Z1277 121),Z5214,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u48 Z2260 48),Z6108,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u63 Z3228 63),Z6979,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z599,Z4540,Z599,Z599⟩,⟨Z1723,Z5444,Z1723,Z1723⟩,⟨(R (R Z2451 u112 112) u127 127),Z6492,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3527,Z7211,Z3527,Z3527⟩⟩,⟨⟨(R u65 Z840 65),(R Z4811 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1923,(R Z5598 u96 96),Z1923,Z1923⟩,⟨(R u20 Z2686 20),Z6751,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3759,(R Z7513 u31 31),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3825,(R Z7562 u116 116),(R u65 Z19 65)⟩,⟨(R Z913 u84 84),(R Z4838 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1965,(R Z5628 u96 96),Z1965,Z1965⟩,⟨(R u62 Z2777 62),(R Z6799 u99 99),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z267,(R Z4035 u76 76),(R Z7691 u28 28),Z267⟩,⟨Z1112,(R Z4973 u93 93),Z1112,Z1112⟩,⟨Z2169,Z5792,Z2169,Z2169⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6876 u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4408 u93 93),(R (R Z7799 u98 98) u99 99),(R u65 Z428 65)⟩,⟨Z1376,(R Z5243 u96 96),Z1376,Z1376⟩,⟨Z2323,Z6232,Z2323,Z2323⟩,⟨Z3351,Z7024,Z3351,Z3351⟩⟩,⟨⟨(R u16 Z653 16),Z4633,(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1820,Z5483,Z1820,Z1820⟩,⟨(R u121 Z2544 121),(R Z6584 u31 31),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3617,(R Z7267 u98 98),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z35,Z3873,(R Z7591 u28 28),Z35⟩,⟨(R u20 Z974 20),(R Z4860 u76 76),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u7 Z1995 7),Z5666,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2825,(R Z6816 u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z305 7),Z4084,(R Z7728 u116 116),(R u7 Z305 7)⟩,⟨(R u71 Z1158 71),Z4996,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2216,Z5968,Z2216,Z2216⟩,⟨(R u121 Z3058 121),Z6896,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4447 u96 96),(R Z7849 u116 116),(R Z488 u76 76)⟩,⟨(R (R Z1470 u31 31) u61 61),Z5273,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u62 Z2358 62),(R Z6372 u98 98),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3390,Z7101,Z3390,Z3390⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R Z4741 u76 76),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1837,(R Z5522 u93 93),Z1837,Z1837⟩,⟨(R (R (R Z2610 u98 98) u116 116) u122 122),Z6661,(R (R (R Z2610 u98 98) u116 116) u122 122),(R (R (R Z2610 u98 98) u116 116) u122 122)⟩,⟨Z3663,(R Z7334 u31 31),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3955,(R (R Z7610 u98 98) u116 116),(R u65 Z69 65)⟩,⟨Z1030,(R Z4892 u76 76),Z1030,Z1030⟩,⟨(R u120 Z2062 120),Z5698,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u120 Z2913 120),(R (R Z6839 u28 28) u31 31),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u71 Z332 71),Z4216,(R (R Z7750 u28 28) u99 99),(R u71 Z332 71)⟩,⟨(R u120 Z1224 120),Z5030,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u48 Z2247 48),Z6032,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6950 u31 31),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z543 u76 76),Z4484,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1659,(R Z5425 u93 93),Z1659,Z1659⟩,⟨(R u48 Z2403 48),Z6437,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3501,(R Z7146 u98 98),Z3501,Z3501⟩⟩,⟨⟨(R u16 Z775 16),(R Z4779 u76 76),(R u16 Z775 16),(R u16 Z775 16)⟩,⟨Z1897,(R Z5562 u93 93),Z1897,Z1897⟩,⟨(R (R Z2663 u99 99) u116 116),Z6732,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3715,Z7387,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4003 u76 76),(R Z7634 u31 31),(R Z189 u76 76)⟩,⟨Z1079,(R Z4952 u93 93),Z1079,Z1079⟩,⟨(R u121 Z2119 121),Z5743,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2945 57),(R Z6857 u98 98),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4362,(R (R Z7772 u31 31) u98 98),(R u71 Z366 71)⟩,⟨(R u90 Z1328 90),(R (R Z5222 u93 93) u96 96),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2271,(R Z6136 u31 31),Z2271,Z2271⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R Z6992 u28 28) u31 31),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z609,Z4567,Z609,Z609⟩,⟨Z1730,Z5450,Z1730,Z1730⟩,⟨(R u48 (R u16 Z2458 16) 48),Z6512,(R u48 (R u16 Z2458 16) 48),(R u48 (R u16 Z2458 16) 48)⟩,⟨Z3534,Z7221,Z3534,Z3534⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4816 u76 76) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1930,(R Z5603 u96 96),Z1930,Z1930⟩,⟨(R Z2740 u61 61),(R Z6756 u98 98),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3775,Z7521,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3837,(R Z7569 u31 31),(R u65 Z23 65)⟩,⟨(R u20 Z924 20),(R Z4843 u76 76),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R Z1973 u98 98),(R Z5641 u96 96),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u62 Z2790 62),Z6803,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z271,(R Z4043 u76 76),(R (R Z7698 u31 31) u99 99),Z271⟩,⟨(R Z1123 u94 94),(R Z4980 u96 96),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2186 u98 98) u122 122),Z5823,(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,⟨(R u57 Z3020 57),(R Z6883 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z440,(R Z4426 u96 96),(R (R Z7810 u98 98) u116 116),Z440⟩,⟨Z1385,Z5249,Z1385,Z1385⟩,⟨Z2334,Z6252,Z2334,Z2334⟩,⟨Z3357,Z7047,Z3357,Z3357⟩⟩,⟨⟨(R u16 Z664 16),Z4676,(R u16 Z664 16),(R u16 Z664 16)⟩,⟨Z1824,Z5495,Z1824,Z1824⟩,⟨(R u121 Z2551 121),(R (R Z6604 u98 98) u99 99),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3633,(R Z7275 u99 99),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3877,(R (R Z7595 u28 28) u116 116),(R u1 Z39 1)⟩,⟨(R u20 Z982 20),(R Z4866 u76 76),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u71 Z2012 71),Z5672,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u63 Z2842 63),(R Z6821 u98 98),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z319 71),Z4108,(R (R Z7736 u28 28) u31 31),(R u71 Z319 71)⟩,⟨(R u71 Z1167 71),Z5004,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2225,Z5988,Z2225,Z2225⟩,⟨(R Z3092 u64 64),Z6900,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z500,(R Z4452 u96 96),Z500,Z500⟩,⟨(R u62 Z1509 62),Z5286,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2365 62),(R Z6396 u116 116),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3417,Z7112,Z3417,Z3417⟩⟩,⟨⟨(R u7 Z723 7),(R Z4746 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1862,(R Z5530 u93 93),Z1862,Z1862⟩,⟨Z2619,(R Z6684 u116 116),Z2619,Z2619⟩,⟨Z3672,(R Z7341 u116 116),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3976 u76 76),Z7618,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1044,Z4922,Z1044,Z1044⟩,⟨(R u120 Z2075 120),Z5711,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u120 (R Z2925 u116 116) 120),(R Z6843 u28 28),(R u120 (R Z2925 u116 116) 120),(R u120 (R Z2925 u116 116) 120)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z4231,(R Z7754 u28 28),(R u16 (R u7 Z336 7) 16)⟩,⟨(R u57 Z1250 57),Z5042,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2252,Z6056,Z2252,Z2252⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z6961 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z548,Z4506,Z548,Z548⟩,⟨(R u1 Z1677 1),(R Z5433 u96 96),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u63 (R u48 Z2411 48) 63),Z6452,(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,⟨Z3510,(R (R Z7156 u99 99) u116 116),Z3510,Z3510⟩⟩,⟨⟨(R u16 Z779 16),(R (R Z4800 u76 76) u96 96),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1903,(R Z5587 u96 96),Z1903,Z1903⟩,⟨Z2669,(R Z6740 u98 98),Z2669,Z2669⟩,⟨Z3722,Z7495,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z194,(R Z4010 u76 76),(R Z7646 u28 28),Z194⟩,⟨Z1086,Z4956,Z1086,Z1086⟩,⟨(R u121 Z2126 121),Z5759,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2954 121),(R Z6862 u98 98),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z387,(R Z4376 u93 93),(R (R Z7778 u31 31) u99 99),Z387⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5227 u93 93),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R (R Z2290 u76 76) u112 112),Z6172,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3319,(R Z6996 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z621,Z4590,Z621,Z621⟩,⟨Z1735,Z5458,Z1735,Z1735⟩,⟨(R u48 (R u16 Z2469 16) 48),Z6532,(R u48 (R u16 Z2469 16) 48),(R u48 (R u16 Z2469 16) 48)⟩,⟨Z3575,(R Z7229 u31 31),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4821 u76 76) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1935,(R Z5609 u96 96),Z1935,Z1935⟩,⟨(R Z2745 u61 61),Z6760,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3782,(R (R Z7531 u31 31) u98 98),Z3782,Z3782⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35346 ok35346)
