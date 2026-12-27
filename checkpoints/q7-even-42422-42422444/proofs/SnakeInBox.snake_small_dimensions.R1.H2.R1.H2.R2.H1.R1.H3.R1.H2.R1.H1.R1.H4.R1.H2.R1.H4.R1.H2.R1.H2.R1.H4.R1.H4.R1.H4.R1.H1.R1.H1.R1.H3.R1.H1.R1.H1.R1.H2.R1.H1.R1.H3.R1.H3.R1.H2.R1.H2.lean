import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s30994 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 15033491552) (lf 90117) (lf 90117)) (node (lf 15235063971) (lf 8855392018564662329398) (lf 15235063971) (lf 15235063971)) (node (lf 1153027620231053472) (lf 1130484879725854732) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 7449927759) (lf 7969885227341442498568) (lf 7449927759) (lf 7449927759))) (node (node (lf 614411) (lf 1080949679992668188) (lf 614411) (lf 614411)) (node (lf 90068884532267569981440010) (lf 9150611983537613340730) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1810635) (lf 1130493677161185312) (lf 1810635) (lf 1810635)) (node (lf 8121139288) (lf 8781532965983954173972) (lf 8121139288) (lf 8121139288))) (node (node (lf 1220629) (lf 9150539918246993887276) (lf 1220629) (lf 1220629)) (node (lf 132504104607919) (lf 1026943867054456904) (lf 132504104607919) (lf 132504104607919)) (node (lf 66526426865737) (lf 1103486374122078256) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277077) (lf 855775195645329446) (lf 3277077) (lf 3277077))) (node (node (lf 14698373277) (lf 8265096207105371308084) (lf 14698373277) (lf 14698373277)) (node (lf 136901614297269) (lf 8855446081551400173658) (lf 136901614297269) (lf 136901614297269)) (node (lf 7181459523) (lf 7231754255613330292744) (lf 7181459523) (lf 7181459523)) (node (lf 1035913685262712860) (lf 909835983359918150) (lf 1035913685262712860) (lf 1035913685262712860)))) (node (node (node (lf 1597573) (lf 1026943869403299936) (lf 1597573) (lf 1597573)) (node (lf 125906229436579) (lf 1008906379203444790) (lf 125906229436579) (lf 125906229436579)) (node (lf 1613893) (lf 1103489670241091596) (lf 1613893) (lf 1613893)) (node (lf 7584153648) (lf 7010429357724455305228) (lf 7584153648) (lf 7584153648))) (node (node (lf 253963) (lf 8855419025868775440412) (lf 253963) (lf 253963)) (node (lf 26391299309580) (lf 116561118134336) (lf 26391299309580) (lf 26391299309580)) (node (lf 7449731143) (lf 1103475378200330276) (lf 7449731143) (lf 7449731143)) (node (lf 2105565) (lf 7305793441184017317910) (lf 2105565) (lf 2105565))) (node (node (lf 12147990677) (lf 9150593961442522431532) (lf 12147990677) (lf 12147990677)) (node (lf 3959873587) (lf 123159530176596) (lf 3959873587) (lf 3959873587)) (node (lf 14967070931) (lf 138001998348358) (lf 14967070931) (lf 14967070931)) (node (lf 3309863) (lf 972878686393663536) (lf 3309863) (lf 3309863))) (node (node (lf 10537312397) (lf 9150566944242804670516) (lf 10537312397) (lf 10537312397)) (node (lf 1531963) (lf 1035951066711900256) (lf 1531963) (lf 1531963)) (node (lf 1099008066820260004) (lf 7231799291609604079624) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 1026919680147488820))) (node (node (node (lf 2483200005) (lf 136347495776267) (lf 2483200005) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 8412580091001303466042) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027736542807803314182) (lf 1103478675661520916) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 2007251) (lf 7305658327697637818380) (lf 2007251) (lf 2007251))) (node (node (lf 1433759) (lf 819749695013699628) (lf 1433759) (lf 1433759)) (node (lf 7449485359) (lf 981890278997311552) (lf 7449485359) (lf 7449485359)) (node (lf 1843345) (lf 1130534359360454692) (lf 1843345) (lf 1843345)) (node (lf 17248821441) (lf 891813892027105312) (lf 17248821441) (lf 17248821441))) (node (node (lf 12282159251) (lf 8412535051706494795828) (lf 12282159251) (lf 12282159251)) (node (lf 29140413874196) (lf 8486529211176512684116) (lf 29140413874196) (lf 29140413874196)) (node (lf 6510338127) (lf 1130534361105285182) (lf 6510338127) (lf 6510338127)) (node (lf 3260741) (lf 999907981276201030) (lf 3260741) (lf 3260741))) (node (node (lf 12819095703) (lf 7084387493895012302902) (lf 12819095703) (lf 12819095703)) (node (lf 4362592287) (lf 1130480481410842632) (lf 4362592287) (lf 4362592287)) (node (lf 1108016365720617126) (lf 7453223270889304653832) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 102261695397895))) (node (node (node (lf 319495) (lf 8264979100320919928860) (lf 319495) (lf 319495)) (node (lf 11879620745) (lf 8855392020763685584954) (lf 11879620745) (lf 11879620745)) (node (lf 48933166948361) (lf 1130493676490096662) (lf 48933166948361) (lf 48933166948361)) (node (lf 2007221) (lf 891789699013197836) (lf 2007221) (lf 2007221))) (node (node (lf 1187977) (lf 864785693569187884) (lf 1187977) (lf 1187977)) (node (lf 16040583343) (lf 1008922871206674504) (lf 16040583343) (lf 16040583343)) (node (lf 46734814781461) (lf 1103478677137915946) (lf 46734814781461) (lf 46734814781461)) (node (lf 3293449) (lf 1071957877390688292) (lf 3293449) (lf 3293449))) (node (node (lf 14564139157) (lf 8265006135112823734324) (lf 14564139157) (lf 14564139157)) (node (lf 105015777091735) (lf 126458870415456) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510280736) (lf 1130525565817438282) (lf 6510280736) (lf 6510280736)) (node (lf 3342703) (lf 8781541996272953114686) (lf 3342703) (lf 3342703))) (node (node (lf 10805813393) (lf 9150449851752004452406) (lf 10805813393) (lf 10805813393)) (node (lf 35738356162593) (lf 1103486371437723656) (lf 35738356162593) (lf 35738356162593)) (node (lf 60480320782378) (lf 882806691161735176) (lf 60480320782378) (lf 60480320782378)) (lf 1105992)))) (node (node (node (node (lf 155655) (lf 1106026) (lf 155655) (lf 155655)) (node (lf 12013887651) (lf 125356540198966) (lf 12013887651) (lf 12013887651)) (node (lf 5033730115) (lf 1103472078054785036) (lf 5033730115) (lf 5033730115)) (node (lf 132507192058031) (lf 909801898499457032) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9887652990688889487364) (lf 8412670146501176623132) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 102816082649251) (lf 1080966172667363386) (lf 102816082649251) (lf 102816082649251)) (node (lf 1810629) (lf 134702523744288) (lf 1810629) (lf 1810629)) (node (lf 1153058410315284696) (lf 909808495569223700) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 46731190509573) (lf 126455380754476) (lf 46731190509573) (lf 46731190509573)) (node (lf 106114751766673) (lf 1117015860944044104) (lf 106114751766673) (lf 106114751766673)) (node (lf 136904298930389) (lf 1103490772168654896) (lf 136904298930389) (lf 136904298930389)) (node (lf 3277079) (lf 891803992664358950) (lf 3277079) (lf 3277079))) (node (node (lf 119857371906194) (lf 8855392017465150701620) (lf 119857371906194) (lf 119857371906194)) (node (lf 1515703) (lf 8855464095949909688410) (lf 1515703) (lf 1515703)) (node (lf 15369789603) (lf 8190984947447971807240) (lf 15369789603) (lf 15369789603)) (node (lf 1116978477548142603) (lf 1071965570348154950) (lf 1116978477548142603) (lf 1116978477548142603)))) (node (node (node (lf 1335443) (lf 1080987063388209163) (lf 1335443) (lf 1335443)) (node (lf 12148056197) (lf 1026920777712959542) (lf 12148056197) (lf 12148056197)) (node (lf 15369543875) (lf 1130525561656688652) (lf 15369543875) (lf 15369543875)) (node (lf 17248952497) (lf 7969660049559096819724) (lf 17248952497) (lf 17248952497))) (node (node (lf 647175) (lf 9150593952646429409308) (lf 647175) (lf 647175)) (node (lf 97318390292621) (lf 8486457142587358347328) (lf 97318390292621) (lf 97318390292621)) (node (lf 1827023) (lf 138001058660388) (lf 1827023) (lf 1827023)) (node (lf 1153058959936815324) (lf 972859989864153110) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 14295670933) (lf 9150611975841031946284) (lf 14295670933) (lf 14295670933)) (node (lf 12148170915) (lf 131955623329876) (lf 12148170915) (lf 12148170915)) (node (lf 15101305051) (lf 138003608961118) (lf 15101305051) (lf 15101305051)) (node (lf 3244331) (lf 891809490222497840) (lf 3244331) (lf 3244331))) (node (node (lf 4228128799) (lf 8855446060660679245876) (lf 4228128799) (lf 4228128799)) (node (lf 4161232938) (lf 9150666047623862812768) (lf 4161232938) (lf 4161232938)) (node (lf 1892455) (lf 6125039683181291503624) (lf 1892455) (lf 1892455)) (lf 1080962874132037643))) (node (node (node (lf 10000343173) (lf 8043591149838238384156) (lf 10000343173) (lf 10000343173)) (node (lf 15503581351) (lf 954865381221662778) (lf 15503581351) (lf 15503581351)) (node (lf 113263053914246) (lf 1103486372243030036) (lf 113263053914246) (lf 113263053914246)) (node (lf 2023635) (lf 8191120057635816423436) (lf 2023635) (lf 2023635))) (node (node (lf 1187857) (lf 8486322023603420708908) (lf 1187857) (lf 1187857)) (node (lf 4228243495) (lf 8486511185782886891584) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 138001058676774) (lf 1728595) (lf 1728595)) (node (lf 3195139) (lf 7305766425083811184672) (lf 3195139) (lf 3195139))) (node (node (lf 14563860629) (lf 9150404814656219037748) (lf 14563860629) (lf 14563860629)) (node (lf 1098979476296319124) (lf 1035944469642133588) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 123710025195727) (lf 1103500669115629636) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260743) (lf 111063023288394) (lf 3260743) (lf 3260743))) (node (node (lf 35736342749213) (lf 8043618185729653817398) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115691405487) (lf 1130485978969063432) (lf 106115691405487) (lf 106115691405487)) (node (lf 57731273498697) (lf 7305658325498614562824) (lf 57731273498697) (lf 57731273498697)) (lf 1116994970222805003))) (node (node (node (lf 1368199) (lf 9150422815860589019164) (lf 1368199) (lf 1368199)) (node (lf 101166882275492) (lf 125356808634426) (lf 101166882275492) (lf 101166882275492)) (node (lf 58829174300739) (lf 134702523662358) (lf 58829174300739) (lf 58829174300739)) (node (lf 8121147447) (lf 972854492306014220) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 981879282807144492) (lf 1204243) (lf 1204243)) (node (lf 62126769446959) (lf 1080980466318344264) (lf 62126769446959) (lf 62126769446959)) (node (lf 46734747664404) (lf 1103486373719425066) (lf 46734747664404) (lf 46734747664404)) (node (lf 3244301) (lf 828755801064947750) (lf 3244301) (lf 3244301))) (node (node (lf 14564139145) (lf 8855301945472603127860) (lf 14564139145) (lf 14564139145)) (node (lf 105015642742935) (lf 126459138850916) (lf 105015642742935) (lf 105015642742935)) (node (lf 17248821471) (lf 134704670769240) (lf 17248821471) (lf 17248821471)) (node (lf 1105931) (lf 8781623061066245931070) (lf 1105931) (lf 1105931))) (node (node (lf 123708011454621) (lf 1008906378532159542) (lf 123708011454621) (lf 123708011454621)) (node (lf 4362469408) (lf 1130512367248523272) (lf 4362469408) (lf 4362469408)) (node (lf 16175177901) (lf 101164197412872) (lf 16175177901) (lf 16175177901)) (lf 9060565064)))) (node (node (node (node (lf 548875) (lf 16644104312) (lf 548875) (lf 548875)) (node (lf 55528357404707) (lf 136351656640566) (lf 55528357404707) (lf 55528357404707)) (node (lf 14161584323) (lf 1103475376589717516) (lf 14161584323) (lf 14161584323)) (node (lf 131957436039342) (lf 1071931485487693832) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 95118293049477) (lf 119857237147676) (lf 95118293049477) (lf 95118293049477)) (node (lf 102266125508770) (lf 12885491776) (lf 102266125508770) (lf 102266125508770)) (node (lf 1941645) (lf 1103490771094913056) (lf 1941645) (lf 1941645)) (node (lf 1153058410180837560) (lf 7305631311597431685142) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 10182981059645083369476) (lf 8486484153190006341676) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16174686353) (lf 1117018059967332424) (lf 16174686353) (lf 16174686353)) (node (lf 136354476007636) (lf 1130522265537675312) (lf 136354476007636) (lf 136354476007636)) (node (lf 3211553) (lf 972878685991010346) (lf 3211553) (lf 3211553))) (node (node (lf 1286173) (lf 125356405981236) (lf 1286173) (lf 1286173)) (node (lf 12953526453) (lf 9150621008329054142554) (lf 12953526453) (lf 12953526453)) (node (lf 57731139264581) (lf 7231790284410349322248) (lf 57731139264581) (lf 57731139264581)) (lf 1008900880973791243))) (node (node (node (lf 1089541) (lf 125351439925259) (lf 1089541) (lf 1089541)) (node (lf 125905692565637) (lf 9150620988537844842550) (lf 125905692565637) (lf 125905692565637)) (node (lf 15369543813) (lf 1130485979774369812) (lf 15369543813) (lf 15369543813)) (node (lf 974899) (lf 7305586270103599759372) (lf 974899) (lf 974899))) (node (node (lf 81605370723245044590002182) (lf 1116978477548781596) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1062946280693907620) (lf 123158187999296) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040714443) (lf 1130511269615927332) (lf 16040714443) (lf 16040714443)) (node (lf 7919747134) (lf 738678306798600224) (lf 7919747134) (lf 7919747134))) (node (node (lf 117110136283269) (lf 1080958476085968940) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282388627) (lf 981901274113589332) (lf 12282388627) (lf 12282388627)) (node (lf 15101305045) (lf 138004682702958) (lf 15101305045) (lf 15101305045)) (node (lf 3244337) (lf 972881985465417790) (lf 3244337) (lf 3244337))) (node (node (lf 6375858207) (lf 8855464075059188760628) (lf 6375858207) (lf 6375858207)) (node (lf 12550824107) (lf 1080989262411546724) (lf 12550824107) (lf 12550824107)) (node (lf 61029808136231) (lf 7231844327605877866504) (lf 61029808136231) (lf 61029808136231)) (lf 864791188308672523))) (node (node (node (lf 11074117765) (lf 9150395794262824747036) (lf 11074117765) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 1026922976333332538) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035941177349128326) (lf 1130514567077117972) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2056371) (lf 891813890684928012) (lf 2056371) (lf 2056371))) (node (node (lf 2214731785) (lf 7084387488397454164012) (lf 2214731785) (lf 2214731785)) (node (lf 11879702695) (lf 9150611986836148224064) (lf 11879702695) (lf 11879702695)) (node (lf 14698586323) (lf 1130512369261789222) (lf 14698586323) (lf 14698586323)) (node (lf 3260675) (lf 7969885240535582031904) (lf 3260675) (lf 3260675))) (node (node (lf 12416376969) (lf 8412553066105004310580) (lf 12416376969) (lf 12416376969)) (node (lf 1499191) (lf 9150666041026793046100) (lf 1499191) (lf 1499191)) (node (lf 1008928926708908190) (lf 1130534361507938372) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195211) (lf 122058139566174) (lf 3195211) (lf 3195211))) (node (node (lf 53330676293649) (lf 9150422830154240180278) (lf 53330676293649) (lf 53330676293649)) (node (lf 105015911309471) (lf 1130493675550572552) (lf 105015911309471) (lf 105015911309471)) (node (lf 66528037642341) (lf 6494019600652427411464) (lf 66528037642341) (lf 66528037642341)) (lf 1008911878707740736))) (node (node (node (lf 9740205138888510980100) (lf 864776897476165660) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 101166882259080) (lf 8486484160886587736122) (lf 101166882259080) (lf 101166882259080)) (node (lf 12175328513094792527882) (lf 1103490770423824406) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16712130791) (lf 765693307493105684) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220755) (lf 1116987273641525292) (lf 1220755) (lf 1220755)) (node (lf 62126769446929) (lf 15301640264) (lf 62126769446929) (lf 62126769446929)) (node (lf 9003002018649834406084) (lf 1130514568553513002) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3211535) (lf 882806693175001126) (lf 3211535) (lf 3211535))) (node (node (lf 972878684649324680) (lf 981883680853655604) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 9076653869361651925158) (lf 15435907174) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17248821465) (lf 1130534363252768862) (lf 17248821465) (lf 17248821465)) (node (lf 819740903148535836) (lf 7453376426261984362564) (lf 819740903148535836) (lf 819740903148535836))) (node (node (lf 8265006124671624773776) (lf 1080963973643829302) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115691323553) (lf 1130522262853320712) (lf 106115691323553) (lf 106115691323553)) (node (lf 1957999) (lf 7969849198544423469064) (lf 1957999) (lf 1957999)) (lf 14227767307)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026940570868416602) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611185315) (lf 981884781439172662) (lf 11611185315) (lf 11611185315)) (node (lf 15235342531) (lf 134702523580428) (lf 15235342531) (lf 15235342531)) (node (lf 62129856913457) (lf 6124985642184786214924) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 774704907479523460) (lf 131951865233436) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 26941055131661) (lf 1035933474257174592) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302214727) (lf 1130525562998865952) (lf 5302214727) (lf 5302214727)) (node (lf 2056429) (lf 747680008495218710) (lf 2056429) (lf 2056429))) (node (node (lf 99516339626131) (lf 8412724198492798189612) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691421747) (lf 131948912394312) (lf 3691421747) (lf 3691421747)) (node (lf 6308978770) (lf 1130534360165761072) (lf 6308978770) (lf 6308978770)) (node (lf 3162407) (lf 7969849217236121141290) (lf 3162407) (lf 3162407))) (node (node (lf 1946320908) (lf 136351522422836) (lf 1946320908) (lf 1946320908)) (node (lf 1581241) (lf 8486529217773582450784) (lf 1581241) (lf 1581241)) (node (lf 55531914428452) (lf 8191020976244990836744) (lf 55531914428452) (lf 55531914428452)) (lf 819754097288069172))) (node (node (node (lf 4630585349) (lf 1117018059967332363) (lf 4630585349) (lf 4630585349)) (node (lf 30239724199971) (lf 864793387868880954) (lf 30239724199971) (lf 30239724199971)) (node (lf 56629748359235) (lf 1103473178103300116) (lf 56629748359235) (lf 56629748359235)) (node (lf 64877763379250) (lf 8191075021639542636556) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 1695889) (lf 8043591158634331406380) (lf 1695889) (lf 1695889)) (node (lf 1433647) (lf 131954281152576) (lf 1433647) (lf 1433647)) (node (lf 1843407) (lf 1103500666968145956) (lf 1843407) (lf 1843407)) (node (lf 17249018081) (lf 7305676353091263610912) (lf 17249018081) (lf 17249018081))) (node (node (lf 1252017190627065862) (lf 819754093060210740) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1482805) (lf 8486511196778003169364) (lf 1482805) (lf 1482805)) (node (lf 14832803997) (lf 1103500668712976446) (lf 14832803997) (lf 14832803997)) (node (lf 3350935) (lf 972885284000301124) (lf 3350935) (lf 3350935))) (node (node (lf 14966595743) (lf 9150620987438333214772) (lf 14966595743) (lf 14966595743)) (node (lf 4362592315) (lf 1117019159479009382) (lf 4362592315) (lf 4362592315)) (node (lf 1108016365720846534) (lf 720650714149552136) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 981884783385329718))) (node (node (node (lf 13221798021) (lf 8412535038512355262492) (lf 13221798021) (lf 13221798021)) (node (lf 12416589991) (lf 1116994970222919738) (lf 12416589991) (lf 12416589991)) (node (lf 57730333745223) (lf 137998642249748) (lf 57730333745223) (lf 57730333745223)) (node (lf 9224480056518695862450) (lf 8781505939988143390732) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11879456909) (lf 864785691287486508) (lf 11879456909) (lf 11879456909)) (node (lf 12819226795) (lf 1080969471202246720) (lf 12819226795) (lf 12819226795)) (node (lf 14698569875) (lf 134701315325990) (lf 14698569875) (lf 14698569875)) (node (lf 3178761) (lf 828755800930730020) (lf 3178761) (lf 3178761))) (node (node (lf 12416458901) (lf 864790089333997620) (lf 12416458901) (lf 12416458901)) (node (lf 531458844581576726) (lf 14630600794) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 53332690018337) (lf 134703462809670) (lf 53332690018337) (lf 53332690018337)) (node (lf 3318163) (lf 8191237178713918963774) (lf 3318163) (lf 3318163))) (node (node (lf 10625756967207516225552) (lf 8043645207327418089526) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 864796144299262110) (lf 1103478674856214536) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 61030076604459) (lf 7305703361494888349704) (lf 61030076604459) (lf 61030076604459)) (lf 105560230330379))) (node (node (node (lf 1122437) (lf 1008892084880998428) (lf 1122437) (lf 1122437)) (node (lf 58827831877675) (lf 1008908578226700346) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698504387) (lf 1130525562327777302) (lf 14698504387) (lf 14698504387)) (node (lf 2039929) (lf 7305793440084505690132) (lf 2039929) (lf 2039929))) (node (node (lf 12013723795) (lf 8412670155297269645356) (lf 12013723795) (lf 12013723795)) (node (lf 11879702701) (lf 16643981384) (lf 11879702701) (lf 11879702701)) (node (lf 9003002018649834291348) (lf 138000118644778) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3326223) (lf 999900283486847014) (lf 3326223) (lf 3326223))) (node (node (lf 12550660253) (lf 98963160629300) (lf 12550660253) (lf 12550660253)) (node (lf 9076653868811560468630) (lf 16643981418) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1859683) (lf 5534653800828964536328) (lf 1859683) (lf 1859683)) (node (lf 10469212171) (lf 972885278631592004) (lf 10469212171) (lf 10469212171))) (node (node (lf 2886000675) (lf 8265096208204882935862) (lf 2886000675) (lf 2886000675)) (node (lf 141300197630113) (lf 137997836943368) (lf 141300197630113) (lf 141300197630113)) (node (lf 7584211023) (lf 7969876220142187741192) (lf 7584211023) (lf 7584211023)) (lf 1117009264881107028))))) (node (node (node (node (node (lf 155653) (lf 15033171979) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 9150539923744552026166) (lf 11476983971) (lf 11476983971)) (node (lf 1153027619828400288) (lf 1103464381473275916) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 7449927727) (lf 8191246156226359771144) (lf 7449927727) (lf 7449927727))) (node (node (lf 1155085) (lf 1116978477548503068) (lf 1155085) (lf 1155085)) (node (lf 96218878664867) (lf 1035930175990972474) (lf 96218878664867) (lf 96218878664867)) (node (lf 1941707) (lf 1130494776672829472) (lf 1941707) (lf 1941707)) (node (lf 8121024600) (lf 7969885233938512265236) (lf 8121024600) (lf 8121024600))) (node (node (lf 29139004465171) (lf 119858310889516) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953460909) (lf 1035951066443415624) (lf 12953460909) (lf 12953460909)) (node (lf 66526963769417) (lf 1130507971886301232) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162391) (lf 8781505954281794551846) (lf 3162391) (lf 3162391))) (node (node (lf 14698373279) (lf 8412670159695316156468) (lf 14698373279) (lf 14698373279)) (node (lf 12953526455) (lf 9150593986731289870426) (lf 12953526455) (lf 12953526455)) (node (lf 7181459491) (lf 7305541231908302716936) (lf 7181459491) (lf 7181459491)) (node (lf 85770967531548) (lf 8191327255104513048646) (lf 85770967531548) (lf 85770967531548)))) (node (node (node (lf 1204359) (lf 1026943867054456843) (lf 1204359) (lf 1204359)) (node (lf 12148121765) (lf 8855446061760190873654) (lf 12148121765) (lf 12148121765)) (node (lf 55531042054213) (lf 1103490769752735756) (lf 55531042054213) (lf 55531042054213)) (node (lf 17248952559) (lf 7231790286609372577804) (lf 17248952559) (lf 17248952559))) (node (node (lf 385035) (lf 9150566931048665137180) (lf 385035) (lf 385035)) (node (lf 24741830492172) (lf 8043735284817523802176) (lf 24741830492172) (lf 24741830492172)) (node (lf 7449862223) (lf 1130496975964553252) (lf 7449862223) (lf 7449862223)) (node (lf 2007277) (lf 882787997316579350) (lf 2007277) (lf 2007277))) (node (node (lf 14295474325) (lf 8486529189186280128556) (lf 14295474325) (lf 14295474325)) (node (lf 3959840787) (lf 125358553464916) (lf 3959840787) (lf 3959840787)) (node (lf 14967070923) (lf 134703731900490) (lf 14967070923) (lf 14967070923)) (node (lf 3326247) (lf 101166881767472) (lf 3326247) (lf 3326247))) (node (node (lf 990879889489035404) (lf 8412724202890844700724) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 34638576115755) (lf 9150621011627589025888) (lf 34638576115755) (lf 34638576115755)) (node (lf 1099004218327990436) (lf 7305586267904576503816) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 1026919677798285323))) (node (node (node (lf 4630683653) (lf 1117024657037197323) (lf 4630683653) (lf 4630683653)) (node (lf 12282290339) (lf 8486367067296275890234) (lf 12282290339) (lf 12282290339)) (node (lf 12027736546106405347334) (lf 1130500273425743892) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 2007219) (lf 828755799320117260) (lf 2007219) (lf 2007219))) (node (node (lf 1695903) (lf 100067101294636) (lf 1695903) (lf 1695903)) (node (lf 3154468903) (lf 8855419045659984740416) (lf 3154468903) (lf 3154468903)) (node (lf 1974417) (lf 1130496976098770982) (lf 1974417) (lf 1974417)) (node (lf 1157561459784024256) (lf 972878685319921696) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 12282224791) (lf 8486322028001467220020) (lf 12282224791) (lf 12282224791)) (node (lf 3557064724) (lf 1026937270387376212) (lf 3557064724) (lf 3557064724)) (node (lf 6510338079) (lf 1103490773510832196) (lf 6510338079) (lf 6510338079)) (node (lf 3162439) (lf 108864000032838) (lf 3162439) (lf 3162439))) (node (node (lf 14966579351) (lf 837769591081353270) (lf 14966579351) (lf 14966579351)) (node (lf 4228341815) (lf 1103463281693196296) (lf 4228341815) (lf 4228341815)) (node (lf 9076870067985174806694) (lf 738665112659066888) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 102263641948218))) (node (node (node (lf 581639) (lf 8412553052910864777244) (lf 581639) (lf 581639)) (node (lf 12416491657) (lf 9150539925943575281722) (lf 12416491657) (lf 12416491657)) (node (lf 57729259970569) (lf 1130494776001740822) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023543) (lf 8781541968785162420236) (lf 2023543) (lf 2023543))) (node (node (lf 11879587985) (lf 9150449846254446313516) (lf 11879587985) (lf 11879587985)) (node (lf 8781505959783715651750) (lf 1026937269984591944) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48933972254741) (lf 1130500274902138922) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326217) (lf 7969885242734605287460) (lf 3326217) (lf 3326217))) (node (node (lf 12416458889) (lf 8412580087702768582708) (lf 12416458889) (lf 12416458889)) (node (lf 101717107859607) (lf 15033253984) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101321437) (lf 134703731245130) (lf 15101321437) (lf 15101321437)) (node (lf 3252619) (lf 909831585313407038) (lf 3252619) (lf 3252619))) (node (node (lf 12953329821) (lf 954863182198407222) (lf 12953329821) (lf 12953329821)) (node (lf 4362584112) (lf 1130507969201946632) (lf 4362584112) (lf 4362584112)) (node (lf 58830449360938) (lf 891813890416492552) (lf 58830449360938) (lf 58830449360938)) (lf 123154362794056)))) (node (node (node (node (lf 286727) (lf 868363) (lf 286727) (lf 286727)) (node (lf 15235113123) (lf 126456051843126) (lf 15235113123) (lf 15235113123)) (node (lf 5033746499) (lf 1130493675819008012) (lf 5033746499) (lf 5033746499)) (node (lf 131957436235982) (lf 8191327221019652587528) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 95118293082253) (lf 954848890023739420) (lf 95118293082253) (lf 95118293082253)) (node (lf 837765199746654370) (lf 1116994970223198266) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1941701) (lf 138001058627616) (lf 1941701) (lf 1941701)) (node (lf 1153058410315284664) (lf 972858890352525332) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 46732801187861) (lf 11543593004) (lf 46732801187861) (lf 46732801187861)) (node (lf 132504104607917) (lf 1035953265466703944) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101272277) (lf 1130512369932877872) (lf 15101272277) (lf 15101272277)) (node (lf 3293463) (lf 972868785957175334) (lf 3293463) (lf 3293463))) (node (node (lf 119859250970780) (lf 9150539922645040398388) (lf 119859250970780) (lf 119859250970780)) (node (lf 16711622839) (lf 9150612001129799385178) (lf 16711622839) (lf 16711622839)) (node (lf 15504007363) (lf 630578721601978376) (lf 15504007363) (lf 15504007363)) (node (lf 810742494416699399) (lf 972888577166475338) (lf 810742494416699399) (lf 810742494416699399)))) (node (node (node (lf 1597587) (lf 1117015860944044039) (lf 1597587) (lf 1597587)) (node (lf 15369412773) (lf 8855464076158700388406) (lf 15369412773) (lf 15369412773)) (node (lf 125908377182403) (lf 134699570495500) (lf 125908377182403) (lf 125908377182403)) (node (lf 1153054011731837104) (lf 8191020978444014092300) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 385055) (lf 8486529180390187106332) (lf 385055) (lf 385055)) (node (lf 95119232770189) (lf 954868681233039424) (lf 95119232770189) (lf 95119232770189)) (node (lf 1958095) (lf 1103486373316771876) (lf 1958095) (lf 1958095)) (node (lf 7986733119) (lf 999881587628425238) (lf 7986733119) (lf 7986733119))) (node (node (lf 99516339626117) (lf 1035922479409578028) (lf 99516339626117) (lf 99516339626117)) (node (lf 12148170899) (lf 136353669906516) (lf 12148170899) (lf 12148170899)) (node (lf 14832853205) (lf 16443179112) (lf 14832853205) (lf 14832853205)) (node (lf 3309867) (lf 972874283515314224) (lf 3309867) (lf 3309867))) (node (node (lf 6375612447) (lf 9150593965840568942644) (lf 6375612447) (lf 6375612447)) (node (lf 3959832618) (lf 1035953265735155812) (lf 3959832618) (lf 3959832618)) (node (lf 61029942616135) (lf 6272613635771236352008) (lf 61029942616135) (lf 61029942616135)) (lf 1116991671687872519))) (node (node (node (lf 11074084997) (lf 8412526031313100505116) (lf 11074084997) (lf 11074084997)) (node (lf 15503646887) (lf 12482838586) (lf 15503646887) (lf 15503646887)) (node (lf 1035941177349128326) (lf 1130507970007253012) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2023603) (lf 8781415867995595816972) (lf 2023603) (lf 2023603))) (node (node (lf 1140957193) (lf 819749697295401004) (lf 1140957193) (lf 1140957193)) (node (lf 7449468967) (lf 1008911876761583680) (lf 7449468967) (lf 7449468967)) (node (lf 6107603027) (lf 1130507971215212582) (lf 6107603027) (lf 6107603027)) (node (lf 3219847) (lf 855771897110446112) (lf 3219847) (lf 3219847))) (node (node (lf 10805764233) (lf 837768491569725492) (lf 10805764233) (lf 10805764233)) (node (lf 9002839869819446395028) (lf 8855473099850629562452) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123160269373646) (lf 1103503967650562116) (lf 123160269373646) (lf 123160269373646)) (node (lf 3293511) (lf 999917876880851032) (lf 3293511) (lf 3293511))) (node (node (lf 35736342732817) (lf 8412553067204515938358) (lf 35736342732817) (lf 35736342732817)) (node (lf 106115691405471) (lf 1103469878763061256) (lf 106115691405471) (lf 106115691405471)) (node (lf 66528037642343) (lf 7453232278088559411208) (lf 66528037642343) (lf 66528037642343)) (lf 12886007872))) (node (node (node (lf 1630343) (lf 7822284264148849655836) (lf 1630343) (lf 1630343)) (node (lf 96768164659336) (lf 126456320278586) (lf 96768164659336) (lf 96768164659336)) (node (lf 58829979639883) (lf 138001058545686) (lf 58829979639883) (lf 58829979639883)) (node (lf 974951) (lf 675621314945531924) (lf 974951) (lf 974951))) (node (node (lf 1543675923) (lf 1008900880974020652) (lf 1543675923) (lf 1543675923)) (node (lf 35737416605713) (lf 1117009263874179144) (lf 35737416605713) (lf 35737416605713)) (node (lf 48384216432660) (lf 1130507971483648042) (lf 48384216432660) (lf 48384216432660)) (node (lf 3260685) (lf 828759099599880230) (lf 3260685) (lf 3260685))) (node (node (lf 828750302433935496) (lf 9150449850652492824628) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 135802505322663) (lf 15301689444) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101321377) (lf 1103512765085892696) (lf 15101321377) (lf 15101321377)) (node (lf 126452897726475) (lf 999903577860980798) (lf 126452897726475) (lf 126452897726475))) (node (node (lf 12953329809) (lf 1026920777310076982) (lf 12953329809) (lf 12953329809)) (node (lf 106115691389105) (lf 1103492968507588616) (lf 106115691389105) (lf 106115691389105)) (node (lf 1941733) (lf 1071957875511640072) (lf 1941733) (lf 1941733)) (lf 131950455947336)))) (node (node (node (node (lf 286739) (lf 16643981323) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 8265123229802647207990) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235326147) (lf 1130496974353940492) (lf 15235326147) (lf 15235326147)) (node (lf 1080995317645164718) (lf 5534689831825006821388) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10537246853) (lf 123155772080156) (lf 10537246853) (lf 10537246853)) (node (lf 102266259726498) (lf 981890277923422272) (lf 102266259726498) (lf 102266259726498)) (node (lf 15906414733) (lf 1130512368859136032) (lf 15906414733) (lf 15906414733)) (node (lf 2056411) (lf 720658410730946582) (lf 2056411) (lf 2056411))) (node (node (lf 10537312403) (lf 981879283881033772) (lf 10537312403) (lf 10537312403)) (node (lf 132504104607889) (lf 126450951569480) (lf 132504104607889) (lf 132504104607889)) (node (lf 1794139) (lf 1130525564072607792) (lf 1794139) (lf 1794139)) (node (lf 3244321) (lf 101166479114282) (lf 3244321) (lf 3244321))) (node (node (lf 18143888187405) (lf 126455917625396) (lf 18143888187405) (lf 18143888187405)) (node (lf 1515701) (lf 1080983764853407834) (lf 1515701) (lf 1515701)) (node (lf 57731139018789) (lf 7305577260705321746440) (lf 57731139018789) (lf 57731139018789)) (lf 94565113888779))) (node (node (node (lf 872488965) (lf 1080989263955099748) (lf 872488965) (lf 872488965)) (node (lf 125906229436549) (lf 1080963973644107830) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377182341) (lf 1103469879568367636) (lf 125908377182341) (lf 125908377182341)) (node (lf 811091) (lf 675616916899020812) (lf 811091) (lf 811091))) (node (node (lf 1187975) (lf 9150666010240467468316) (lf 1187975) (lf 1187975)) (node (lf 1062946280693907596) (lf 125357211287616) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14966972615) (lf 1103490771363348516) (lf 14966972615) (lf 14966972615)) (node (lf 7919616062) (lf 828753601639006240) (lf 7919616062) (lf 7919616062))) (node (node (lf 7822230220957683957892) (lf 1116987273641803820) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12550824099) (lf 8855419056655101018196) (lf 12550824099) (lf 12550824099)) (node (lf 1843421) (lf 1103489673596534846) (lf 1843421) (lf 1843421)) (node (lf 3260721) (lf 104465953521726) (lf 3260721) (lf 3260721))) (node (node (lf 1319071) (lf 9150611980239078457396) (lf 1319071) (lf 1319071)) (node (lf 1126004372998078634) (lf 1117018059967381604) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 131407143526567) (lf 7305631303900850290696) (lf 131407143526567) (lf 131407143526567)) (lf 100064618414134))) (node (node (node (lf 13221601413) (lf 819740898920677404) (lf 13221601413) (lf 13221601413)) (node (lf 11879637157) (lf 1035930175722291258) (lf 11879637157) (lf 11879637157)) (node (lf 48933166964805) (lf 1103500665894404116) (lf 48933166964805) (lf 48933166964805)) (node (lf 1859795) (lf 101164465848332) (lf 1859795) (lf 1859795))) (node (node (lf 3288473609) (lf 837764093523214380) (lf 3288473609) (lf 3288473609)) (node (lf 12819243183) (lf 1035933474525855808) (lf 12819243183) (lf 12819243183)) (node (lf 14295916739) (lf 1130514568285077542) (lf 14295916739) (lf 14295916739)) (node (lf 3285391) (lf 891800694129475616) (lf 3285391) (lf 3285391))) (node (node (lf 14563860617) (lf 837768493851426868) (lf 14563860617) (lf 14563860617)) (node (lf 34638307581975) (lf 123159932829786) (lf 34638307581975) (lf 34638307581975)) (node (lf 123160269275294) (lf 1130514570432561222) (lf 123160269275294) (lf 123160269275294)) (node (lf 3244363) (lf 1071978769453793374) (lf 3244363) (lf 3244363))) (node (node (lf 10625612834976808796176) (lf 864791188845625398) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 7084410014100092207262) (lf 1103473177297993736) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 62129454227529) (lf 7305676339897124077576) (lf 62129454227529) (lf 62129454227529)) (lf 1026926277217255488))) (node (node (node (lf 9740205138888510980100) (lf 9150449837458353291292) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1400875) (lf 981886980462428218) (lf 1400875) (lf 1400875)) (node (lf 12175328519692063694858) (lf 1130512368188047382) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16712130743) (lf 792714905257377812) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013707411) (lf 116559775957036) (lf 12013707411) (lf 12013707411)) (node (lf 11215908654132681342992) (lf 15435874376) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9003002018649834406036) (lf 1103500667370799146) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3244303) (lf 891813892429758502) (lf 3244303) (lf 3244303))) (node (node (lf 972878685320429704) (lf 1008905279020531764) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 9076653869361651925142) (lf 131956831289446) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272225) (lf 134706147213416) (lf 15101272225) (lf 15101272225)) (node (lf 819740897712504843) (lf 7969885260326791331908) (lf 819740897712504843) (lf 819740897712504843))) (node (node (lf 1335331) (lf 1116992771199664182) (lf 1335331) (lf 1335331)) (node (lf 106115288670369) (lf 1103503963624030216) (lf 106115288670369) (lf 106115288670369)) (node (lf 62129856929895) (lf 855758702970912776) (lf 62129856929895) (lf 62129856929895)) (lf 1026937272333533268)))) (node (node (node (node (lf 1106053) (lf 1080983764853276683) (lf 1106053) (lf 1106053)) (node (lf 12148056227) (lf 8855419040162426601526) (lf 12148056227) (lf 12148056227)) (node (lf 14161633475) (lf 138001058463756) (lf 14161633475) (lf 14161633475)) (node (lf 7584202856) (lf 6272559594774731063308) (lf 7584202856) (lf 7584202856))) (node (node (lf 253969) (lf 136349911810076) (lf 253969) (lf 253969)) (node (lf 24741897609229) (lf 105560230395968) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989323) (lf 134700912672800) (lf 6375989323) (lf 6375989323)) (node (lf 2056413) (lf 972878684648833046) (lf 2056413) (lf 2056413))) (node (node (lf 117108525670547) (lf 8486511174787770613804) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959857203) (lf 136347495776328) (lf 3959857203) (lf 3959857203)) (node (lf 6308978762) (lf 138001461477438) (lf 6308978762) (lf 6308978762)) (node (lf 3211559) (lf 855777394668585002) (lf 3211559) (lf 3211559))) (node (node (lf 17594132365324) (lf 8265123228703135580212) (lf 17594132365324) (lf 17594132365324)) (node (lf 16711688377) (lf 1026943867457142880) (lf 16711688377) (lf 16711688377)) (node (lf 57181383196708) (lf 666607518621007880) (lf 57181383196708) (lf 57181383196708)) (lf 954862086109429812))) (node (node (node (lf 1409392645) (lf 126452897759334) (lf 1409392645) (lf 1409392645)) (node (lf 10846928735012479320070) (lf 7822284280641524072506) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 56630151028807) (lf 1130494775867523092) (lf 56630151028807) (lf 56630151028807)) (node (lf 2023669) (lf 720652913172807692) (lf 2023669) (lf 2023669))) (node (node (lf 1302663) (lf 8264952087519248678956) (lf 1302663) (lf 1302663)) (node (lf 3288719403) (lf 136352327729216) (lf 3288719403) (lf 3288719403)) (node (lf 1974479) (lf 1130525563267301412) (lf 1974479) (lf 1974479)) (node (lf 17249018049) (lf 765699904562872352) (lf 17249018049) (lf 17249018049))) (node (node (lf 1252030384766599174) (lf 100067638165556) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 29140480991253) (lf 1008922871877861460) (lf 29140480991253) (lf 29140480991253)) (node (lf 1810589) (lf 1130525565012131902) (lf 1810589) (lf 1810589)) (node (lf 3178821) (lf 107764488405060) (lf 3178821) (lf 3178821))) (node (node (lf 1302679) (lf 1080962874132480052) (lf 1302679) (lf 1302679)) (node (lf 35738356211759) (lf 9150666050922397696102) (lf 35738356211759) (lf 35738356211759)) (node (lf 1108016365720846502) (lf 8781370829800298774536) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 1008906378532012043))) (node (node (node (lf 1105927) (lf 8486322014807327686684) (lf 1105927) (lf 1105927)) (node (lf 11879637129) (lf 8265096210403906191418) (lf 11879637129) (lf 11879637129)) (node (lf 48933166964745) (lf 1103512760522489876) (lf 48933166964745) (lf 48933166964745)) (node (lf 2040053) (lf 7305793435686459179020) (lf 2040053) (lf 2040053))) (node (node (lf 1187981) (lf 7822284272944942678060) (lf 1187981) (lf 1187981)) (node (lf 16040452267) (lf 1116998268758081600) (lf 16040452267) (lf 16040452267)) (node (lf 1744981) (lf 137999850209318) (lf 1744981) (lf 1744981)) (node (lf 3211529) (lf 828759099465662500) (lf 3211529) (lf 3211529))) (node (node (lf 14563942549) (lf 7822284277342989189172) (lf 14563942549) (lf 14563942549)) (node (lf 531454995955236886) (lf 131956025983066) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 6510329944) (lf 138001997692998) (lf 6510329944) (lf 6510329944)) (node (lf 3342687) (lf 7453376422963449479230) (lf 3342687) (lf 3342687))) (node (node (lf 10805829789) (lf 8412580088802280210486) (lf 10805829789) (lf 10805829789)) (node (lf 864796144030826654) (lf 1130500272620437512) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 58830516477995) (lf 7453277314084833198088) (lf 58830516477995) (lf 58830516477995)) (lf 1080969471201902603))) (node (node (node (lf 1187977) (lf 1026906483658915868) (lf 1187977) (lf 1187977)) (node (lf 58827831894059) (lf 8486529196882861523002) (lf 58827831894059) (lf 58827831894059)) (node (lf 120410416439491) (lf 134700241584150) (lf 120410416439491) (lf 120410416439491)) (node (lf 66528440295513) (lf 7969876226739257507860) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14161207443) (lf 8486457131592242069548) (lf 14161207443) (lf 14161207443)) (node (lf 132503030849709) (lf 1035947767908483144) (lf 132503030849709) (lf 132503030849709)) (node (lf 1777753) (lf 1130534359763107882) (lf 1777753) (lf 1777753)) (node (lf 3178773) (lf 101166210678822) (lf 3178773) (lf 3178773))) (node (node (lf 14698143901) (lf 1080962874132201524) (lf 14698143901) (lf 14698143901)) (node (lf 106115288719541) (lf 136355548954736) (lf 106115288719541) (lf 106115288719541)) (node (lf 6913040483) (lf 5903588682303826657288) (lf 6913040483) (lf 6913040483)) (node (lf 981870486713761803) (lf 999906876395864132) (lf 981870486713761803) (lf 981870486713761803))) (node (node (lf 11208532131) (lf 8412670160794827784246) (lf 11208532131) (lf 11208532131)) (node (lf 869299194036617376) (lf 1103512759717183496) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7449960551) (lf 882780300735184904) (lf 7449960551) (lf 7449960551)) (lf 1117009263874179083))))) (node (node (node (node (node (lf 286725) (lf 15436144742) (lf 286725) (lf 286725)) (node (lf 12013854883) (lf 119858981978166) (lf 12013854883) (lf 12013854883)) (node (lf 1597507) (lf 1130485979237498892) (lf 1597507) (lf 1597507)) (node (lf 110620845065368920025317422) (lf 891787499989942280) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 80999653353768227677749252) (lf 116558702215196) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 102816082665643) (lf 8855473085556978401338) (lf 102816082665643) (lf 102816082665643)) (node (lf 1663117) (lf 1130496975696117792) (lf 1663117) (lf 1663117)) (node (lf 141303956299961) (lf 8191246162823429537812) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 46732801122323) (lf 123156845821996) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879686289) (lf 123152416637000) (lf 11879686289) (lf 11879686289)) (node (lf 1549291054346960968) (lf 1103489672657010736) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3211543) (lf 7305793449980110340134) (lf 3211543) (lf 3211543))) (node (node (lf 14698373267) (lf 8486457135990288580660) (lf 14698373267) (lf 14698373267)) (node (lf 12953526455) (lf 8486529214475047567450) (lf 12953526455) (lf 12953526455)) (node (lf 15504023779) (lf 7453115184498247565320) (lf 15504023779) (lf 15504023779)) (node (lf 85769020735499) (lf 972886378143219782) (lf 85769020735499) (lf 85769020735499)))) (node (node (node (lf 1335431) (lf 123154362876000) (lf 1335431) (lf 1335431)) (node (lf 11611185285) (lf 9150593966940080570422) (lf 11611185285) (lf 11611185285)) (node (lf 11953868501719538221060) (lf 1130512367516958732) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16175194289) (lf 7305577262904345001996) (lf 16175194289) (lf 16175194289))) (node (node (lf 647179) (lf 8412724189696705167388) (lf 647179) (lf 647179)) (node (lf 26391299260428) (lf 8265096213702441074752) (lf 26391299260428) (lf 26391299260428)) (node (lf 1695947) (lf 1103478676735262756) (lf 1695947) (lf 1695947)) (node (lf 2007261) (lf 7969885235038023893014) (lf 2007261) (lf 2007261))) (node (node (lf 12147925125) (lf 1026915280154820652) (lf 12147925125) (lf 12147925125)) (node (lf 12282405043) (lf 126458065109076) (lf 12282405043) (lf 12282405043)) (node (lf 14698569931) (lf 138002266783818) (lf 14698569931) (lf 14698569931)) (node (lf 3162411) (lf 1071957878195994672) (lf 3162411) (lf 3162411))) (node (node (lf 1302559) (lf 8486511179185817124916) (lf 1302559) (lf 1302559)) (node (lf 34088820293674) (lf 1080987063388291168) (lf 34088820293674) (lf 34088820293674)) (node (lf 9003074083391570215076) (lf 7969669054559328321544) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 98965107064884))) (node (node (node (lf 4630814725) (lf 8486276978811053899804) (lf 4630814725) (lf 4630814725)) (node (lf 15503515811) (lf 864793390150582330) (lf 15503515811) (lf 15503515811)) (node (lf 12027736546106338197510) (lf 134702523645972) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2056439) (lf 7010528436916257636364) (lf 2056439) (lf 2056439))) (node (node (lf 1695919) (lf 8043600165833586163756) (lf 1695919) (lf 1695919)) (node (lf 4228243499) (lf 9150566950839874437184) (lf 4228243499) (lf 4228243499)) (node (lf 16175079569) (lf 1130500274633703462) (lf 16175079569) (lf 16175079569)) (node (lf 3162371) (lf 101165808025632) (lf 3162371) (lf 3162371))) (node (node (lf 819742003734659206) (lf 819754095341912116) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 99517816152213) (lf 8855464092651374805076) (lf 99517816152213) (lf 99517816152213)) (node (lf 6376087583) (lf 1130512371275055172) (lf 6376087583) (lf 6376087583)) (node (lf 3211591) (lf 1071965575314260038) (lf 3211591) (lf 3211591))) (node (node (lf 14966841503) (lf 7822257256844736544822) (lf 14966841503) (lf 14966841503)) (node (lf 96111964126363120197550110) (lf 1130484879457419272) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 62129454243941) (lf 828753600028393480) (lf 62129454243941) (lf 62129454243941)) (lf 102261695397899))) (node (node (node (lf 1122439) (lf 837755299711893532) (lf 1122439) (lf 1122439)) (node (lf 12416589961) (lf 119859250413626) (lf 12416589961) (lf 12416589961)) (node (lf 57730333745161) (lf 1130496975025029142) (lf 57730333745161) (lf 57730333745161)) (node (lf 991351) (lf 8191264172823892541452) (lf 991351) (lf 991351))) (node (node (lf 1319057) (lf 954857684640268332) (lf 1319057) (lf 1319057)) (node (lf 1450033) (lf 1035944469373550664) (lf 1450033) (lf 1450033)) (node (lf 48384216547396) (lf 134702523826218) (lf 48384216547396) (lf 48384216547396)) (node (lf 3178765) (lf 891802893152731172) (lf 3178765) (lf 3178765))) (node (node (lf 14563942537) (lf 8486367063997741006900) (lf 14563942537) (lf 14563942537)) (node (lf 135802102669463) (lf 131956428636256) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101321433) (lf 1130534361910591562) (lf 15101321433) (lf 15101321433)) (node (lf 3187075) (lf 8191327250706466537534) (lf 3187075) (lf 3187075))) (node (node (lf 15100813469) (lf 12214403126) (lf 15100813469) (lf 15100813469)) (node (lf 4362584096) (lf 1103489669972656136) (lf 4362584096) (lf 4362584096)) (node (lf 16175177957) (lf 972878683709308936) (lf 16175177957) (lf 16175177957)) (lf 125353386082376)))) (node (node (node (node (lf 155659) (lf 16107233392) (lf 155659) (lf 155659)) (node (lf 8338730055520019054755) (lf 12214681654) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13356277955) (lf 1103473177566429196) (lf 13356277955) (lf 13356277955)) (node (lf 131957436235950) (lf 972852293282758664) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 10537279629) (lf 8855392004271011168284) (lf 10537279629) (lf 10537279629)) (node (lf 95669055742114) (lf 9150666026733141884986) (lf 95669055742114) (lf 95669055742114)) (node (lf 1613965) (lf 1130507970812559392) (lf 1613965) (lf 1613965)) (node (lf 9445854497302812229816) (lf 999880488116797460) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10182836931262867980292) (lf 136350985551916) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953460881) (lf 125351439925320) (lf 12953460881) (lf 12953460881)) (node (lf 16711885013) (lf 1130514568956166192) (lf 16711885013) (lf 16711885013)) (node (lf 3326231) (lf 828759099868315690) (lf 3326231) (lf 3326231))) (node (node (lf 119859250954386) (lf 119858847760436) (lf 119859250954386) (lf 119859250954386)) (node (lf 16711622839) (lf 1035947768177016922) (lf 16711622839) (lf 16711622839)) (node (lf 15504007331) (lf 5903624711100845686792) (lf 15504007331) (lf 15504007331)) (node (lf 810742499986800684) (lf 999917871512141912) (lf 810742499986800684) (lf 810742499986800684)))) (node (node (node (lf 1597603) (lf 1117015861950873696) (lf 1597603) (lf 1597603)) (node (lf 15369281669) (lf 9150611981338590085174) (lf 15369281669) (lf 15369281669)) (node (lf 15369674949) (lf 137998105378828) (lf 15369674949) (lf 15369674949)) (node (lf 974947) (lf 666609717644263436) (lf 974947) (lf 974947))) (node (node (lf 647199) (lf 9150611967044938924060) (lf 647199) (lf 647199)) (node (lf 97318390243469) (lf 9150539929242110165056) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893198023) (lf 1130507971080994852) (lf 13893198023) (lf 13893198023)) (node (lf 7449862207) (lf 1071939182069088278) (lf 7449862207) (lf 7449862207))) (node (node (lf 117108525670533) (lf 8855473077860397006892) (lf 117108525670533) (lf 117108525670533)) (node (lf 12550856883) (lf 8412697198885266473044) (lf 12550856883) (lf 12550856883)) (node (lf 1810651) (lf 16845832296) (lf 1810651) (lf 1810651)) (node (lf 3178801) (lf 891817192172601406) (lf 3178801) (lf 3178801))) (node (node (lf 4228112407) (lf 8486529193584326639668) (lf 4228112407) (lf 4228112407)) (node (lf 12819325107) (lf 8855473108646722584676) (lf 12819325107) (lf 12819325107)) (node (lf 61029942616103) (lf 6493974564656153624584) (lf 61029942616103) (lf 61029942616103)) (lf 1116991672695062580))) (node (node (node (lf 13221568645) (lf 8486313007608072929308) (lf 13221568645) (lf 13221568645)) (node (lf 100617059360931) (lf 981886979388538938) (lf 100617059360931) (lf 100617059360931)) (node (lf 126457193447558) (lf 1103489670777962516) (lf 126457193447558) (lf 126457193447558)) (node (lf 2056419) (lf 828759097855049740) (lf 2056419) (lf 2056419))) (node (node (lf 2214731789) (lf 8855256905078282829868) (lf 2214731789) (lf 2214731789)) (node (lf 7449600047) (lf 9150593972437638709312) (lf 7449600047) (lf 7449600047)) (node (lf 5704933443) (lf 1103489671985922086) (lf 5704933443) (lf 5704933443)) (node (lf 3227907) (lf 7305793446681575456800) (lf 3227907) (lf 3227907))) (node (node (lf 12416458903) (lf 102266661453876) (lf 12416458903) (lf 12416458903)) (node (lf 1098977826827436180) (lf 1080980466318524500) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1008928926708908190) (lf 1130525565414785092) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3342663) (lf 118759604682840) (lf 3342663) (lf 3342663))) (node (node (lf 53328528777233) (lf 8486340043499488362550) (lf 53328528777233) (lf 53328528777233)) (node (lf 106115691372719) (lf 1130491476527284232) (lf 106115691372719) (lf 106115691372719)) (node (lf 62129454243913) (lf 7969741112153366380552) (lf 62129454243913) (lf 62129454243913)) (lf 12885426187))) (node (node (node (lf 1122313) (lf 105563585773596) (lf 1122313) (lf 1122313)) (node (lf 101166211170440) (lf 136351925076026) (lf 101166211170440) (lf 101166211170440)) (node (lf 58829979607107) (lf 1130507970141470742) (lf 58829979607107) (lf 58829979607107)) (node (lf 974903) (lf 828753600833699860) (lf 974903) (lf 974903))) (node (node (lf 5570207763) (lf 1035922479140896812) (lf 5570207763) (lf 5570207763)) (node (lf 62126769446957) (lf 14630469704) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311307530437) (lf 1103490771766001706) (lf 119311307530437) (lf 119311307530437)) (node (lf 3293453) (lf 8781442903887011250214) (lf 3293453) (lf 3293453))) (node (node (lf 972865490509791368) (lf 954862082686779444) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 135802505322647) (lf 131956697071716) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101305049) (lf 134705073422430) (lf 15101305049) (lf 15101305049)) (node (lf 774704900767711243) (lf 8781650082664010203198) (lf 774704900767711243) (lf 774704900767711243))) (node (node (lf 15100813457) (lf 1035927976699035702) (lf 15100813457) (lf 15100813457)) (node (lf 106115691389089) (lf 1130514566271811592) (lf 106115691389089) (lf 106115691389089)) (node (lf 15906676909) (lf 7231979435594699227144) (lf 15906676909) (lf 15906676909)) (lf 136348502523976)))) (node (node (node (node (lf 548883) (lf 1008926169741606919) (lf 548883) (lf 548883)) (node (lf 10773132750418740527108) (lf 8412697182392592056374) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13624729795) (lf 1103478675124649996) (lf 13624729795) (lf 13624729795)) (node (lf 131407076245678) (lf 5903624713299868942348) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 11610988677) (lf 126454307012636) (lf 11610988677) (lf 11610988677)) (node (lf 1417261) (lf 1008911876090298432) (lf 1417261) (lf 1417261)) (node (lf 1062970471896088716) (lf 1130514567882424352) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 2056379) (lf 828753600967917590) (lf 2056379) (lf 2056379))) (node (node (lf 12147925139) (lf 8855419034664868462636) (lf 12147925139) (lf 12147925139)) (node (lf 8855301943827497320592) (lf 1080990361923141704) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 52232909905995) (lf 134701986414640) (lf 52232909905995) (lf 52232909905995)) (node (lf 3277089) (lf 1071957877793341482) (lf 3277089) (lf 3277089))) (node (node (lf 2147721236) (lf 12080463924) (lf 2147721236) (lf 2147721236)) (node (lf 16711622837) (lf 1117012562409242714) (lf 16711622837) (lf 16711622837)) (node (lf 57181383442500) (lf 7453151213295266594824) (lf 57181383442500) (lf 57181383442500)) (lf 1116987274648551468))) (node (node (node (lf 1409359877) (lf 1080989262411497483) (lf 1409359877) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 1116992771199942710) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026937276495052932) (lf 1130491477332590612) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 811059) (lf 6493974566855176880140) (lf 811059) (lf 811059))) (node (node (lf 1302673) (lf 6715425585324827770924) (lf 1302673) (lf 1302673)) (node (lf 1062944631225090188) (lf 126456722931776) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040714439) (lf 1130512369127571492) (lf 16040714439) (lf 16040714439)) (node (lf 7382745150) (lf 7305658338692754096160) (lf 7382745150) (lf 7382745150))) (node (node (lf 1237015) (lf 9150666019036560490540) (lf 1237015) (lf 1237015)) (node (lf 12550824083) (lf 9150566961834990714964) (lf 12550824083) (lf 12550824083)) (node (lf 15101304989) (lf 1130512370872401982) (lf 15101304989) (lf 15101304989)) (node (lf 3309873) (lf 1071961177267748926) (lf 3309873) (lf 3309873))) (node (node (lf 10805829783) (lf 1035926877456089140) (lf 10805829783) (lf 10805829783)) (node (lf 1564735) (lf 9150666049822886068324) (lf 1564735) (lf 1564735)) (node (lf 135805726941351) (lf 7453205256490795139080) (lf 135805726941351) (lf 135805726941351)) (lf 954863185621057590))) (node (node (node (lf 11074183301) (lf 100066027552796) (lf 11074183301) (lf 11074183301)) (node (lf 12416508069) (lf 102261695512634) (lf 12416508069) (lf 12416508069)) (node (lf 57729259987013) (lf 1103503964429336596) (lf 57729259987013) (lf 57729259987013)) (node (lf 1859763) (lf 1071957875780075532) (lf 1859763) (lf 1859763))) (node (node (lf 3288604689) (lf 837764095804915756) (lf 3288604689) (lf 3288604689)) (node (lf 16040468655) (lf 8855473088855513284672) (lf 16040468655) (lf 16040468655)) (node (lf 14295916691) (lf 1103500667102363686) (lf 14295916691) (lf 14295916691)) (node (lf 3293443) (lf 972865487422292000) (lf 3293443) (lf 3293443))) (node (node (lf 14564139159) (lf 8855274923874838855732) (lf 14564139159) (lf 14564139159)) (node (lf 65424633159703) (lf 125358956118106) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610177917086) (lf 1103500669249847366) (lf 122610177917086) (lf 122610177917086)) (node (lf 3277145) (lf 130854232637544) (lf 3277145) (lf 3277145))) (node (node (lf 10625756950164884652048) (lf 7822284278442500816950) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 864796144299327662) (lf 1103475376321282056) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 66527500738633) (lf 7453250292487068925960) (lf 66527500738633) (lf 66527500738633)) (lf 105560230330375))) (node (node (node (lf 1188989884648439812) (lf 954848888547246108) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 32438747504683) (lf 8855419042361449857082) (lf 32438747504683) (lf 32438747504683)) (node (lf 13893198019) (lf 1130514567211335702) (lf 13893198019) (lf 13893198019)) (node (lf 16577781943) (lf 1071957876316946452) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161191059) (lf 8043735273822407524396) (lf 14161191059) (lf 14161191059)) (node (lf 11216124826914795126800) (lf 868424) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9002984002601856041108) (lf 1130525563669954602) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3260687) (lf 909828290939273254) (lf 3260687) (lf 3260687))) (node (node (lf 972878685320413320) (lf 1026919677798449204) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 9076626847213796245654) (lf 136354877866086) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 17248821409) (lf 138004682096744) (lf 17248821409) (lf 17248821409)) (node (lf 864776894657298443) (lf 891820485338775620) (lf 864776894657298443) (lf 864776894657298443))) (node (node (lf 2617548835) (lf 116560447045686) (lf 2617548835) (lf 2617548835)) (node (lf 141300197695665) (lf 1130525561388253192) (lf 141300197695665) (lf 141300197695665)) (node (lf 7584211051) (lf 7305793433487435923464) (lf 7584211051) (lf 7584211051)) (lf 116557293109332)))) (node (node (node (node (lf 1204357) (lf 1117012562409111559) (lf 1204357) (lf 1204357)) (node (lf 15369281699) (lf 9150566945342316298294) (lf 15369281699) (lf 15369281699)) (node (lf 15235375299) (lf 1103486371706159116) (lf 15235375299) (lf 15235375299)) (node (lf 62129789796400) (lf 6493920523659648335884) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 385041) (lf 8412697168098940895260) (lf 385041) (lf 385041)) (node (lf 26941055082509) (lf 1080969471201968192) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731147) (lf 137999447556128) (lf 7449731147) (lf 7449731147)) (node (lf 2105589) (lf 101165136936982) (lf 2105589) (lf 2105589))) (node (node (lf 117110136283283) (lf 1008900881645305900) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557187619) (lf 1117024657037197384) (lf 3557187619) (lf 3557187619)) (node (lf 6107578442) (lf 134703329247300) (lf 6107578442) (lf 6107578442)) (node (lf 3227943) (lf 8781505956480817807402) (lf 3227943) (lf 3227943))) (node (node (lf 10805813397) (lf 981883681927544884) (lf 10805813397) (lf 10805813397)) (node (lf 16711688377) (lf 8855464099248444571744) (lf 16711688377) (lf 16711688377)) (node (lf 125909316706469) (lf 5903633718300100444168) (lf 125909316706469) (lf 125909316706469)) (lf 12080021515))) (node (node (node (lf 2483134469) (lf 1117019160485757030) (lf 2483134469) (lf 2483134469)) (node (lf 10847144907794593103878) (lf 105565599039546) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12027628456416746422278) (lf 1103475377126588436) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 2056437) (lf 828752500785184780) (lf 2056437) (lf 2056437))) (node (node (lf 1433735) (lf 8855247897879028072492) (lf 1433735) (lf 1433735)) (node (lf 3288719399) (lf 8265123235300205346880) (lf 3288719399) (lf 3288719399)) (node (lf 16175079631) (lf 134701181108260) (lf 16175079631) (lf 16175079631)) (node (lf 17248952545) (lf 7305703374689027883040) (lf 17248952545) (lf 17248952545))) (node (node (lf 1252030385236402182) (lf 8043600170231632674868) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 3557179428) (lf 8855446078252865290324) (lf 3557179428) (lf 3557179428)) (node (lf 1826911) (lf 134702925938750) (lf 1826911) (lf 1826911)) (node (lf 3195205) (lf 909835988728627270) (lf 3195205) (lf 3195205))) (node (node (lf 1564831) (lf 1116991671688314932) (lf 1564831) (lf 1564831)) (node (lf 4362592311) (lf 1117024657037197418) (lf 4362592311) (lf 4362592311)) (node (lf 1071983720075411622) (lf 7231862342004387381256) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 864793387331960843))) (node (node (node (lf 73735) (lf 9150404801462079504412) (lf 73735) (lf 73735)) (node (lf 12416508041) (lf 8412670162993851039802) (lf 12416508041) (lf 12416508041)) (node (lf 57729259986953) (lf 1130534358286712852) (lf 57729259986953) (lf 57729259986953)) (node (lf 2007269) (lf 7453376395475658784780) (lf 2007269) (lf 2007269))) (node (node (lf 10805715081) (lf 105564659515436) (lf 10805715081) (lf 10805715081)) (node (lf 12819226791) (lf 9150666030031676768320) (lf 12819226791) (lf 12819226791)) (node (lf 48933972369477) (lf 1103512761730449446) (lf 48933972369477) (lf 48933972369477)) (node (lf 3227913) (lf 972878685588357156) (lf 3227913) (lf 3227913))) (node (node (lf 12416360585) (lf 105565196386356) (lf 12416360585) (lf 12416360585)) (node (lf 101717107957911) (lf 136354072559706) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332622901280) (lf 1103512763877933126) (lf 53332622901280) (lf 53332622901280)) (node (lf 3285391) (lf 7969885257028256448574) (lf 3285391) (lf 3285391))) (node (node (lf 12953329823) (lf 8486367065097252634678) (lf 12953329823) (lf 12953329823)) (node (lf 860289795624386718) (lf 134702523547656) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 60480320979018) (lf 7969786148149640167432) (lf 60480320979018) (lf 60480320979018)) (lf 116553870278663))) (node (node (node (lf 106507) (lf 1035913683047874588) (lf 106507) (lf 106507)) (node (lf 90067113590792198824411146) (lf 1026922976736215098) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119860593516738) (lf 137998776467478) (lf 119860593516738) (lf 119860593516738)) (node (lf 66528373178456) (lf 8191237155624174780436) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 1466515) (lf 954857686116761644) (lf 1466515) (lf 1466515)) (node (lf 12953460911) (lf 1080983764853276744) (lf 12953460911) (lf 12953460911)) (node (lf 53332287332425) (lf 134702523875376) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195157) (lf 1071957877524906022) (lf 3195157) (lf 3195157))) (node (node (lf 12550643859) (lf 1116991671688036404) (lf 12550643859) (lf 12550643859)) (node (lf 12416639157) (lf 8412724223781565628506) (lf 12416639157) (lf 12416639157)) (node (lf 7181475939) (lf 6124949611188743929864) (lf 7181475939) (lf 7181475939)) (node (lf 1026906486007955484) (lf 1071964470836527172) (lf 1026906486007955484) (lf 1026906486007955484))) (node (node (lf 11476967587) (lf 8486457137089800208438) (lf 11476967587) (lf 11476967587)) (node (lf 1153027620231119024) (lf 1130534357481406472) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7449960527) (lf 8781532959386884407304) (lf 7449960527) (lf 7449960527)) (lf 14630838362))))) (node (node (node (node (node (lf 548869) (lf 15435874315) (lf 548869) (lf 548869)) (node (lf 15235080355) (lf 123157516910646) (lf 15235080355) (lf 15235080355)) (node (lf 4765294659) (lf 1130491476795719692) (lf 4765294659) (lf 4765294659)) (node (lf 132507192058063) (lf 7969903241739952013320) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 9887580933094851559428) (lf 8265096193911231774748) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 102815948431523) (lf 9150620990736868098106) (lf 102815948431523) (lf 102815948431523)) (node (lf 13624713357) (lf 1130500274231050272) (lf 13624713357) (lf 13624713357)) (node (lf 141303956054201) (lf 891794097059708948) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 29139004465157) (lf 125355869110316) (lf 29139004465157) (lf 29139004465157)) (node (lf 16174686381) (lf 1080987063388209224) (lf 16174686381) (lf 16174686381)) (node (lf 1549304248956297288) (lf 1130511270421233712) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3227927) (lf 7969885243834116915238) (lf 3227927) (lf 3227927))) (node (node (lf 102265185861778) (lf 954862084163272756) (lf 102265185861778) (lf 102265185861778)) (node (lf 136902151184567) (lf 1026940568922259546) (lf 136902151184567) (lf 136902151184567)) (node (lf 15369789635) (lf 7969624018563054534664) (lf 15369789635) (lf 15369789635)) (node (lf 1080949679992307723) (lf 999907975907491910) (lf 1080949679992307723) (lf 1080949679992307723)))) (node (node (node (lf 1597575) (lf 123152416636939) (lf 1597575) (lf 1597575)) (node (lf 15369347237) (lf 8486529194683838267446) (lf 15369347237) (lf 15369347237)) (node (lf 14295802051) (lf 1130514566540247052) (lf 14295802051) (lf 14295802051)) (node (lf 16175177905) (lf 7453151215494289850380) (lf 16175177905) (lf 16175177905))) (node (node (lf 385031) (lf 1008892085552283676) (lf 385031) (lf 385031)) (node (lf 97318390292645) (lf 8412670166292385923136) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695943) (lf 1130500274499485732) (lf 1695943) (lf 1695943)) (node (lf 1941725) (lf 891795196571336726) (lf 1941725) (lf 1941725))) (node (node (lf 14295408773) (lf 8855464070661142249516) (lf 14295408773) (lf 14295408773)) (node (lf 12550840499) (lf 14227947604) (lf 12550840499) (lf 12550840499)) (node (lf 9224371956933029675210) (lf 134704671424600) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195179) (lf 7969885249331675054128) (lf 3195179) (lf 3195179))) (node (node (lf 2214846487) (lf 1008905279691817012) (lf 2214846487) (lf 2214846487)) (node (lf 4161232946) (lf 1117015860944126048) (lf 4161232946) (lf 4161232946)) (node (lf 1099008066820014244) (lf 675614717875765256) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 98963160465419))) (node (node (node (lf 9463472261) (lf 9150359765465805717532) (lf 9463472261) (lf 9463472261)) (node (lf 12282355879) (lf 9150449853951027707962) (lf 12282355879) (lf 12282355879)) (node (lf 127007486173379) (lf 138001058529300) (lf 127007486173379) (lf 127007486173379)) (node (lf 2023651) (lf 7453250294686092181516) (lf 2023651) (lf 2023651))) (node (node (lf 927837191354318982) (lf 8264961094718503436332) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449468971) (lf 8412724209487914467392) (lf 7449468971) (lf 7449468971)) (node (lf 131956429406352) (lf 134702523793446) (lf 131956429406352) (lf 131956429406352)) (node (lf 3187075) (lf 1071957877122252832) (lf 3187075) (lf 3187075))) (node (node (lf 10134659209) (lf 8855256909476329340980) (lf 10134659209) (lf 10134659209)) (node (lf 1098979476296319140) (lf 9150611997831264501844) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12913153249393756454942) (lf 1103492972534120516) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3227975) (lf 972888582535184458) (lf 3227975) (lf 3227975))) (node (node (lf 1318945) (lf 102266795671606) (lf 1318945) (lf 1318945)) (node (lf 106115691405495) (lf 1103464381204840456) (lf 106115691405495) (lf 106115691405495)) (node (lf 66527500755045) (lf 7231871349203642138632) (lf 66527500755045) (lf 66527500755045)) (lf 1116994970222804999))) (node (node (node (lf 1237127) (lf 8855274910680699322396) (lf 1237127) (lf 1237127)) (node (lf 828759099600830600) (lf 123157785346106) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1663051) (lf 1130500273559961622) (lf 1663051) (lf 1663051)) (node (lf 8121147495) (lf 8781559983183671934988) (lf 8121147495) (lf 8121147495))) (node (node (lf 1450129) (lf 11543314476) (lf 1450129) (lf 1450129)) (node (lf 35737416622125) (lf 116555346772040) (lf 35737416622125) (lf 35737416622125)) (node (lf 48384216547348) (lf 138001058709546) (lf 48384216547348) (lf 48384216547348)) (node (lf 3195149) (lf 972867686445547556) (lf 3195149) (lf 3195149))) (node (node (lf 14564139169) (lf 864790091615698996) (lf 14564139169) (lf 14564139169)) (node (lf 105015642841239) (lf 136354475212896) (lf 105015642841239) (lf 105015642841239)) (node (lf 123710025179297) (lf 1103503968992739416) (lf 123710025179297) (lf 123710025179297)) (node (lf 3219847) (lf 972881980096708670) (lf 3219847) (lf 3219847))) (node (node (lf 106113677893777) (lf 981884780365283382) (lf 106113677893777) (lf 106113677893777)) (node (lf 35738289045536) (lf 1103490769484300296) (lf 35738289045536) (lf 35738289045536)) (node (lf 1974509) (lf 999900281473581064) (lf 1974509) (lf 1974509)) (lf 126452897726536)))) (node (node (node (node (lf 286731) (lf 16643981319) (lf 286731) (lf 286731)) (node (lf 1351717) (lf 131953610063926) (lf 1351717) (lf 1351717)) (node (lf 13624713411) (lf 1130494775330652172) (lf 13624713411) (lf 13624713411)) (node (lf 1080995317645164718) (lf 999873891047030792) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 11611021453) (lf 9150539909450900865052) (lf 11611021453) (lf 11611021453)) (node (lf 102266259734699) (lf 954868679756546112) (lf 102266259734699) (lf 102266259734699)) (node (lf 1810573) (lf 1103489671583268896) (lf 1810573) (lf 1810573)) (node (lf 1121531563521802424) (lf 1071938082557460500) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10182981046450943836164) (lf 8265123224305089069100) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16174817457) (lf 1080989262411497544) (lf 16174817457) (lf 16174817457)) (node (lf 16711950553) (lf 1103500667773452336) (lf 16711950553) (lf 16711950553)) (node (lf 3178785) (lf 855785095679164458) (lf 3178785) (lf 3178785))) (node (node (lf 119859250970770) (lf 123157382692916) (lf 119859250970770) (lf 119859250970770)) (node (lf 12953526453) (lf 8855473103149164445786) (lf 12953526453) (lf 12953526453)) (node (lf 1876069) (lf 6124985639985762959368) (lf 1876069) (lf 1876069)) (node (lf 1008900883591462956) (lf 1071975465952804952) (lf 1008900883591462956) (lf 1008900883591462956)))) (node (node (node (lf 873787397950718084) (lf 1035953267681312868) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229502117) (lf 8855473083357955145782) (lf 125906229502117) (lf 125906229502117)) (node (lf 14295801989) (lf 1130534357749841932) (lf 14295801989) (lf 14295801989)) (node (lf 974931) (lf 8781316788803793485836) (lf 974931) (lf 974931))) (node (node (lf 647215) (lf 9150620974244193681436) (lf 647215) (lf 647215)) (node (lf 792728653582860428) (lf 119859653066816) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972619) (lf 1103489671851704356) (lf 14966972619) (lf 14966972619)) (node (lf 7919747166) (lf 7305649331493499338784) (lf 7919747166) (lf 7919747166))) (node (node (lf 117110136348821) (lf 9150620983040286703660) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282388643) (lf 8486484175180238897236) (lf 12282388643) (lf 12282388643)) (node (lf 14832853149) (lf 134706147819630) (lf 14832853149) (lf 14832853149)) (node (lf 3211569) (lf 909831590682116158) (lf 3211569) (lf 3211569))) (node (node (lf 6375596055) (lf 1026919678201331764) (lf 6375596055) (lf 6375596055)) (node (lf 12819325099) (lf 9150621013826612281444) (lf 12819325099) (lf 12819325099)) (node (lf 57731273252903) (lf 7010483398720960593928) (lf 57731273252903) (lf 57731273252903)) (lf 1116991671687872523))) (node (node (node (lf 10000375941) (lf 810733701947621404) (lf 10000375941) (lf 10000375941)) (node (lf 127005875298467) (lf 1008908577555415098) (lf 127005875298467) (lf 127005875298467)) (node (lf 126457663250566) (lf 1103490770289606676) (lf 126457663250566) (lf 126457663250566)) (node (lf 2056403) (lf 7305703363693911605260) (lf 2056403) (lf 2056403))) (node (node (lf 3288473613) (lf 9150404810258172526636) (lf 3288473613) (lf 3288473613)) (node (lf 11879702699) (lf 1026926275271098432) (lf 11879702699) (lf 11879702699)) (node (lf 5704933395) (lf 1103490771497566246) (lf 5704933395) (lf 5704933395)) (node (lf 3252619) (lf 882793494874718240) (lf 3252619) (lf 3252619))) (node (node (lf 14563942551) (lf 8264979113515059462196) (lf 14563942551) (lf 14563942551)) (node (lf 1098979476296204436) (lf 1117009263874359380) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 123160269373598) (lf 134703328591940) (lf 123160269373598) (lf 123160269373598)) (node (lf 3162443) (lf 1071975470918910040) (lf 3162443) (lf 3162443))) (node (node (lf 53330676293661) (lf 837769593363054646) (lf 53330676293661) (lf 53330676293661)) (node (lf 105015911309487) (lf 1103472077786349576) (lf 105015911309487) (lf 105015911309487)) (node (lf 66527500755017) (lf 747672311913824264) (lf 66527500755017) (lf 66527500755017)) (lf 981890277923356683))) (node (node (node (lf 1188959098322862084) (lf 8043645193033766928412) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 101166882275464) (lf 8412697184591615311930) (lf 101166882275464) (lf 101166882275464)) (node (lf 12175256455500754599946) (lf 1103489670912180246) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7986798647) (lf 747678908983590932) (lf 7986798647) (lf 7986798647))) (node (node (lf 10134659219) (lf 1080958476085690412) (lf 10134659219) (lf 10134659219)) (node (lf 62125695672337) (lf 15033172040) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311307415701) (lf 1130512369530224682) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162383) (lf 855785095410728998) (lf 3162383) (lf 3162383))) (node (node (lf 972878685320429716) (lf 12080185396) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 7010591510958326464662) (lf 136354743648356) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101304993) (lf 138003608305758) (lf 15101304993) (lf 15101304993)) (node (lf 810733698323546123) (lf 1071961172301643838) (lf 810733698323546123) (lf 810733698323546123))) (node (node (lf 15101075617) (lf 100062672257078) (lf 15101075617) (lf 15101075617)) (node (lf 141300197744825) (lf 1103500665089097736) (lf 141300197744825) (lf 141300197744825)) (node (lf 1941677) (lf 7305766411889671651336) (lf 1941677) (lf 1941677)) (lf 14228185172)))) (node (node (node (node (lf 548899) (lf 1008926172358901850) (lf 548899) (lf 548899)) (node (lf 10773348923200854310916) (lf 8486484158687564480566) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14161600707) (lf 1130500272888872972) (lf 14161600707) (lf 14161600707)) (node (lf 1974385) (lf 6051198665889813790732) (lf 1974385) (lf 1974385))) (node (node (lf 11611119757) (lf 10469851164) (lf 11611119757) (lf 11611119757)) (node (lf 26941055131685) (lf 1026926274868215872) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 1103500666699710496) (lf 1695823) (lf 1695823)) (node (lf 2105595) (lf 7305658333195195957270) (lf 2105595) (lf 2105595))) (node (node (lf 14295408787) (lf 9150566939844758159404) (lf 14295408787) (lf 14295408787)) (node (lf 1466419) (lf 1117019159478976584) (lf 1466419) (lf 1466419)) (node (lf 51683154083914) (lf 138000521297968) (lf 51683154083914) (lf 51683154083914)) (node (lf 3195173) (lf 7305766430581369323562) (lf 3195173) (lf 3195173))) (node (node (lf 2147721228) (lf 131953475846196) (lf 2147721228) (lf 2147721228)) (node (lf 16711622837) (lf 9150666044325327929434) (lf 16711622837) (lf 16711622837)) (node (lf 57181383442468) (lf 7969660047360073564168) (lf 57181383442468) (lf 57181383442468)) (lf 1116987273641295883))) (node (node (node (lf 2483101701) (lf 1117018060974129252) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 9150666024534118629430) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 1103472078591655956) (lf 1630279) (lf 1630279)) (node (lf 679987) (lf 7305631306099873546252) (lf 679987) (lf 679987))) (node (node (lf 1433745) (lf 7822230229749414133804) (lf 1433745) (lf 1433745)) (node (lf 1062946280693858444) (lf 12885770304) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040845519) (lf 1130514568150859812) (lf 16040845519) (lf 16040845519)) (node (lf 17249018097) (lf 747685506053357600) (lf 17249018097) (lf 17249018097))) (node (node (lf 10256632915856606773254) (lf 7084369478396991160372) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 6863008549520194945170) (lf 8412724220483030745172) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1810645) (lf 1130514569895690302) (lf 1810645) (lf 1810645)) (node (lf 3309887) (lf 891820490707484740) (lf 3309887) (lf 3309887))) (node (node (lf 12819112095) (lf 8855473082258443518004) (lf 12819112095) (lf 12819112095)) (node (lf 35738356244535) (lf 1080990361923174502) (lf 35738356244535) (lf 35738356244535)) (node (lf 131407143297191) (lf 8191075019440519381000) (lf 131407143297191) (lf 131407143297191)) (lf 12214919222))) (node (node (node (lf 13221666949) (lf 8043600157037493141532) (lf 13221666949) (lf 13221666949)) (node (lf 11208532105) (lf 1080966172667084858) (lf 11208532105) (lf 11208532105)) (node (lf 40136939708425) (lf 134700107366420) (lf 40136939708425) (lf 40136939708425)) (node (lf 1728691) (lf 7453340366678639755276) (lf 1728691) (lf 1728691))) (node (node (lf 9731940489) (lf 9150422824656682041388) (lf 9731940489) (lf 9731940489)) (node (lf 11745452199) (lf 9150620994035402981440) (lf 11745452199) (lf 11745452199)) (node (lf 14698569923) (lf 1130525563401519142) (lf 14698569923) (lf 14698569923)) (node (lf 3318163) (lf 828753601907441700) (lf 3318163) (lf 3318163))) (node (node (lf 10805747849) (lf 9150422829054728552500) (lf 10805747849) (lf 10805747849)) (node (lf 531458844581576742) (lf 126458467762266) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 1843297) (lf 1130525565549002822) (lf 1843297) (lf 1843297)) (node (lf 3277151) (lf 7969876249829001691198) (lf 3277151) (lf 3277151))) (node (node (lf 87046201075363972919820304) (lf 105565330604086) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 864796144299327646) (lf 1130496974085505032) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 66528037642313) (lf 7231916385199915925512) (lf 66528037642313) (lf 66528037642313)) (lf 105562176831552))) (node (node (node (lf 1188989885118226438) (lf 10469572636) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 58827026571307) (lf 8412724206189379584058) (lf 58827026571307) (lf 58827026571307)) (node (lf 14698537163) (lf 1103500666028621846) (lf 14698537163) (lf 14698537163)) (node (lf 136356019617974) (lf 7231979442191768993812) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1237139) (lf 8265096202707324796972) (lf 1237139) (lf 1237139)) (node (lf 11216124835161333678096) (lf 16107044936) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 9003002017000365523092) (lf 134701583761450) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293455) (lf 972878685722574886) (lf 3293455) (lf 3293455))) (node (node (lf 10671595667) (lf 1035926877187407924) (lf 10671595667) (lf 10671595667)) (node (lf 9076653869361651826838) (lf 16107044970) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9445746397716005191840) (lf 5460866824533992112136) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 10470088732) (lf 8781541999571487998020) (lf 10470088732) (lf 10470088732))) (node (node (lf 2885984291) (lf 8043735279319965663286) (lf 2885984291) (lf 2885984291)) (node (lf 141300197695649) (lf 134699302060040) (lf 141300197695649) (lf 141300197695649)) (node (lf 7584211047) (lf 7453367386077380771848) (lf 7584211047) (lf 7584211047)) (lf 1080980466318344203)))) (node (node (node (node (lf 1335429) (lf 1117012563415990362) (lf 1335429) (lf 1335429)) (node (lf 125905692565667) (lf 8412724203990356328502) (lf 125905692565667) (lf 125905692565667)) (node (lf 8338874188302428700867) (lf 1130507969470382092) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7584202800) (lf 828743704692031500) (lf 7584202800) (lf 7584202800))) (node (node (lf 647185) (lf 981870487788011548) (lf 647185) (lf 647185)) (node (lf 26391299309604) (lf 1116998268757803072) (lf 26391299309604) (lf 26391299309604)) (node (lf 6375989319) (lf 1130534359092019232) (lf 6375989319) (lf 6375989319)) (node (lf 2105581) (lf 1071957876451164182) (lf 2105581) (lf 2105581))) (node (node (lf 10537312389) (lf 8855446056262632734764) (lf 10537312389) (lf 10537312389)) (node (lf 3557187603) (lf 119860995244116) (lf 3557187603) (lf 3557187603)) (node (lf 14832853195) (lf 134703463465030) (lf 14832853195) (lf 14832853195)) (node (lf 3260711) (lf 891813893100847152) (lf 3260711) (lf 3260711))) (node (node (lf 10805813389) (lf 8855419039062914973748) (lf 10805813389) (lf 10805813389)) (node (lf 2039993) (lf 9150612004428334268512) (lf 2039993) (lf 2039993)) (node (lf 1099008066820260036) (lf 6124994647185017716744) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 1008905281637974068))) (node (node (node (lf 4630618117) (lf 131950455947370) (lf 4630618117) (lf 4630618117)) (node (lf 10847144912193109417990) (lf 8043645209526441345082) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98531217785703672605851654) (lf 1130496974890811412) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2007267) (lf 828753600296828940) (lf 2007267) (lf 2007267))) (node (node (lf 1695879) (lf 9150395803058917769260) (lf 1695879) (lf 1695879)) (node (lf 4228259887) (lf 8412697187890150195264) (lf 4228259887) (lf 4228259887)) (node (lf 1974497) (lf 137999715991588) (lf 1974497) (lf 1974497)) (node (lf 17248952513) (lf 792721502327144480) (lf 17248952513) (lf 17248952513))) (node (node (lf 10256632915856606773254) (lf 8264961099116549947444) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3557179412) (lf 9150593983432754987092) (lf 3557179412) (lf 3557179412)) (node (lf 6510338139) (lf 138001460822078) (lf 6510338139) (lf 6510338139)) (node (lf 3227973) (lf 972886383511928902) (lf 3227973) (lf 3227973))) (node (node (lf 1826975) (lf 9150666023434607001652) (lf 1826975) (lf 1826975)) (node (lf 4362592303) (lf 1103458883646619656) (lf 4362592303) (lf 4362592303)) (node (lf 1108012517094375590) (lf 7305649318299359805448) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 12482723851))) (node (node (node (lf 188423) (lf 837755297430192156) (lf 188423) (lf 188423)) (node (lf 12416589989) (lf 954865382698156090) (lf 12416589989) (lf 12416589989)) (node (lf 57730333745221) (lf 1130491477466808342) (lf 57730333745221) (lf 57730333745221)) (node (lf 2007253) (lf 7969885229540465754124) (lf 2007253) (lf 2007253))) (node (node (lf 11879456905) (lf 8043645201829859950636) (lf 11879456905) (lf 11879456905)) (node (lf 16040452263) (lf 14227767368) (lf 16040452263) (lf 16040452263)) (node (lf 48933972369429) (lf 1130534359494672422) (lf 48933972369429) (lf 48933972369429)) (node (lf 3260681) (lf 101166076461092) (lf 3260681) (lf 3260681))) (node (node (lf 14563844233) (lf 8043645206227906461748) (lf 14563844233) (lf 14563844233)) (node (lf 105015777091751) (lf 125359358771296) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510329888) (lf 1130534361642156102) (lf 6510329888) (lf 6510329888)) (node (lf 3309935) (lf 891817186803892286) (lf 3309935) (lf 3309935))) (node (node (lf 15100813471) (lf 864791191127326774) (lf 15100813471) (lf 15100813471)) (node (lf 1581121) (lf 138001058430984) (lf 1581121) (lf 1581121)) (node (lf 60480320978986) (lf 792708308187611144) (lf 60480320978986) (lf 60480320978986)) (lf 116557292929096))) (node (node (node (lf 352267) (lf 85769021095964) (lf 352267) (lf 352267)) (node (lf 90068884478223274941366282) (lf 8855464078357723643962) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663173) (lf 1130534358420930582) (lf 1663173) (lf 1663173)) (node (lf 8121139304) (lf 882786897804951572) (lf 8121139304) (lf 8121139304))) (node (node (lf 1728659) (lf 8855392013067104190508) (lf 1728659) (lf 1728659)) (node (lf 16174686383) (lf 1117012562409111624) (lf 16174686383) (lf 16174686383)) (node (lf 66526963769429) (lf 138001058758704) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227925) (lf 7305766428382346068006) (lf 3227925) (lf 3227925))) (node (node (lf 14698127507) (lf 116560312827956) (lf 14698127507) (lf 14698127507)) (node (lf 12416639157) (lf 1008926170412744794) (lf 12416639157) (lf 12416639157)) (node (lf 7181492323) (lf 6493884492663606050824) (lf 7181492323) (lf 7181492323)) (node (lf 1026906483658555403) (lf 7969903275824812474438) (lf 1026906483658555403) (lf 1026906483658555403))) (node (node (lf 12013838499) (lf 954863183674900534) (lf 12013838499) (lf 12013838499)) (node (lf 1153027620231119008) (lf 1103463281961631756) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7449960495) (lf 7453376393276635529224) (lf 7449960495) (lf 7449960495)) (lf 14630469643))))))
set_option maxRecDepth 524288 in
private def p30994 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3445fe9067038241b480fd01f07a941b6328864504ca0dd2833c2d30d2a0c0c1ec506387ae04fc34c869505ca0ac4803c2d920c50f5e832813f052a1a5415582ad19f6346403f82bb07ae06940e281c1036e35c463f8c9f202a017c06a80b10de61b3c38e900719be406c821d02507be0d441ea500787ae0694832813f055633ec03f82ad1a320aec0e28d71202a070463f805f036e327c06a80b10dde1b1c396829505e61a541ef900707a90f5e1eb8191209940e681c871887af41941eb8c9f18bb067c826443b80de00d462e43d787ae41b45fe43d7a0ca04fc1558cfb20ce0b7466f81f9055a346415d807f0d2a0f5c1ea83df08750f5e832813f055a34641558cfb03f20aec1a8904307ad41b61318d30a0d70bcc7eb823aa0d31d9438c5067838e419409f82ad0d2e1a541ee83d90706100a832c1bd027e41841698695203e0f62831c29300524112830c6990d2a0acc15b82d920b5417e09f86990d2a02d405b83d90612036c159905d856e416e0fe8292a0b306dc34a86930aaa152c06281e907b1415e3b28742a0ab1d9c3785053836e1a5416983f107b104fe09f8d30a0a31c3c0ea504f83a602c4369870ea09b1a54349818aa0130f7416984029aa31944322806700d20dd4804413fa05233ec34a8d51208e327c09f8d1907d60f541a8836106be31fc66f805f03f20b0c12f8265047633045fe8719006e0344825c6c70db201ba823c695036e0fb41ec413fa05233ec09f829719820a6461780511aa21a543498c9f04c62ff48238191013202d40c55047837a411a824c0b10de61b3c3838138a08f0aec03f869507ba0f641af83df19be07e421d5045837a403a6a8c13f205233ec03f8695016e0ae416e82d319be34640fc82970532330461780510132064482283d507be0fb464f843b04c62ff221dc0d5204601840e9870f0e261b1c36786ef0e321b74058823d00ee01bc2d4843b0072357c2258d50a08b02dc8148cfb027e0b4c68c829719820a64617805101320b7466f81f905720d441b08c7f04c62ff4821819f193d410e030823b0e321b1c36c80d32046410c001806ea087018409b9041847640fe384875d0e3d40f609b806f20771c0c81cc7650db140de38890358ece1bf2819c38906e9407e1f58d30920f12a4063413f827e075e0de902a827f06f434a8693027e35c40eb83d9018a15520ebc13f1ae231fc02f81bd203e1a4c1ef8907018a0ae416982d91a3233ec03f81d71f5e327a483c1bd0d2a40d209fcc7f00be06f480f86950d2640544838081031e40a40748cfb027e0f7c819903587ba0e0c69850338d261a540c5901f018a0ae41698d1903ae406c64f80cf033e30ba09fc05f0d2a0f541ec835105720b7409f8cdf20631c2c0fc823b1aeb1b5c39049079aea241c485902f8afa1772816c72101621b5c37b502b8d2a1a4c81050298d2a409e16c828ea03f408c64f81a50142026c34a8693031606740c8819f18ba30bc01d80850dce1b2c3979023193e0694055809b0d2a407c1ec83df07e20bcc68c5023834a1a5434981a7204540960fc823aa03f069434980c5204a40662aa8d7087af0f5c63f4d758d2a1a4c6ba83d52032030406282b905ba0b4c16c8cdf1a3233ec030807f203e40946b885510d2a1a4c0c5818f03d203dc64f81a718fd409634a8693035e408e63f902181ee063a80fc3df0d321a4c326863d03ae327c7d78d71202a406c0678c2f203b12342cf501b85e61cce058872d0da71d9437741d78d2a1a4c06a82f30e5a1ccc36386d30dde1c5405890151ae215442ab81d70322062a80ccd750d2a405e0de83dca02b1a4c24f849b1abe3f746b250098d2a02ec05e83dc9aeb35d434b86450c7a0e2c3454d75876a4024326863d0d3216842cf88f1202a24bc6ba86990d2e173449a862b089609846af845d17f940563268645049616ea809c66b0d6140461158fdaa01f1a54349818ea01b12cc2aa500b8cca19fa804c6650d61401e1af8d3087af0d8469843d587ae03041ea50058d2a0b8430a900381860f621e6c6990d2e0f3418790018c5612ac30a42078a06175c33e4205840a081c32c4fff820205b27fec6650d653fee330832506913fe632d86b70d151a2632d86b70d113fde32d838d0d1d3fd6100802e9fe704847f8c65b064e0e5c1a44fef839e0f927f6c3931fd13fae33686b29fd3197c193812906913f9e32d839b0d190c4e32d868886030c4c18080c69fcb193431f8fa685170b641454fe385ae0a327f0c6470c7e142435c86889fbf19b41de83569fbb12b420a847c9fb719841c783468d231ae43484fd985ea3f5e38c8fd58eca1cb2224c06b08913f4e3a48fd18eba1c227e7c327068d3f3605f802e840307fc10086589f9701ac25684489f9312bc23e4fc7896e031a7e2c1b90a993f0e35d86909f8319c43474fbf816602ec0f84fbd8cb61a427ddc56b1f7312a42634fb78aea15bc3544fb58ad2158c3544fb38952131c05a85508a9f198411585a68897129c035840d0895152e2a780c30a953ec625384c69f5f06e42b584a90aa13eb603284a708953eae25384489f5308cc110802e9f4f14ec3544fa585b60a3a7d1c20305153e8629986a89f3f03fc0c44f9d8cd21a027cdc4d309aa00ba7ccc6810c620cf27cbc321076e0e927cac20305ae09427c9c9e50a06281a7c8c2ed053d) (ReplayFast.packedGroup 6 0x401c2ec86c701aa1b2c1f690288d971b1c66d900703f204fc2ec806101020da416086990d2e1a541ea8351204a1c6c365872704fe0bac177862b15b11b1e09f90070bb242dc0058cdb093a02041b482c101521b3c0d281a70d8e0a6481483ed0d321a5c32686450c5616ec56a82ed176e16b462e8c2c95ab2b4c2fb8ad48d8f07e4030869504fe1c9439386c70d961cb438d904305e5418634a8399216540a634c86970c9a191431585bb21163272367c06105821a5405886ef0de61b1c367872d0e3a341c8559024a00f42dc0058cdb00c204fc24e808106d20b04803902920c242f464281a701621bcc367871d217e2f5c1318cf9194616b40fa823ca17f01840d380b10de61b3c38e86ef0d8e1b64037800519f216b411e50bd80161a541f690b2a0c340a406a80d3190a058c5eb5007a16e002c66d8061027e1274040836905821a6414a9061200e0ac41318cf917ae18640698733034a069c62e8c84a00f1a5480350b799b604fc0eb836901521a5485b900718c942de2ec90b6a1771c9c85cd07d05e942de34c86970c9a191431585bb18fa422e30c85ad176d002e0eb8c6b0152075c84690b1018a06dc34a86450ca20dd41ea800b035e1a4c8458d28801702a40eb908d21620b6434a86450ca20dd41ea83df036e04fc24e836919ce002c62e8c1a98170a5c6054cdb8152336c66450b5806a01ba845d08b2099336e09f80a906d20ed485a8c8307da1a6434b864d0c8a18ac2dd8cdb0c320f9456a50b5827e02a41b481d718c6017c24e808105821a5406a81a701621bbc363872d19b6186417b83df21670e241ea50b18d2a194432281b7208e0dd41ee50af99a616c46a950ad8ece1b9a399c73305e942ae1a883d507be17dc17b50a980a20262853c07f00c207e4683827f0e3642963b38726a0e741cc38e50a383d2100a850c0611a0d427e37787650dc942760238098a137211442682131155426634a85f51505425e24e84a11aa51b5e38c87210d8e1b5c36c874b20d9425637980b0a12702c437786f30d8e1b3c36c874720db41b40395091816210fc379908f8ec61d1a837c7210eb21d2a819c1f30525341e0fc823c86d340cc1b481bd1a0e2f6c068901e9a2f41bc38f4d07815204fc1b481bd211e33fc6628ce30d321934322863d04c616ec68b8ca70b4216b424684851a0e34342c985d91755423634b86950ca219141ba840307a941ae2058444a06706f41b480a9198a04fc846903320d5423e34a82d9051e0aac1ec83dd070609a2846c69500fe338c80782d9211300a4149506ba0b20b2c030869501621bcc367871d21120d441ee82d919c607e4835508980c21a5411d902503e6338c842c2d9052540ce844901f98ba321a1b4c13f20b202a466282cb00c21a543499061182e40a403e8ce306d20f548199085203e02c41ee80c52112321c8158c67035e4134689908b83d21542844c1a72056319a842c1f90596018437986cf0e3a41ae11e85ad1a2d40ce1b4869507aa305c0668c8707da33fa1b4c0a9198a41848148ce303f2305c09f9059059601841a8823b0e3a1b3c3798369203f01f40d281b7016203346434369998a41848148ce303f20b2c030835104761c7436786f3182e01f482c86510c8a0da405880cd190e407c81950598d2612742508d0d1fba342a80fcc1700fa1a4c7d78d13094602c4065814b17b50da681583688e5f1a4c2aa4369834a319c0d381af209a321c82c8d12815304fc34a82dd20d6421405481a507b20f741c18cff0d2e100c1ef81a501360b1c03f806918360a64179872d0e5e1b1c36587250dce0394063904d033a12940c88085000a00ec13f85d918a102a609f908520d6418481482dd00d21a5405481b7208e0f641ee836919fe306c1ef800b092e039406340a985ba1a5c34a80a908060f541ec8369038a33fc163807f18360a640678d2918d6128c02f80b10dde1b1c39682f50c3234b2054c2c700fe418481482dd0d2a09541af825d07aa0f741ef81c5038202a480f800b180e301460590631781407e6438ca717b6418c633400b80fe0a64067800a81531a4c054849d0946128480f90879fba355a842d06b20c240a416e869519ce0d7c80b50838e0e04da840c06f000604da83fc5d91a4941f63b3872ea0f712940635079a0ea02c2838d071016141de3b1870695ab2b642fd8ad4a0eb1c1c839c7630de541c637a906f9fa204da39ac6d70e6941b6003843e80170b0434982f320361cb4005805f00c61b1c6328c730e4a3f7413f85d918e941ae16e86970d2a06f41ec83dd06be3174201506799520a5c67350658eca1c0a831c05f006e0344811c06f196302c4369c6d30db12f466588bd108ae32d280fc2c700fe343465b8c951ac20a5c06a84a320350f5e34a9062827f1a6434a813f07ae407c16e90230562418e1018292a047407c8118d30a0bf16a422250238d2a0fac1af83d4a03f0f5c6608cdf03ea018409f82950d321a5480f809b015606948118c9f20a6346415882d907ba0f641a883df20d53f5e7eb82f2a03f0f5c6608cdf03ea0184832905f027e1a548318d1905a60aa467d807f0586419c80f83dd07b20d441f5823b0e3a1d8c6a886f3018e125c058501f827e41941548cfb058601fc0308695038a35c480a80b10de61b3c38e902506a2407a833c13f20c634648298c9f0d2a)) (q (ReplayFast.packedGroup 6 0xb4665847d057a34dc040849b0e66185c30887251a811f0e06a807f05761f0c6a086110c2a185c2d48733214e127c66585b71a691f0e25187c291c340ac36e8c6d0dfa32340d3805f1a061a6c3498695031e062c011802b01e2068c5228ceb11c22a0c6a087c3092e127423e8d368f870aec03f80d50f852a0e25580db018d23866818ceb057601fc06a8693018a11f469b88e105be332c85381f90b5209fc30587270c2e42e2470cd0319d60aec03f80d511c23502522c09704e9238624e87c38e661c9630c8d3e8dfb1b748158c6d00be340c34986950366063c0c58c5d005200ac0788191183e312c03e80cf0076021437386e50ece1d9437887250dfa0a4c06282b905b611f46a08d37093a02c47d781af1a751bf660f807d1a0633ac15d827f03f207dc6658cad04aa346a36ed02b0d2e1b7447086510c8a1a641bc8373048e0f5c12a83830562235236ec6510c8a1a641ef88d50dfa0de41b9824707ae1b7237ec3df0d2a1f0c37e49df8e4a3f5417948e1a1a61a544ef48d58d2a23541dc88e093bf1f0c522492587120dc23e0c2eb21b11b7612a82b085d7035c32886450d2a0bac4da902b21aa06f480383d906ea0c0c187824b12621834866892a85d70bac328864520561f0412c83790dba1f0c18183c311951f0e1e183b913bd1b763e082e51a7e0f8c326863d04be1a642d087c304b219144708acf060e0be456c85c50dba2b4a3e1c30307360c3c49889250ba224ca3e0d02b05d6194432283730f820c0c3e188ca8f831944322837305d61f044ef87c38786346a3e0c2eb0772346a175c6510c8a1a5446a830706060be452282eb20561f041b990dc8f831a54544863d0ca21934322869904b2097c1bc85a1139e29f41de8d3f0b8a2a0c36ec5bb0b7e12d430842eb8d2a30b206bc6510c8a1a5406b82eb0dba26d481590d5037a401c1ec8375061e092c5448a830c1a433236ec2eb01ae1b7237ec3bd139d1b7632886450d2a40ac36e8373139e1bf486d8a448dfb1a543e1869314e61a5c1ff82fd061a06cc0c580c703d229e429f84a91a511b7681582e50c7a194432686450d321a5412c825f06f216844e78a7d06d229141cd838f061e2a2c4a986fd15110da61de83e285d7035c31e86510c9a191434c869521b240ac86f82eb1a060da452283bd139e0de41be825512a6329c2d0821314f90da614a827519c640ac6338d0321be1a5c34a83830802273c0d9836906a6095466242eba1be1a54175839914890bae86f902b0ca2191434b86990d2a0bb454482eb077a273c1bc824b048e4002175c2eb05ce0a5413a86950f8a1f0467590d7052e332c65681f904c60a045f1872921a21d8c36e806ea1bf40ac32886450d2e1a541fe8373148a43764e790db877a346a86cc9b5037a0f348038cfea1af095412c8cad052e340a13ac69504e9435634a89b5202d434e1cc83fc84eb0a4414780290182403a06bc27501ad32fe078818e80e7118c01c807284eb0f0c13a46fd8426174465f436984e60fcc62e8c0b182e0a6c6534275a0560ed43288645077209d437e825506f20da237ed02b0d26194432286970d2a0dcc4ef83ff0366078c0c54275a0561a6c31e86930ca2191434b86950c9e09d41b98a1913be0ffc0e381b3031e062c07881e9144214fc28c855d099613ec27989fe84eb40ac13a83698732277a191c1b318b909d631e86510c9a191434c837907060e2c1258adb0b422b4c3328acf021b171c33f40d7874e0ea41918321063609d437e8369052a2f8c8698c1f205631b406b909d033e32340d390cf1896017c09b87030e121d943ae86fb0e3e043481280411996095c65650d385360a6465682611a051bf61b490d3191a06cc62e8c1f01961bf2869c0d10df940ae0dd902a8dfb434402e829500de1b6436d87650ece1c6437e90251996043460f829b053232b41298d02821b1a4c34a90cf189604340c8818b031a02d400e8098a19f1a4c34a90cea1a31a4c34a8033006a307c62590cf81e206840c64369936a1a6c3498695037a430c0c583cd200e0f641b480830346414c67f49b585c20b4c0054369837a40ac861863d0ca2191434a8369061e0bf41f583dd06920dd412589bb0c1a26d4866c5f7027d0da60de869706d2305c1708c5d200e100a865c32107860e9a864c31b074d41862658638879b418417286970d2a002c17083cd07aa0f740db8402879b41841e682e500160b8432886450d2e1a541ba81c107b2100c0a5826ea18f193432285bf0c2942fe25580c6a00b0aec15e8cc2879b0b9400582e10d2e1a548028403036e0f7412583cd0c19401634a83d5049640126b7c05f21920aec39990bf1aae2fd48638d6ea193017c5eb8cf919de431e22e8076a17f127c24d8be9217e354a367c49f09361b3a862c0d72139430e0789044a00f1a5480350c186360cf2845c7650e49302e8458c0b182542fe365803300dd42f63498cf11fba33ba85bc6cb0066021a859c7630e3942ae09b8c64a11b034c0678bc0a1170a7414c8ca2a0871c4c814c7630db9334603090b48d9f334c7ee8cd083af017c838400b83ae02a43499061211a42c406286cf20c2002c692500787b20e0c1ee4cdb85b230b60de83d8984b030c23e4ad581860f72367c47d00564112365c6931fba121461246c781aa034c5e6400b86d202a409f8cdb0016) (ReplayFast.packedGroup 6 0x6fc0de81a50186030405d805d0d260d440528cd71a7632647ea80d119ea34a403f82c504aa32ec01b906300de1b643b28743193a35847ee847d1aae00b4202840f04a235342d484570881327606180c1093212746ab8d7118db16dc30a43bb8bb23582052c0a3036606f40d280c3018201743498695014a0c8c6658c830d9e1ec43e08cc304ea0a4c14a8029005a063423e819119a602041dd87670dce021460790e7198a0f8415f901a87771bc438880b10776074a3e0c0a30f621b3c0de8ccb0646069402e807f058a408a3d8c033006a303c8678c3a80e7017403946cf8d261b3a052c0c301821a4c34a8fd50f62029424d84a3093e405485e86150c2216dc6a98d5b08fa1b2c23f8625005600cc6a28d0b031a118c14c819121b91ec60d981bd00ba1ec43a187650db21f0401b8c6d193a3232636c7c1006e1ec43a187650db23f540d9805d18da321464ec0d100dd31f61668cfa98db1ec43a387630de606cc0d2805d00da01fc1628c9d016203443638259190d307e2ec90f68f831ec43a387630de606cc0de81a500ba1f0412a8c6d195a320403f82c518f91f063d887470ec61bcc7ea81b3037a069467387c100fe327465647c1837a1c0c7ea8ce70f621d243ae87090e8e1d8c37987430eca1b64372835101ae06cc0df81a50186030405d806d03f6094412987c11a4a02042ec8c1f0c2216dc30b8c9d191a42dc68180d104ee35ba64ec05d058a322c63ec0d101612f461f082f68f831a6431e90cd0366030c34d86930c9a1a5423e848508fe00ac159859f031a08d409081a28f630d4406180c10176017434987b10f822f440fd825504a234942d48fdd08fa34b4690840508ba10fa5e8c0c300ba01b43498cb71fba11f465a8405081e2f4421e4c6d9faa339c12a8ca28f8301740de83510f6231f47ea80c30d2631b467890bd08fa1f0467c4c7d8186030405d86931a6e3f7423e8d35005a101482f825098db01fc3d8870303660694061805d0d260b148318c951fba11f464e8c930f83101422e843c8f633f5438180d7036606f40d280810f6217646758c85059a339c12a906319451ec61a8805d0f621f042d4906b183e16dc65a82551a41307e66082551a611f0606180c10176094430a81fb19811ec60408fd50e0606cc0de81a5018603043e0861501023f5402e85a920d616dc69a8c930f6233ba3e0cd41193e33ec3d8c2c520c51c0e81581bf18f2307c0de8c6d0146318c7ea8c65058a06cc62f80d1034a017403f80b10de61d8c3a386ef0eca1b643e080c30182017430a85b70b5231cc63e845d20d9028e0d981bf037a40ac0d280c100ba028c3818c5f18da31e406882c9183e1ec487a80b10de61d8c38e80c10d2a409411d903318c91ec681581bd0e0631b416481b318be034405186510c8a08dc1bc805d0d2e100463383e10f621f0a381c1b300da345c381910181a21b1c64347038146069438190ff859243e287ec0c10d2a409411d9033190943e602e90810eb21c8411d8013000a40f268bc0a3037e0694060805d0d2a1c0c1648d1721f242043ac8721204a08ec8198cf4a1030174370870b2101345e38182c9014606cc0d280c100ba03440658c07219e439c61a8c8501d6345c81250f98e060b2405181a50186030402e90f90eba1bd438f823b047e003c2d480b10c2a43ee2519014a1f3028c8795073a0e608fa87bc6fd193d1c0e05181bd0366069402e90d1191a034403786d90eca1c0c09e49c98d261a541dc89c8a1e71c240d2805d02791ef60d2805d0d261a5409b81d301d243ca051c0a3036606f4815805d0d2e1a5462f8c6d01a20b2487b840121e20f843e183c30f791f0e81581b318be06f463683e1037e31e460f81a5018202c437787650e5a0bdc30b87c2a1ef40ac87b8c05006606fc63c8c1f037a31b416481b318be03440d2805d018243d4811504ba0961bba87bd02b037e31e460f81bd18da0b240d98c5f01a2069402e80c121ea02c437787650db2433c85a8c30a1eb01fc03e8c6521ce301260fc6930936127c63a8fdd18e5028e0d981bd01820174349869506a6434464680d100de1b6436d87650ece1bbc38186e7216e028c15e82c31a0633ac13a90e705260a5460f8029010a43ce0c8818ca16f06f40d2805d216e312c0758138a16f06f40d98c8d01a206fc69d81a500ba1a4c34a90cf01e2307c0c6807d032202c424d849f216e34da878cd0306a6319a877c69505a6405a82ac01901624154364472b8eb21caa876c1c106e143ae06284c68e7f1d8c39f50e983fa0aca3a6c7390e99439e34a82a9051d427e84f80b0a1cb1bc4058432381a2032c6418323181d438e075902b18c543863498695026e03a40c650dfa086074a86ec05d0196021403890dba0521ba286cc69521af06f486ac2d307b109f603f827ca19b1a6c3498695003a0154028818d2173063c0d981a2a1530ee41f15001859e0a4a7eac69514892b6681586510c8a05ac861837295a7017406881a703a604dc83b87129507036415690a8948b080c16b829291c31d6436a47c3a056030c0df861118f21f063568c7e8da702c436980708e4b007402381a303191bf631286108dbb1bdc05843d7a05631b2175c31b067d035e349869501ae0bac3e0902b0dba340c636805f0dfa323406a81a711c2030406181bf1a761f0c675829307ae))) (q (q (ReplayFast.packedGroup 6 0x3c487a82db1aae01746148cc30f62335c03f86cf204530a606c84ab185240ac051904d19261a4c34a818f004603c487a82db0056355c818908908a234840fc807f00ba16a467c8d0709361c8463c875906a6420287ac0a3219b35c406350899ab631ca6b8c69b1ae140c66ad8c64a03f145431c4c298956028c34d86930d2a41340c7802301e230a416f80c71ae3039406d81a2985312ac8158cfb01b2324c6ab8c2905b630c46afccd31a43356c63a4cfb81461a4c2aa90469927028c06880d3203e3482618c40b093202046ab86930d2a028c0c780e92056017405886ef0de21bcc3b287670ec61b6436487070e3a324c6188cef8272318a618c6930d2a028c0c780f101d240ac02e81f9003200d461883532049324e34986950146063c0788c3f19a2330a614c437218d0eee6148c9319c5036606b80a30d261a5485b80d91a5a063c01583bb0bb227266a08d368777036484482cf19d503660518cef07760b4406c43bb877642dc51f8cef01461a4c06c85551391337e02e8c7f19f6337c0d683532062425a642c71f204927261679047185e2724609c6930d2a028c0c780e92056035c02e8081093a17646618c6506a604dc384875d0dea02c406880cb190a31746094c2fa08e1a4c34a80a3031e03a4815805d19f635c484b807f21f61c243ae86f5185e02c21ddccef01461a4c2aa8cef01461a4c1dd847d0056403a1ddd0b7086e28fc67780d7014632d406c82cf197601fc1dd8d138d261a54051818f01d240ac8238c7f19be0d4c0eb8c2f81a2032c61740d98d361a4c34a80d899df035c05180c51a263f548668cef1abd433606280bf216e40ac34986950146063c01490cd0c9a191421b85b8a1e701fc0eb4d5398ca2b4c6424d13895243ca677ccef0bb2344c2538d52a1e703140518d13208e42dc51f80c501ae028c34986952056063c01480e9052641d406880cb197630bc2ec8c9518ba309a4e4c6ad139142ae1a99070a0eb125c06b805d20ea01fc05886f30ec61c1c84b85d919a6327c63a509780ba31fc64f8cdea0eb125c062805d212e330c632808106a602c483a90aaa1cf06b463f8c7521c717646324c9f86a604da617cc9f18ba30ba866c6510c8a094412c837281b341340c7802301e2031c06c80e3034542f682b86d8a16f12ac37e508981461a4c34a908919d5425e05186930d2a33c4844d089031d411e0d681b1205631e26a8c2e10956411c6a847038aaa34ea365c7030d95424e1f086ca93931a4c4e450598d26194432286971a5a33ec6b88fd51f5e100464f83e1124a1b2a68cd0591a31421e2558610a107000c83cc05d00dd41ce36c8076a00b40141618cc49abf12ac2538d5e99df129c677506d81ce031a82fd0730161412e073903c8dfb0b5437e47518ece1d4281ec2cf018d33d634990328e8f02c437786f30eca1d8c36c874719ea10f2819cfaf191940b6349847c9aa33544063501580d20b440634c6d85be31b267cc05d19f130ee8578c3a9adf12a42b285509ab70d4c87c4d57857e0b246624d4d896e15526a2c2cf21cd344e34984a501ce344c23e4d41894a11f2696c13f1a8134a601980888e5340a43944cc181a612646604d2181a6032c60b4d1781a6127c2d78cc09a27009c0634d0b8986031a67cc5a9138d33d6003807087771ab41dd46f98df202c265dccbb19f5339e02e813898fb0b1463e4cc188ba01748494cbb8d5a33d265ad0971abe12646b24ca38dde02c2649cc29057e33aa61dc1f9138d1ef6060869503e607e43de4c0f8d26126c24f8d371fba34d251fca3f05960b346654a3f99be0b246a049c9a10e35824e3d02d04791f061a990fe8f7b0a4c6424743877a271a381c3bd13911b2e349869513b20f0c51f427780ba09da191d0290e6101de02e807684ef00dc03740a581a20af487c40a3834a030c06086930d2a06f40df81b301461c0c05282770646332c66b8c830f621f04661827505260a54014802d031a11f40c88cd301021b2c1f08cc521e6439c3ae8c0f0dd60212365c7b10646074c569871521c61d7461d86eb219e02146074277836606f406180c10d2e1a647ea87430f7a09dc24d84a3093e405485e86150c2216dc6ad8c931a6a354c31286cb090a11fc20082b31a1635141f0829908c623623dec07f00fa0204609848519e109de7ea80a50e0606cc0de81a500ba09dc6758c8501a2328c05886f30f7a1d8c001908299473f5406180c1059a0afc67d86fd19c51ef60d98fd5190a034460f42778f7a029438181bd034a017413b800321a204dc162907884ef1ef40528703034a0174349869504ee0634074903c8f7b06cc03680d10d8e032c3de8c8684ef06cc0368277220206f413b8c29034a327602e902298530b1415d8d0284ef06f40d280c30182017413b87bd183e02c416282c70dfa350260fc05d2095301e60390cf18691ef606b81b3018603040688c07090a307c64a42778322035c0d2805d01961ef413b90228f7b032c0528703034a017404286e90ec61c1c09e47439faa029438181b3037e06f40d2805d1a76326467a80d100fe0b143a180b10dde1bcc3b287630e1e1c1c3de83e11a52096468947439faa06fc67a807f018603043498695193a35847ee847d1aae00ac20784a1031a35346b881910072115c24286111852189486e82991a25029638180a30366) (ReplayFast.packedGroup 6 0xf84058901b0dde0a543b2909d0e1e06440e948d5980a1c7446a83e11816406a46acc17194e338c14d803d03cd1f568158c131aae1b1c3498695031e03a407887d51906320461a835303ea010411d88d18032238439047d58d261a540c780f1209a06440d68d572056304c37880d507c2413a378cc13198a310c65390f103ea41045ef46c7a056317c6338c61035203541f0901b052a0a5c13a8c6481b3020406b902b00161944322869717c62f6c5e486e7057e017c0d684010d8e2f3406c83e104ea3f5414a8379203611ac84946e7810206cc826819d03223174815800b0d262f6c5e4908d17822f1415f805f035a00ec3ea80850dce1d9c37880b109363ebc5fa47d580160a5414c827517ad176e7ea80630faa31cc56c8c3081b30204815800b17b61b1c5e48bcd00be06b41f080d9178a03ac2ed81bf17ea126c82445db801640ac5e4805f01021a4c826819103a61c543ae86f50162125c24d855517e903660058bd717b61a4c34c8695219e03c45e082b3201e0a6446a88df037e23442ed80d917e92f7e07581368153002c054825904b62f7a327c1bf08750e8e0208018815302a434986950366063c0148bfd209a067462e80d70d3618f432686990c9e0e8c39282610b42059427984950056007421a43a384ca0e8a5fec695200128fe60f8c6a8e4b002c5ef43a380162fb45eb85d9216e2ff2054c00b01521a6c34986970d2a0e8c06f872504ea35141678293060e00a4807818d018606fc0d1815f0aee131a392c63d0d2e40ac32283a304ca1a2c85b83ff147e1c94614816f1a4a40ac06b869b0c7a193c6188c1f199212fc61781a3091a13dc2884c2981ae03c480781bf197641fc69847258746098413280df20561c940b78d2501be1c948158c1301ae1a6c3498695186206b460f8cc9185e068c04b8315018203140c784c701d215946148136985f06b48158c13209a43840df8c298e121d746428cba8e4b1a6486780f1056a403c06083148093012434d86930d2a1c9260fc3531991304e02f806118c50e8e06b800b0d2a2fb485b8bfd0bb22f5c16782930052403c0df83a2980b03540668c1695b312d463649c98cda18e24dac2db0c291ec6030823c8e3b1a6434a905d051d1c0e37a80b08e03039c355c4a7018d10ee073890687471ab45fa41e7a13e0222054c0a917c5036635583a3203d02a61328d1a81470bfc063400b8d2a028c06c80a9087603640f3800a8d9f1d7438041e781b2028c81586930d2a0b841ec83dd21620f7c1a88d4d0d261a54051818f01d241340c8902b03ce1b3c56981af19311b3e62f81ab18f1079e06c86cf01461a54054c2dd07ba0d7c1ec8697209a1c0c054840303ce3542381c695014603641ee806d20a62b62367c0d90ca21914367902b19260fae86c90ef07d60dd2367c0d901461a4c32886450d2a1b3c15c83d907ba0f7c1a8902b209a063c8588375032200a407483eb052640146a946cf8876036400586cf092e1a4c34a80a3031e008c82680d921860b8486646cf81b226d434986950146063c0748029209a064481580d900ba0f641ee90b105260f7c1a88d5300fe02c437786f30eca1d8c387870703a604dc62f443b81b2028c32886450d2a0b4c1ec83dd07d640ac1ba40d981461a4c34a843b031e00ac4e4843b07ae1a4c06c8c9321a2035c04086cf19963f5467583bb0bb234b43818c9d035e069c8198d3a8e07125c24c8c6d1a691b3e21d83d70d9e06bc0d38cf51a751b3e06c843b1a061a4c34a80a3031e03c46258c9319a21b643b286ef057a020402e80b1092e126c381443b88761a4c0518695031e00ac6a0443b81ae1b3c38e8fd52056439c367871d1faa1a4c34a80a3031e03c406c8c9318fa017421d8c5119e200d403f8c1f0162125c87d85551ac110ee367871d1faa1a4c34a80a3031e03c406c8c9318fa0174040843b0162125c24d849d203110ee06b8fd500ba1bbc3b286d90876176485a8c3e88771bbc3b286d900ba10ea38ecc2901461a4c815871d035a411c8068c728e3b03643678a3f192640ac6af86cf147e036406b8c1304e61c7468c849b093a11ac82c471d84ea020434986950146063c0748c932056017405886ef0de61d943b186d90e0e425c617871d0f6201ba38ec08100ba02c437987630e3a1bbc3b2872d0dca0a5406b82f50be6271c11f800503ea0d4c0448c6105563012617c05d18ce327c6624c138d261a54051818f01d240ac6098cde98531b3c06c80d718523f548158c9321ce31f46174c3b87c2074a617c6930d2a028c0c780e9205610dc65a80d700ba30bc04080b10de61d8c3838ce71863438c63f4c2f80ba33c463a807f209130a66149047095233ea614c0d90d9e28fc34986950146063c07480292056324c61485550d9e28fc06c902b19261a4c34a80a3031e03a421b8cb500ba330c05886f30ec61c1c67786cf01b228fc8158cc30d261a54051818f01d2324c21b8cb5185e30c413a82951875330e32284370c9a170c0408d65215e201a61dc4370c8a19342e1805d1a26406c39985b121320edc82f4c319a1a43c4633808103ad30be6498437196a01746188cbb185e01fc61d4c298d2a031414990748d9f028c349869509561b3c03482df209a063c06380f11ae11b3e2558cfb0956028c349855501b212ac051904d19261a4c34a818f0046)) (q (ReplayFast.packedGroup 6 0xa32654c08100fe3252653c38f069d328e18183fc993f01f464cc1cf032d131625484c5018d32562be85e29927132c28e4c8d85b20ebc80b4c8b80c21d2c8478d75212a003c3d84c878102127439c4c1781ca305a642c40b08ba31b2641c1b901ca241a640c05f0eb63f4c09b4c7f8076017c0668c7d0eae41943724c7d832602121e2c2bf07c20f1263cc03901a6118c0384c75857e0f8436e80d9078931ce29a81a298db10fc635d0bd00e1319e255860e98cb06ec07b818698c717bc24a4c61817202dc3084c5f8e0e1a440f84c5d8cb208040178587046931461c48144989706b41a9813684ff0a5c0fb827e988712a42a94c3f8a721aa261ac2d3062930c620c84170cb130be22e85af00ea40e43d84c29a07e04da1fcc3f90d51309e1928346983f436c0434c1b8c52189c3544bd781962f5a60bc56b03e1304e29b86a8981f0d441ed4c0b85a6071421d4bf5838a2fd2603c40708793016077814488db0704033846c97fb075404390ad0e212fe6208843497eb0b847e34bf18966113a5f6c6ff0dd12fa682181d497c710345efc4b308912f6e2538bc497af00cc83c46d182723f443684bd186360e925e6c0b7016a0f625e4c6d907ad2f162068448874f0c841d34bc1857a16b430c8fd90f612b6639c9050947f12d4063427f857642ec13f49df85c20f624e3d02920f1270620684348e531ca483c446980fe0a5c0fb846891c340ec83c48d58a6607c2208c413082219623eac2e107b51f0e18c833c86ef1adc7de436f86de192c1bb47bda0de10fa054c061015111a615d846883cf01f40f3476780c2271a3b2c06120bd1d8e0408cc08ec30af468b46d780c61b5a3afc1a720c51d7615f8bd08eb7126c835475980fa43723abc1a717bd1c0603587008eab069c67340a5834e02923a7c07d1a511cf616190a680eb017403a407180ba01c211dc0610475022603e808884ff01fc13f444180c6110221fc063087d021603e808488e30204238443d80c610f2222c0630889110e031844284830184120423f80c208fa09cc05f027104ee02f813a827b017c09e413780be04da237c08108dd11ce0408472810f01f4043428180fe0a02366c7630d991bfe3b186fe8e731d9465146c58eca1b1239bc7650e9d1cb639c87608e4f1ce43ad47218eb21d7a38ec75d0ead1c663ae87548e2b1d7438a46c98ece1b2238bc7670e791b563b3871680331b5400c46d18da20062366c6cd00311b2636480188d8b1b1400c406f81a2017403746918cb61a42384c65b1f811c1e32d8fc28def01ac7d546f581c23ec2379c0e51f75168632e85a0869719841a5434d8cc20d32128c06904a113ce32f84f28a4f1a4c293414580ce05122cfc65d0b3d169e32e85a68b4719742d145a58cba169227cc65f09f113d632f84f489e3197c27844f78cbe13da1a4c66106910d3e330834e868f19841a3468b8cb61a2a347c65b0d1d1a3632d868c87671a541d9444d80d61132227c06b089d02c623380b08d1319c434446f18cc23f3a377c4151f951bb60348f948dcf002c5f846cb80162fb2363c00b17d11a6e0058bda8d33002c5e4463d80162f122edc00b17f111b617090be88d3277c13f44518bd61aa2037d0df00dd0fae2a086ae87af034c66843bb8bde0ac21d1c2bf01aa0f841794275a0fa1c9a11ec06b08a103663ac873681630124328864520560faa024c0d900923492054d02504f23f5a024c04901b2346a024c049036641340ce8c5d01021944322902b01b20dcc06b869701520ff437386cb08d602c47ea83bb18d6017c0d6823d04ae302c6548c471836010406781e6847b02a406c8cfe81631944322902b01b20dcc06b869701520ff4365846b00921b9c34986950366063c074904d18ba020431e8c13147e355c7d78165208e1a340f28c6b026e1c243ae86f5016208f40678c1a847b34447c98a108093036468d80a901b21c9404086510c8a40ac1b980d70d2e0ff4365846b00923f5412b83bb047a0eec67f8c8b035a017c06a83e120ce406a11ec0812056317c63386c707c2176a024c6510c8a40ac06c837301ae1a5c05483fd0d9611ac39280810d2a304c51f8d570746012406080c3034a08f467f82751916416c34a80d507c2406c05889c10de609e43b18c3f0e0e2f7a13ac06501b202a434d8699219e1c7424a8c29218e10347d5423da056317c63380d50f850126024869b0c7a1a4c328864d0d321a54826818f005203c40d18349012e407411a40d9815240ac00580d917da34dc6868c7504ba098c6ab805f19a632dc1a981f504761c843ac86ed047a06cc62e904d184e064403e80cf053a00f4042423d815203640058bed04ba334c1318cb703ea34dc6ab902b18ea017c1a9823b0e321d9439686510c8a0de468680d70d2e1a542008c9501aa0f844e082f304f20a5413a8cf081b3036412e826302c640ac60980d901020e8c1eb8ccb191a340c69f8cad034e0af406a81f5047a403c06080c3037e34ec60789c70b5216b430a8d2c847b07d415e808101ae00ac07480f11896010423689c7047a11a4468446d8b5216bc7d68d3487471a5c200902b18261944322837901b2020406b8d570d9611ac23686c7035a1f5406080b50dde321c6418c8106a61ef487e87210eb21bdc36a80b1019e301c07583a28ddf06b46ab902b1826235486786f101aa) (ReplayFast.packedGroup 6 0x3dd2701c46122691b2e03586cb1bce380c3978d5508c2350a397c45708ba116c7bc46cb816214f435481590aee44ca2b1ce850a66158a2b4c1f90ecd158e74286cb0e5e15a42b14f8584260d0a2b4c45708b63e342b48f849f1b379c6a44f8588b6117422b800b0d52122c7bc45639d0a1b2c3978f8d0ad2002c035856322c635547c2846322c23dca8b2c5ad223d428616190a0a2c71cbc23284611d0a1b2c7c685630ad2002c0358f751ab2458624586a89f1b01ac8b0456980d63e342b491619f0611947c34f8d88ba116c2b48f8c9c1f06b46ad472f8d9601ac032872f1c1e3ed67008f7b9bf211547064e0f8e5e363603580651b1a37d422f8e049b1b01946c64e0380d601945f78be708a62f926c6c45308b237ea397ce850d963634397848b1bce3ed2397c0bf01761cba6f3c0270036197c32e84349b1b01ac0328e0b1c06116470746cb9d0a36340328f7b0aca05846f340b1817e01a40328027205a02c43654f7b9d0a3dec22b846300d615947c34f7b9d0a36342b28f7aa2bf009c00d85eb08693dee0358f7b02c23d027bdc45d0ada15c48af84ef1ef5457e7bd800b004e006c21a865d08a145266f484551bc144d62318f849d1b18c419f4e85a29220026c6cd8d00ca01ac6c98e85017e02ec74384651d0636662b285529b1b363422e845b1d163a342b291349b1b01946cc914922be36342b58800a2bf01946cc8067038e05b42b28065226a366241ec5af105e20f28a4c557226245242ad4dfd9c2211546fe515d8b0a1682417c5cf0baa20ba8adc6611f4d456664386d88b831afc88945bd8b82191c2de51578066408a8aac06b22a7454c232845b1e85454e79f845d1e9945468a8846308ae3d0a8a8cf3708ba3cea8a7c0110889453660d826e97db064c5f6514b8cca1aba8a4c503102115462918550a24707d48915147a26214428a2c0bb00463e9c0c44837899613923cac7950f5a084c41b51438426166a5f6c08717da043a636c017000a31b28a0c5e50b3d44fe3398387216d44f62f686a8a25719cc1c0912aa26f200427e87e0a2630e7c8989135226d44ee33591398bee1aba89bc06b00d23d0477c868f0ce220142d78f50a26b02fc05d8552985330a41205133817e02cc2f384c6a26313ec2ad8800a25f0ef47f5512d8a5e1aa2690cd21068d44ae0348067064a0dd2894c06b00d2449e2c285be878b06a41e25125857a322a891c2bd0ecd1b5e36b87b0a243101c229843ca23f07d488ec2cb0f6113d60108027005a3e6c27a45218a42063a88dc41d0cb1446616182408e7b0b44154872d84060a32177c5b1010217640fc87670f621cf439182ef0e5a181265fccbf18e5445e1c283fea22b019c03281ef02d9444e34a86a8a2231744805510f8d821aa2886c67307161a32885c6350681442621191078afa1652882c37f1ff5440e0db902a827f04fc170860c8cfb199433e44e18c6613842cc51018b0a167a87fc5c921fb15ec2ca45178a7e145a87dc5ef012e0aca87bc3bd07c943d62858d1aa1e30b9430e50ef9b8a3bc422b8ef2a1cf3ba477a85d91df9438e33890b6a1c3088c1a750df8d76143434650dd8a061a0286ccf131ca60a6479150d18a1e3ec2337c66f0afe18e2867c29d1c85433608084e6a18f19c434550bb873242de35d868aa16b143c34650b183de100a857c3210786418a853c1ef07fd3c761e18f1ca13f1794354509d8a7a3ff284cc6690cfd425e18c833ea127084c860508d8afa165a844c4ff19bd42060198c858932321283fc6610d5141f629f8518a0eb078c1ff506f89fe3e72835c4cb09cd419e2fd9012a0c709e41d242098412082c32c505f80fe0aec36e46c580c207d4362505d893a102c2d88444a0b7020424d8738a0b30b240d89094a0a7033c06a8d7aa0a304941a7504f837a0ebc0c3504d836e031a824c4b5089d411e2ea85d11629410e2e585cf0b8e2c3a820c4cb0a3140ee2be8598a07301645fc503385da0f8a635cc6b087940c62db8250982f032c0198c170322021a815c2d9018d409602f9048a03f0a640fc827ca03b0164017501b83ee0a6c13e50198b16405e33a865884eb0aec179827504f9403625085ab087d40160dd80f702890f4e0de83af05b20f4a145c3af051540062ef8fd9876a09cc1d94f1d84f217d478e4fd7878e3f5619683b29f9f14ec04b81a29f97302c2014fc78a1e1a4269dc1ef0a6234ea7e1c57b0b2d3f0628785350aed3eee18184029f630e6c3834fad872e3eae09083489f2b088c1a34d7182520e441a44d658d761aa26b0c5310d51357e2fa86b09aaf192c6a9c39706913546329859e9a9b0ed41ff4d45884213aa69fc4d109e134ee2bb840318160ffa69bc6930d5134d635b86a89a5301f403f82a384260a8a692c6350b31348632a85a49a3714ac26884f29a33134427b4d1787720ea2689c07d00fe3302688c6bf061e18aa686c4ff0d01332e3328cca9a0f1af4354435986320ef41ac4d03843a00ba67fc325069533ee21685a499f317d42f04cf58d8207a41ff4cf1862e0cfa677c589005d146e29f851a99d719943404ce78d7e0c3c2014ce385b20f6266fc4e70c5e1a02096c12d09ed335e2c48587005d334e0e3856099a313442934ccb89f61a02662c4fb1987048c2794cc185da0a8265dc10b033132de1158346996b0c6c1d54cad83fa)))) (q (q (q (ReplayFast.packedGroup 6 0x1ac0348e9701d600d46cb86e920ee1d526c1cf7708c63e2237dc3f70016034401a8d830df536ce2b68dbe9b07271c38946fb8aae0fdc06881d501760644011806b00160fdc37d81890a52064c0808d830916396c2318e609b07019c0358c2300ca1b1c354857102d91bee0c8806b00ca1b1c08080bb00ce008c299848d0312360c6a186fa9b071214299806b00ca1b1c2308d830c8235546d1c5650a4d360e299810100ce019437dcdbf02d90fde03580650d8e002c0338be71bc6368c07583f71c021bec6d981a7027241dc3898dc90ada374c0668d829ba715b42ab806500d6019c6d181a717ce1b1c0ea81931b0736fc6c14dc980ca01ac0338da30016378c37d8db3034e03ac09c870b0e6a1c14032806b1b6602fc05984c70c2e37bc6e4803b0086360c2468df49b9342b4032806b00ce368c07580691b92016c6cb8d83091a37d42428dd91bfe374c2048de49bb302cc00d8099052a01a403580651b920aa46ec82bd01aa0bd26cbc1931b2d37be856806500d6019c6d18db301d601a46e48101017a016c01281911f9e37446c1848d090a37d46ff8043081237941468dd29bcb01fc0fc86c89ba300ec6cbc0cd010d1bee035806507ee059c70043f780ca01ac05d80b30df6136c27e84e30a0237d46e88d9707ee14cc0f8839d10590fde8af806500d62f9c36386a907ee3efc35c88109ba31bec035806509c637d429d848d1ba204040d14dd183ca44da37dc06500d6019c27d81010176008c6e886fb1b0606246f0c19f02d9365e032806709f63ffa37dc03b00ca01ac0338da301d601a46e480bb004606240c78191021e1bec37f90650dd2312c09c8def01360ebc0428d971ba5374627d8d1b0fdd2ff60c98bfc9b270194033816c9aa300ec5f4c0cd17d918f629b842d09db354427b400b8c7a13b40358065001645246f1400b8c7a002c035806517d205846c94dbf8ae212443544d9785320a6c6ec825f1b7d1be60e3806500b6365c37c9053019a35fa6cbc2bd1b2d368624f80bf017a01943a684450b5216c43098e1097d313b431e8be90015366e05d8023201d365e1618dd09b23019c0328d8f9b4211546d34be997d2019422a81611b212fa603281611b3502961a980a48d972fa483c463d9b1e118c31e86cb1b2e01ac74346cb89da1b2a6cac5732265363e03584ed0c7a3cdc00581611cf11dde2f291008d9701ac8a8463d89da01ac8a8800b09da115c22e81611cfd13b6365800b02c2379c00580650c7a13b42b1c5330eed13b62b184ed0d96002c6c7845d1b1e127c05f80b300d2019c02d8e6f1cd611fc24684c7035e3a2471680811b2a41747478625101a39ca6cac0cb010201a473780bd00b600943a2908f215a42543a782c3052a0a347384d8f80ca127c05d806900b6008c6c7848908fe12346ca840b1b3616bc3ad87450ea211bc289818902ce068a6cbc1610015207e13c8f96903317dc1de901289db002c276856d00d601943638de70eef122c1fa44ed9002002c2b1853d0d9611fc3bb848909da149c286842d09f614fc40c881f1b1b17543414777873e1442365cde7001602fc059806900ca1c94244848b0d961da68a684c68d97019439283f58ae21aa2005c00b07ea1b2c244806b00ca1da46f184611e6d1da622d84531bc11b2e1fa800b00d601946f28f3f0912115c79c43f5801614cc00584890a6e1b2c1fa806b00ca365c74184571cf51b2e005853b0a6e008c00d813307220fd440087770f9615d60e7856087eb44dc3f7400b80ce15d4005845d08b63aa42b183f50aea002c22e845b0d961da479546cb80d23c2a005c57500d601a40058f0708ca3c22005c57500d6019c00585db9d4a1194753400b87ea15d4035800b06ab3c9c2328f2880170af42ba80d30ac606bc1fa85db0d9643e46ad835106aa002c232839f0cfe2042005c00b00d635547ae8d8d0d5237762458e029b1b02f405d86c107b51da624f805b035e1da4406c0d3057a1ce481286d921051b2e365806900ce016c6c6845d0e5e3cac7858ea908fe123406982bd035e3e2c4068e689b1b1b2c035806900ce016c7938ea51e0e380c06981af057a11fc2468f7f1cbe203682d8033100b1b6483c46cb80d6119422d88010ab23a1c0ac8ed28bb745542bac06b00ca15d474583f50ac6176c40281590d9601ac0328e84900b01ac034806700ca016c6ee8e011b4a373424f81af1c1a11542d78df908fe12347038d870eb6033c89245db80d601942ed8e0100d237345f786e71c1a11542d78df9100a122c2de86a90c461ae477245db80ca36346f3848b101a11642ed86a90d723b8a406cd8d1bce01ac03286c71c0a1aa435c86bd10193a2e03580651da10fd6035806507ea3a2c768cd931b2e11646cd4e8b87ea3b4422e845b1d153b460358e8308ca3a1a742cdb30ab22002365c06508b220042ac8db88aeb378c6f284591bd10fd605880bf016601ac033806507ea45546f18de517ba114c60d8de1098e122c7db817287eb158c36583f50d3a02c405f80bd0166306c263825f062a1ae42ba82951da23b94397845d08b6123476a8ee71d0a39a2772c0651dc620347064ee388b2402c4084ed180d601947688e05101b20342eb88109da301ac701848d1dca11947718ed11d0a397a772c06b1da63b947308e8581a200dc13b90db0111380e7018f7308ca) (ReplayFast.packedGroup 6 0x36d46e58df71bb6069c203804301aa1b3485686c91bca07d46ea8dc105160a541558c7d1b090fbe0d380d5204908e61aa83f70df615bc04486e107ae059c00583ef047244cc24a86a10d4a14b48a242398dc2059c032856d0aca08e40d381af1b6d08e62058499017a01940128c63097e0a3436284551b7201a40328dcf08161264032805b04721be46d08d888d8b01a4032805b1b8e36c411c8d8087df1264075806900ca0fbc2b28db317e62f2c5e98bd9035e035415e902487df12640329133091e0fbc3b581a70f2a1b1406a8dde8f2b01a40328ddf057a373a3b5c0651b711b1624c902487df02f405d806900ca11543628dc71b62375c35485af034e035415e83ef181e1d923b4c65f0e4f196c28846fb817a02ec80380488dc31b840408065090a1b9e6fb84551c111b8603e80651b0211546c546cd8e0a04e2363c27d0e56417a313c35107a50f5e044856f07ee0d5400580650d8a02c43128dfd00d201ac2de8627073e0194075806900b60c1c12f83930b4e0f5c6e78dfb1b8616c4203804303ea1dac468911e87af019422a882f0f2a36f2058c0bf0166131c1eb856d0ae217bc05846c597ee11545f243d7817a02cc1cc8314816302c435440ab80ca36c422a8db8811315bc1fb816706aa115c22e86c50112123476740898d8a0d5422e856f07ee059c0348eb70d8a0d5400580350ade0fdc075808908ba059c71d80ab04be3ac2044c6c50ade0fdc0b383550016022406580d31c6902260b380eb017e02cc37083d70db241941f980890d9a38e430b8565098d02261eb86db215a00d436380888dc3117475f46cd88ba0f5c15e86e10e6a0bd471d86c7852a03ac1eb86d920ca312c22e802505323b2c1458eba8d8b002c068803511c203ac3aa45db9b2e2fb424c840b0dca1cdc41b846e88731b648328754815707d403e80cb04ee1b6483290690d8a04e421c80ab0f6115be1fb86cd06aa15bc22d845d0d0515be00585db07ee040403480670d8e071c373856f222a1f2c1cf88110a021fbc27986490cae0f941da8379077a1eda373c8010a061b361cf88108d8f04046c945db80160404033806502da01945f780691b9a1b9c1fb8355001602fc05985db2266131c36386bf07da37c43548353070a0e440f185370f6a1dc408587988d8f01941aa80bb0166002c2ed81f1017e1b1c6c38191038e1b342a98e0a8d9b002c01d80eb07e61f2c38290ad010e033c1f446c780ca12347bd45db81d602ec03280230aae15ac70581af093e0fcc38681e50e4e151c289818887ef01941fb8355229201941fb806917ba1c9405f80b30912176c3b44239807601f407581a71b2e033437486e520ee1b3439c8239026d176e5e4800b0202019c032857302e10fde1aa806b08ba0fdc0659151091a394a1fbc00b006a41e41aa845d001600d405e806b00d2019c02d80250db642b48a88efb1d3a03ac23f848d1e92394c20580891bca0a541468f1287e706bc09c435580d60fdc1aa915107e60fdc005806b06aa347c37d8035017e02ec0598023091615cc2638489091a394406590790db642b404381911f7e1afc889818687e70fdc035915306ab1bec1fb806b07e636541aa8d9511aa1bec00583f70bb601ac6c145db8bb603ac06980bb00d601a402d8dd308fe1b1c2328f091f020af41eb86d90db641948568c4b1ebe0fb460b8dbf1f0d1b1e06980bb00d601a402d8f070d8e3dfc15e83d707da1b6436d90ad182e36fc7c14dd39cc2119472f4dbf835e416a2edc06b00ce176a6cac1670df5271e0d7813691ab1bec1fb806b02ce380a363c0d300d601a40338ea51e0e3d7415e8e0e87e71b1c4e383f28d8f36540358ddc87e70fcc46a806b00ca1b1c05f80b31f6e306c26348d5817602cc29d88d49b07123470149c780d6379c6ac872988c6350a37dc3f7001601ac37d8ec11b063af4394806b1b7e3b4a394c06b006a38dc0658729138e1ba404349c780d638dc06589c68e5301ac71b80cb00ce3a440348eb5006a06443948ec91b9306b43e04729804602ec0c383a100d6413c75c87290536097c757472980d201ac75a81f90586032c394827c9b07002c03580670df63a4407580691d6a0fdc05d802307ae0af436c908b20ca312c7648d830322372471b904f030e3ae41d0901e9b93002c1fb86fb00d6360c0c880671d2203ac0348eb507ae1b648328c4b0dc21cd415e80d30166006c04c829507ca0bca6dfc463091a3b326c1c06b00d23ad41eb86db215a034c01a8d831d9a118c7694d8380d612340438e369793002c080806700ca05aa37dc6fb034e0fdc5e4800a98e315940b64bc980ce01ac06880351d4e118c7509079091a1b6c71890ad1b2d1bee1fb800b01a200d405f80bb0166008c37d9133098e36fc5e48c711b0614ec2968188938f00d44e34d8381a200d403580650d8e016c3548c1b0c46360c23190790db21b6c8568d971c9e398c72d82bd08fe321c72e4d83806a39847948d9721b60f5a638c10100d6019c32e86a51bce31c46a18c23034603ac0c98bed08461df25e4c0bf0166131c899806b091a12142478bc90cbe196c6a184610a2235525e4c0d1006a01ac03286c700b61aa460d86231b060b2c5e484631ee2456483c4bc985960344035805b1f023ca46438bc89b7f0fdc035800b00d236fc720848d1e0a118c7844dbf80ce)) (q (ReplayFast.packedGroup 6 0x169a3b8c287030a11dc23c827308ce1dc43f987a48fa7325467c8b448ee30a1c0c2847708f21f4c26380b30ee12c4627e84ff1621371e27e84ff1635370e43f8575153520ce64a8cf910651f4e23b827308ce1afc26186b71b4236a43be85750fa53706211903a92cf213c4b389af12f2073c2118ece9b7f32d452e4dbd86060fea4ddc227056d081e33189bb12f2081c4de47f5996a218a3c1ccb515151df63be8c950f051f7e00587de8fe71fd464a87f29b77174c8844db582161f5e0e781948fa71f4c64a87d680b7121423b805b1b5a131c18382b703fa36d26dcccb5147536de27e896e9b0325644b1896b0baa36026dac29305b618aa6d8c30321a536be00f801d052603040c34dad816e02d41498029030d36ae07881329b5313f427f8af89b13042c2754c3984161682433c8671b1530764a88c0d9b12259a601c1b303e1016e242852d08ee11e43498273052a06141d883af050e1aa402d87a59b421dc601780e7044a0ada3acc305056d016e32e863b0cb6119c00d806700d204cc1bc847f0f4a36a4035806900ca016c3b88c030216002c3ac4c0398aa31246268c39189e2f0c0d8803f0592127c06581e68ee301a40338c1d17fe300c606810b06a61dc26d4c7f907eb0fd4675475980d2019c03287590ee22f845e98353178d369e32e87a490c332d44304da5934632544d34da1850a060c0634d9f996a33e45304d9d85b2413c0de8023018d365e65a8a5e9b2b260c64a898692a7254c86589449b23139c6c7c637067d219e65a8cf910cd362e65a88649b0b0b6c308496999f225a26c1cd830cca36124a8c5e30c6a15f41d589509b13345c4a94d8789fa13fc4be47a58f4232543d24d858d02360e4df8cf91379360633e896a85df0aec17743f78b8e0fda058c0cd016135fe03090589afb03440ea4c81835e32026bdc0611bc91cbe3978e029af307947e04d298b8e411a63ec03b18f91d7606a875c8eb7018c3ad475980661d622a8c1bf0aa108e60df8238995300ec6cb4c6d873a437a635c5c51f85305e16f90308fab07143ea475780be1d5a3a7c0cb0e9d062e3498695031a00ac0c580c308fa06f40244c0f864e0eca290c1bf0a413016090910497fb0b5c7d1451d8c6614725f6c07f19692fa625b82db018d2f2614682cf04d52ebe2bf85e28f47048c27b47938f261e8a418c1ef0aed1e4e2f587930bce20d441888e1810201fc67c47939a5217bc3c947a9865a0dc23d3c39f1f791e4e65487928f4723843d485e50f4e32a43d148e1810201fc67c87a691ab19c4468c39f0d1520f633890ba8e8f1d1c000801118d520be32a85be8fdf034c36b47cb8cae0dd2220c40708811ede60281748f6b0a5c1d146d798da1b5a3ccc1f922311e567a48f550bb23c4a3c0c5d10b962eaa3b5c53109e51bee2e985cd0bae2eba37cc5f70bea2c4a373c97515c6042c43d46e18b8a174c2e88b168d9b2c448218b0a8a4303fc29046cb8b1a00ba34cc2031fc5154625785508c1b1adc1cbc3970d15182e0fd82508adf182c062860c891717dc35843f78cce19fa1fac7ef09fe20021aac3190c7102262d8911c8017019c1aa808900160fd422d845d1d510fd603380651b4a11646d3400b80ce019404483f706aa002c1fa81671b390fd622e806702ce3a4a005c3f501120d540058101038e122c22b845d0ade1b2c2ed86cd00ce019434c80bf016601ac0349133098e1aa43118e331d323ab42de81930b621e02366c06709123a8a365c45708ba019c2468ea28917002c044806700ca122c6bc8193038e0fd41aa8101017e02cc2ed9133098e1b2c2448d8e8d97019403380691b3e2f1c34c806b0d52188c6d385bd0b5e1e022edc53b0345122e044835500ca019c2468d8e87eb02241aa800b09160fd22b7c0671bce31ba245c45d0aca15cc033848b0ade06ac755456f80ce3a4a245c45d0ae6019c749845d08ae019c2458ea300ce1234719448b81a200d42ab81930d950fd6033806501121a641aa8bc707ae122c6c840bb8a6e13da058c03b17f902ae38d87b081130d5400583f70ade022405583f50df6059c0588027003610d4285850d0dc2006c013843509b603ac0348065007602ec5f48da88177020c05f80bb016601943628db5098e126420585db0dce36b482986cd035e154c6db46e780d601a403286251b7216f441e45db857a0b2c6d686251b7502c637386fb1bce10840b38489085a02c401d84fb01d601a403286f91b52372c06685da8df3020c03286c51b5a36d482982bd0932102c36681af1b6e15948a346cd80b61b1401d807d01d6019401190710d9a0d4c8568de51b5e021c6d58191209d1b1601d80eb034e1b146cb46e78df6059c370c0eb00d201942468d851af635f404084990dc235fc15e83ee8dc312246f380b1983602c21fac47f015508e62918188815702242b783f702ce002c075835500ca08e405581a7090a0fd46c081931ba21b1685686cc87eb12140d380eb00ca010c22a86cd215a365c6c543d78ada0fd211cc3550ade022437083d707ee059c00580eb00d2019402d82390d8a12643738dc71b62375c6f682bd034e035485546e780ca11546dc845500ca377c22a806900ca373c06a81a701d6019402d82bd20e20d4c6f946c580ca1b9a11cc3550ade022437083d707ee059c00580eb00d2019402d80250472) (ReplayFast.packedGroup 6 0x178c6ed8b7c968b367c5a2827308ce147628e8dbe9c17132c8668fce9b170c641a04b459b162d147058d9f1685382e8888b4c968b367c6c58285004e119c72d85171c162d145cd4e5b9b162e1c8888b929c07025c4dd4d9f850e367a700c41d0b3d009e0138e029b171a5429d846716b238045a78e311b15393e0e383e49c63196c35c86a8965b006c438828704e6119c6cf8e31165a393c59182731929393e2338e3b8a2e325425f8b5e965b0a1c6cf827308ce38ec7278c951659393e33284bf1c8309cc2338c951a1a2df271dc53b0d2a34d42338e37992a2e2a718c01b10e2119c7188e371c73146c25f8b3a9c6f12fc71ac4671c67145c5b14e318a761a5469a8b31172a199468684bf16fd384618382b69c1f19b4706c3bd0d61382e260817920f5382664a89b283b7076c0634e07849616f2702c5010d01367e6fd84291b3e380e05f847c9bf712942cf8df9883a11f26cfc4290862365e0be802e90e3006c4388d971b3d36fe64a8cf91711365e13984671be2365c64a8dbf1be2365c2338273192a3804596889d1bf229ba6cbc2731b2e37ec700c467192537fe35b8dfd9bee18ac16784a51bdd37ee539889f166237e608582ea9bef12c416d8dee8a3b14742f14d9f803621c46cf8df1907e0a4c062847d1bcb10746f2483f841620fa6cfc27308ce36544a88d9e9bdf0a4c016847c9ba314cc887487190e2374413984671bde2ca46f88cf90cca2b9c2eb867e9be333e45a74def90e2374413984671bde37c467c86650d0237d62808af49be7172c8054b0589fe14045824df199d6140457b4b0789fe14045834def84e6119c5bd8cf916f137b60dd80f70311379e07284c69bcb103c2cf4ddf876a1ac26e7cdcf170d377628b8b949bb718b46864dd1894a37426ecc5851b99066e0e7819a93770c0c4dd4dd7934e261c28b899c9bab132c1aa4dcb9b962d326e8c01b10e2374435c8dd388fa00ac26380b50311374632d869509021aa2153c26f054e09b26e6c6710b71372e2fb8b48962b17d42fd8b149b8707741ce83fe9b7317d42fd8b4a90e312ec4384dab8a062b7a4bacc9512e9369e29f912e9b3b073c2ae45178996145a438c30710e12afe6d38aaa90e3006c62d8695090a0adc4388227097e09cc2338a5f157e32546ce8b370a362cb26cecd9d19262df26cecb110aea367255fc27308ce2afc6d3cc95154d2afe64a8c93157d297e2408d3490e3297c15b8c5b0d2a089c25f847d00560084099840f08ce120469a88711662362e28d8b3a90e321c46c58c9316fd362e6e385751b1521c64388acb159e2aac5608a9b021614fc2118e7c94bf11f4207841d04e6119c6d3859f14bd34d632d8d349b4f119c4c38d9f992626726cecc931139362e649889e9b0b132c83e4c5b8d7e0c2c25d847d00560ebc0c481b30801006e62d801a9acb07f4118894e94f732542f08a7f0be629ea68bcc951501316e0c0847708f205fc0bd8c5a8f6f1edc0b94c5b812e316c15b8c65060a40f2184cc6505b206f41844c65804a02f41494c5b83fa316a184c293018e07f418482b698b708944a74c558cb6359261cc055056d303664a8a5c973b17d48a54a8999f22ebc5d64a5f992a26424d8c4ff1b9d25a61dc8bd092ab1be458c4953877229e24a7c293017a00ba433c10b211120fe0fe85a090432dac8888b768fe713f457a47eb8216425a1d5cc950bc217d44d8405b8462169200dc27308ce016c00d86c10d7a1ae41d587eb0fe6367c41088668fe709cc3f98227107e0adc1678c39052520fe24385a68fe71e0c3f991111b991fae2338273181a25a467c8273129d0eae23b801b0d7a119c3f583aa907713ac08588968fd709cc3f48cf900161faa3f4c00b0fd1208608585e30efb18d419f47598c66139200dc759003636bc6d586930a5a119c1398477097e36b46ce8d850efa1aa23faccf9192a32d453f47f3996a2a223bec65d0fe632543fa877d0216367a3f9cd8b0efa042c6cb477d98aa31243568c5a80371d6429684770d2609cc23386a9097e36141d5865d00361fcc6d580690c7e18ec03585c30cba20cc3be883f1076042c2fb8c5a8eb309cc2338759104212fc606896919f2253e68b895490c317dc80948258366031a410c46704e614b4349910f0c8611dc3ac8dad1b3a18ec6328a4506f219744a889528eb314b423b869304e6119c3548da7075713046d0405b84e6119c242805b0eb20eac4458861196a178c4128a5a8757119c139894f134e178c31a83aa8eb311dc23c87591b96002c3f1475988ee09cc2338a5f104236842618b9d1676229c08587591b03083c1a14b9d992a33e45ce4b45a2222e9252fc27308ce36924d7cc950bc62cdc45288258c6a259a410c825192a20824b3c10b067d222e65a8a788ee332d453b405b890a1dc402d48898af2178a431c10b06851dc65a287711b5e36ac23b8dad1b3a11fc1398467098e1afc31186290d6e300c15b820f10c636546dc888b192a29744b388889117297c4458967839e21961dc83e490c7119c6d4896710ca32544d790c110c526be2ba8cb5148121966e188650aea26bc2118ace90cb430443249af821639dc74086ad1cf9259e6c08967192a15d44254967935e25e44b385d51379373e2e8867c9b9b32d453e4dcb850e06146d0802f01ce08c415b47718ee22d1623f87a5844e))) (q (q (ReplayFast.packedGroup 6 0x17f46e7902f1ba619d425f878b1bbb25f44d581cf09fa15826e9c5fb13723746339878a9b9f316c3c6c4bf131d17f62338d17135a19d42fe89b30f170e2c34545fd8cf212fc6e1454384962492084c6bd0d7e1adc084896b1bb62582084c6b70d7a0cb423b84671b863254817827307660ed408489ab07ce22fa084c32d04e60ecc1e783b512ea0b1c35e810907ce1e7c68543e7839e326414c83e682130ed43c6878b1176031c2fe8ffd19321f5c06485430212079a6e1c9b31bb6268a6dfc21306793196632902e9b7b13ec3444daf9a2e22ba4e4c319139136b62f88e0e9b4b084c3e14da184263e1467584e32075364620d911a9b07345c4974d65841e457269bc6bd0d7e1adc49087d711c52dae8058343067e164c5b54d178afe17ec2ee4cbf92c63fbc4d14c658be2344262dc4ff0ae930e633a87a894fb0c6453e4c25839e43da60ec6670d01303684b8a2492cb17ec4b24ba1821629e25b5c63709d12d162fd902e965b1a2427d8d9095130ed41f14a7d841e0cf253dd097145129e66c784e894e733ac4584a558216337a4ddc695065a40624d8c3bd13ed006e00d848512a525d619683d10765254634a895092a70c1c1594951890a306c159488b80fa32ea3c0c41b01fe3f3423e43098d7636c2105c53708fe129427884d309a211f206bc02701ae25a41848ce311161e042e1820b1bee29147ee85370cbe11fc252847d005a106c27b814902be05841b783370e4a19642de86768613035c0138951111637dc5228fdd04e6119c18485bd192a2a22184c4fb0b7a2de418489530cf9253e25284c68417082c20e894e92a717542e78baa92a31afc6fe488b81ae1e0c2698d4090e30e6413447f5871209a2103c4d30a39009e06b82070a6e009c3c082870fea3e6c3d147f5881e365a3e9c5d10baa25ea3d9c6731fed1e060108d408a3b12ec23e43ab81860f6a103c28701ae009c28e8f9b0756081c3c085370cbe1a5435486c30a161e0e29b847f09e11e0606b851d0d2a0a1c01382730f0614dc32f86a90d7a34d428e802708ce1e0464a87d301e200bc20787b309e11f4e2338c950a6e13cc3d9c4fb16be33ac28d8b8a8f070a1c29b842d09ee03c4700802e8f0314dc32f86a90d7a119c5b1851b16b1147600e802107f330940c443ab840e14dc32f869501ae09cc2338c5b1ba2374c061818901e213dc21684870a3a030c0c480f109ee108432f8695075e0eac1fc82b716ee083c5b582830b350eae1cc8dbc850717442e98b1a840f14dc06b812d08fa030c3e98188825b103c3c040d789a211e423b80d718ca081c04b817f02f604b44a781fd050641b415b43098f6625d44bc412d8a6e10bc096420789a214dc06b84791b5e081c21684f701e2253c6b2820b0b49081e10384d101ae2024184827308ce1fd429b878308fe0eaa404c4d10a6e11fc3c047d381e21dc628684f2840f0c24268853701ae11e4349827308ce1dc43e982070d82307421683ab8a1613c2103cdaf0a6e09cc2338207129e03c427984fb1b05081e32f8273041607f41048cfb1b4a0eac10347d38d721f4a3b8c3090a6e035c23b8771101200a40c381b30a1615da404cdaf08f2253c07890f48fa711dc3b8cdad098d0c262688537061203c423f84f686131a4c32f84d101ae36bc23c827308ce253c10581fd041233ec33188330d7a1adc4388783192a1dc464a830921ba20223c1c7d30f0521c62338951132920ce29b865f1a6d202665a8a508fa71f4c65a8a7d14f21754281867c8f671ecc3e9ccb514a91ece65a8a7a861332d468b40d788ee11e434985370cbe09cc23383af0d52035c268830900d2019c29b87d3085a13c427b84fb02c20dbc3f2800b1f3a1eca3f2c00b0fd91f4e3f48c9500161f92184c5370d6e0c2421687818a1a13c2184c8331011035e0c2828709a214dc6d0802f011e10bc27b80e71871006e00d827308ce21c4596830901ae2c9c6f887d281af382406b827308ce37c428e45c3805200ac14980c508f9035e4b4809701ae170c6ff827308ce1e0428b89528f0337c44d845c392d2025c2e181e9197d170e6fb8a45012e3f7413984670b8629cc4dd8781181a222a539c517174925a606080c31bdd170e5c98b7f09fe380c6e740d78b8629cc13980d7151625a456d40d78a76035c7184a7384e638d46df495394f22b2c4a98bd08b87025c2e186c103d2382c65f8b95037a370a2e1cdf7148a3f7413984671c0629cc5a285c31bba2e9a2e1c6bb0ce23f942e14b4589962e845a28ddc974329e45cd8ba1063615ec3358638968b14ec62a8645168a1aec27d8fe694e732d453942eb82020baa3c0c5bd0f0126c65c98b7f13622e1a704c273132a37c47044e0b8a761b040f4857709f6382a704c467075537fe0f28cbe981b13fc3414b4599a6382a55fce0913790c2600d8b2d10e209cc2338309168a37fc6f88e33181a25a455f4e339c722cc26ffc27308ce37c46ca4b45803621c459684bf168a37fc6f8827308ce199471d8e409bff37c42338273097e2d147198c951bfe145c5cf4e339be209cc2338dff1c6d375e2fd8b84968b2d142338dd71c66396e5bf8ddb8cca34326ebc3091bae119c6ff8517174d375e1398dbf94e625a456043a587720e925a2c467097e375a184c09706161afc25d830903c61002596c87100362cb45a24d9f992a) (ReplayFast.packedGroup 6 0x196c20e84671236227200dc4bf0f5a042400d851d08ce17f444f88850a2e2e9c48e866510aa084c34084e31a4a0cf244fce5b172922764538517113d211627e89168f5b1eb420e81090036147425f86b70cb619e4233891b113a23c44a18844913b229428b889c92371a547d349178846139247dc8470f1622b23d6c4bf0f59236e02c84348f5b042428e87ac91ab17ec33586ae916b092c61c47ad8036042423388b519263f7423388d5122e1eb4109902f0be217ec5c887c30b7a092c50e48d58cca23542be8b6b19d6137c31c84e3067640ea46acddb16f922d6649899b1bb6268220ec1090a3a107244bc02d0519221628b89a6883b1074084801b132a042c23384bf0bfa21567c289130a2e24722fecb870a2e2e6a240cde51a811076084851d0bfa006c2408109097e042c2338855205e17c42fd8f851fba119c45a84a508fa10746e6891b0a2e244242acfdd08ce1eb4252847d083a345c42a85f10efa177242acdcd170a145c5cc47ad973e145c5c5478b842642322fec1090902042c5b5851d0322119c25284bf0bfa11f4015878b04e61e6e4ba81888f1706444d785171b3d178635683e2890304247ee85e10f161e6c233902f0be212042e087ad0ff318ec31f85b88f3704242f0879b0f173f74233851d132240bc2f887f9094a12fc23e841d0f1637346ee895c8f17374c3c589648ff31af435b89ab0a2e26822f0c10908ce17846f78c9312e117862f0879b9322197424085c08bc317846f7895918b612fc4b946898c9619542dc45e18212264428ecde50a390a961968fd7078e19cc1c3869906e104262f38109054a060444242a582120a9400d81850d2a197423c87df060211fc2cf86530caa191c1168c5c8603169c2d0843119dd0a9625f81090a5a006c23383010cb61adc2e085e112b62aac55388db154a084c846902f0be240ec3158a8f05ca117c152856103260d0a2f0c6b70bc21e6c27d86890ff2215468b8b410426423481d845f15c9215647c8b4511f51fe647e8b4304261f0c6e889fe8f371adc3cd87f904261f0c2ba8dd113f11fe62ba8b368f3715d447b45e1930e260c4c081cf205e17ec4c28689079313ec2b04301803604242f083c908ee119c3cd87f906022d3a3fcc467164e2c8c1098c95211a09cc2ea833d06322152180cb470ff20c045564855951e3f5c4f1484d861e0ff23cdc8f911fa319446d43c988ce006c084852d0bc211dc3cd895b0b82365432182730766060c1e48d0a8bc325fc59385e111e621345a38213211a40ec22f8aea909b199433f8dab166e175457045e199d615d459f4201839e0fa2084c4bf109a042410085e10302119c46488971a2e215444a8d650f8517860c082010bc2226a427c4ff10f1213608482010302213c2338d1711aa2132100c4bf040119f633a8374840314b4084865d0b82119c33e8201021626944dc8acb159a345c5648689220213ec6a249b98a5a042432e85c10cfa080408589a508ce26e4296865d0b82119c08588c913ae0c6455b83411a2e083c8ae8ab493732b6c54f84fd09ce345c31b8ad71aca0d024d2c201021619f40848db5134a425c4648a06934b119c5d38d17174623562c2889388fe167a3cfc10b0329080629681090cba17044ae86950cfa0614084865d08f2119c44989ab134e1e7c68b89a522ba1a24338910109f6108421884e5005e132410048939b6e15d233ec67d0216219c66f878d8a022bba33ec185021211e46ed879f12e6140433e85cf134a45741168d0286031afc81785f1060104263c6852d0d2a042469a8b7882131e34084852d0036224c0c0846711e2211410988d51287084c3e1903b0846220c6e8885291ab1adc81d84231105211642386b7205e17ec46a884491e3214435b902f0bf6235442648938d2a34d45b7478d821212fc0c085e199d613fc4494109803604242f0878d11e2042c53d8941212e232a4a0c21310c523c65bc88c98d6e37423f6c6990f511e3643384bf16c5178600d81090216119c2f0878d0fda3e1408588b5212e230468b8423119236f427547ed8f1a042c2339097145a345c5968a268f1b11dc233878d192a09cc3f6810b1282374445ac8f1084613ac27e84bf12411fb6196810b0d6e34dc4ba83b304260f3c81d842309861fb4063478d8f1a119c45a894182160d0c19f86350bc60a6c65d48b59ba224a23c6c6b716dd17f625f85fc8bc3006c084810b16d6006c08484bf0bc117f60858cdf09fe425c50f45e190ce2d7a084c10913290f9e0e383e88213119c08483e70bfa1e342f047ad8d2a34d445a478d8a5a11dc34a84670f1a40bc2f8895d1a6a1eb4180c183060218aa3c6cdef12723e7427f878c8f433e744a145e188ce17f429684770f4225044b1866d0b82190c0c183010c5617c42f08fd90d6117f62fe902f097e1e2e2f8862b05ca0fa41f181cf0f1524de2e49108916b17ec4dc45fd87be25041de84bf197d15762808f9c87cf1af435f86b707ce24dc4b0906f12d5028e18880a287cf119c6e18c95205e15744a488bf13560ef41f3455d8bfa15743c5c3bd127d157627f81cf0d5a15722fec5fd07ce263a2fec8b520de22ea084c52d08ce04242fe8dcf1be2325481782731fae374c4b586750f1537c62338c9504e63f5c4ac8def8baa44226e7c9631fae0f1c2e086990c760e143d445fd88ce)) (q (ReplayFast.packedGroup 6 0x1ff41038d0b017e2aa4214817d02f217ac4288655066a168453e87b890a317ac685883f07660f6c05e8850955314fc6c288d51b7227f47078aa88ffb20242f0801b0bd60cb4685820715562cf456587fd1a492b2e339859f021210842648acb09c92cf65968b2e955714fc8988d250a321324084496580361a5429d85429013178400d880912a7006c33885850bd6342c4b248099556081c4048d8517262e34560895312252aae10388c9155636145ac4aab96622aac6d389fe959319ac579481785da18722f0c01b0bc21f4635d8a1c8f1f0b3c1d945e180361a542f5853b1a6a2cf42f08b650f1e17d45588e0f12a2231a3c7c673065a17ac0c08d0b0d2a14ec69a85e116ca205c3c78b2d1b561f445648d2512cb2594880478f8ce61e3c692859f084220dc565c4fb1fed178634a853b0bd634d40c08b7f123a2b2c5d284cb05da14642f0861e967b006c34a853b0bd634d410388f716762a946d58b3c902f060468588171a4a17ac2cf8cbf0b4121464288d969b570bb42fa861e928f3e744a34da9848a16fa6cfc5e522b936562f8853d2295364e2f285a69b1f0e640ba4d8d9b0a2d726c1c5f50c353606026826a9acb1a0431784e49a8b19742c290169a831e346754d37845a169a692c5890b0e365a177cf471e9e12741774965885244a44b285a09a2f140c59c4d0b8a7617ac010809308622e2a681ca2509fa27ca404c80916992a3e5478aa499df33bc4be89ab09fa262a677ccef1b0e140c4b64cef92e614044c04a8f8a062a3a66fc9f90a0227a200dc18100351e363c68da91b562caa665c33507651e36590878d16cd20fe41f8b999732365a428c21d0601006e00d87e110a132fe2148965843a365a428c4310852365c2c485eb10a10bbe7a58f4f1d363cfc77b8f211e223d1c0d782ee8037152c00d80bf8bd602fc2c3859e817f14ec2f58b8b0126023426380bf12ca365a00dc2070a2214ec2f5801b092a024c2cf85890b0e365c0d0819f1b2531966cb87e180161f8262ec96f0a06266262dc57f0be6177a61cc5bf0b7209243084b9f8a7e26325ccc0bd05192e4634f85a0866b0ccc19a802e9717350424a4b8581b6131a5bec2cf05192dae087903703a92d262fa866d0d5d2d166c78518966f33ac2818aec965b15fc2fd900120252afe3178518953719d412585850b75150e2f28d3489db19d42a14207885a081c2f58539092a06842f584ec94f704046c04a738b7e16ec52fc4b50891288670789f6943b19742f5891a93730ed41fc42078302081a1fcc673065a0ecc34c83f8935f17ac2169100934b17d42ee862d0d612616176820092e3083c2d149538bee2546176861e915f16142d14809966220245a447ed9fae0f1c3f648a5853a0d0a442c42d0bd62592404c53f22751fa63f485d10bae2c323f4cbb10baa2c62027c04f01310f262f5859e840f10b42f58dfa840b14fc359412d9b4a2882013c027132a009c00d8205025a2de410385370791081625f8204841714347d84205840a006c286820a890f17a4889424d9b4a28d2102c01b004e245c0c0847f041613ec1028777090e29cc2ba8adb159e363454d420580361344295847f09ee009c3f484770306130c063820b08f2179c0c2865f0d2a049c0af8161029200bc199828912a2093433b8c5d040a0bfe17f8266849b09341e7836e890f33ac5d34027804e006c243812c8f3714fc5aa412d8a6e129423e841b0259121e00d8809004d0fe61c687a8804f12fc01340d784262272013c8a51332009c00d80d712a5009e00d85370bce229406b846712e2221401383f9090e13dc080879b115e146c6064885840e221423f853709e213dc08088af181a13ec4c1c53f0ab522be84b8a1c910b119c81785f11fba2214210903b0426381c6c14885865a245c29b869509e213ec32f8467094a11f480c88af110a15d444d49758a7e2d9a4b8c8a501ae12045b747a38a721e8a4b2c5890b3d1e6e078879a92a714dc252847f08fa106c3d149439f3a24e248bc65f0bce14dc2e048fb8c6e2272478c12309d9229600d88a519d50f2623f83c887f3134c26a83f8879313c427b84fb02020f22243c5e7090e254a06bc01b0cbe14ac06b85e70b8122761a0889d0b31229e21091068f07175433f40d780361e0c06b842d0eee060423388f1114e36ba478c42d0eee22be68b8ad6914f14ac21684d109ee12fc08084670fae1ddc44248838b12214610e85a08f07035c00d842d09a214ac66584f087933a3434041978b12087c2d040d78036060406b84d10a561e0c0cb846710a20f244238883042623ec81785c90be222bc3e1885d04961bbc2de43c9957614ac26884bf07922484109852b09a2229a428c78316dd065e23388bf097e21444d9896b13562afc0e78195032e040414d84f7084240ea453d03b113a0d0a3c1c7830035229627d820a8f07134467584fb0f052276210810109ed035e2f4801b01ae227244fc32d079e0eca44ec5e90a56197c4a848859a2e2e8a42ad0971f3a040427d84f28f5b015427b43c9839e1f5c08083c909e5006e00d86950bce297a2fec6b711a1042632d8695065a19cc32c401b8212120400d85fd1656402c390c5d515bd17f600d8b2287cf0b941f3451d89962d72240c5e50901006e2f3801a8a2f1c843a5441d8afa0d54463401b897e04243d6801b0d6e) (q (ReplayFast.packedGroup 6 0xfe61fc87fd0016190c35e871c8ffb0fe447b832d064e0c5c4cc890503022de42be85550ffa130431c4905862e36fc48048fb83ca002a47bc00b0c961ae4287831291d336944f148df926a084c4df48cb8ba617d44b048c7878e445a1fcc00b07f212fc5bc8b7b165636ec57c47fd972e36ec57f45558cda28421fcc00b07f2144c28ac1790d7235e425cc4b90aa90fe634a800b0a6a20fc1fc8181217619c45ac85150ffa2e3c49b8afc8ffb1ff448888e90b8a44223fec5f5025a25842e98afa8a2b23d4599812d107a2cba1fcc695001614d441f851507f20ed40c088c7120640cc5ad4515801614d434a8181107e231c28a891314322e4c1de90328a2b002c34a8535107e060446387fd119614546d28e0f0bea245228ac8c51436084c2fa85149197281400586950a6a20fc46388cb0c5e2d6c1de8d5e9197002c34a8535107e139c0808d530f72267a463cac31582237c2fa89610ba62a4a3fec00b0a6a1a5441f87fd07f20ed40c08b3311ea40cc55147fd83022ccc3fe8b309177132c47944c189962caa096c5c50be6258206bc4c10972031a005c0d7001604b45af441d8afe177a096c12d01ae002c675850315e10a9608084f2825b26ac06bc0d711f60c9c15289a7123a0cb409642a591f6195c1528539198a33ac48242a5854a2e944d480d711f60cb40c088bb11ee231c48786690996107245dc8b911750a964d4857d01ae23ec1968327062e24fc4c08669030241844cd40d791f6195c4c38539198a23ec06b891f054a0cb418b833d0426232a152c91f01ae0a9449989870a7223ec32b8aaa923f035c47d8327054a247c4de498781ae23ec196832713522e9427f88fd930e27fc6d288fc923f0cb448f49598baa2562461c1e31441035e5658a0d0a7224142be88fb065a0c5c32b80d7197e230a565c8fb064e24141528c5d19d52836506890511f60cb418b8dbf1692230a506c90511f60c9c1528b8d19d52416152890d120a26a429c857d11f60c5c32b80d6920b23ec1938a0c91f723ec5b188fb120a361c5cf8c6d0a722b2c6754d8d8ca6134c53946cb8b161b2a6c3c2a511f62d9a636c8fb18da2d8a692c2130b2d31b647d8b9f18da26a2685c58d1b5131b65908da112092e9667589a892a7134c4a94b9f91f6006c4c74b37884e13da47dc8fb173e2e9459b853f18da32fe28188e698db084c19e86370a312b2e27d8213068640ec0808aca91973e7446548c39f3a230a4cec5f513392e965cf801b054a31725cfcceb11f51fb61c187ec97330e0c426c6bf10992e366c3897e966f060459b88fa969313fc4794aab842626261a1833d020218d44c484f691f72aac4d48539054a006c4cc853f121a146410984c90c6623ea565c42109f12aae152818116b9254e10d822906fa254a51fc21b045200ba4dcc3db05c20b742de49a9935226ae152800b16dd26a615289b9124202fc4d58213174e26a481d8423161128861cc8ce6941b0a944cc49b9854a26a40c08d8c93530a94595499d8ba22582126c24d13792586846861d052e20b24a2c22906991b1e15d86c6923f3e744a248b9842640ec27183428e3b179c48d470387022882152c8b900162d7c45c82a516c5151e381871d0a8d14564ce902e854b22e40c0891f054a3fcc29d8695107e2d4c2be8a07131e2d9433683190bea2d2431c8515205d247e45c8ff30a76247c1fc83b50a761a5441f8ab116ca40cc482491f8d2a20fc5588961123e1ee4463496192c217d47078a0692c3288c6d289a8917736944fc48b9801622ec15288b9030225843cd8aca917322ec45c8181155626e415286bb171a14fc51f8a0c971b28646d2891293731a54554857d054a2e344dc8b29141e132c4e44b8d92062d6c109883d167b31ac5ab4aab8a722aaa45cc8bb1fe606045cf82a511722b2e35d86b3147f0ed451f4abf8a7a1aca555cc6d0c921dc2506cfeb14192aa629d883e947f0e7483a4a21825e0d224dcc53f0bea2afc357499d9f2217644a848bb8d2a14ec41f8181133a22ec4b28b5b1b0a146459484c90ee126262108598917726e445d890b0bea26224dcc53b137214fc6c28519099218bc3b886af0bea2c9a4dccdab16b1267645b8aaf0a32361426487711541262689786b51372230a4b2c53f16b525863368a0892b717d441648bb8a7e240a45cc66d12751dc60918770916f14fc557483f8bce34d23e8c4fd0fa120b62be85de8fc701ac51f47df8b923f0a3e8c423106d1786618823c8a8710848a0400b8302002a119c0e7018a0c52110c22b07261bc2103c3b504e6303a05fc32700370e4c7d5400b817e006c1038221001602fc00d85430cca08cc70287e28a8720b4119400b801602fc00d820704431f7c119400b817e006c6c28221001608ce19385eb02fa08cc692859f0b4210a47d442219bb62bfa05fc5e10d2a1f4429d8d0b0a8602fc2148221107e269c4b088bb1b5626a241fc7d11a1614ec34a8543017e10a411085e1040e20fc45b8987131236ac4ad483f8fa2342c29d86950a8602fc21482210bc236144ce88b9133e36ac4af42218bd620fc60781bd02fa08843788301070200944a9422184423ea48958953805e2e6405e83db181d08ce0958233069921461cd8ce68bc30ce400d87d10302254c2f048098d3e23423fecaa30bea28823dcc5f51c1d17864b288090bc2) (ReplayFast.packedGroup 6 0x9a269bc53709f1341e1708610810b00cc0424cfb87be01ba179c32305e5337e33489e4998b06fc0c3427583ee0a5c13a40ab858602aa234ce1d1c2e11a470d4cc385760bda65fc5ed0b3d12b6256841504791816645843f0023004400b87668a2f145c3024c7d8bca3442055cd7b015531d634f82b08bf317a415843eb8bf20faa636c129069d318e02c823498bb0e5411583471723192c32a8b910d150d6e1c9835a882722e4017811506910d6e2f2822b1106153c2d0834b0826015c08a802e86af0d5c1ad81ad027126a633089a88e070c943814ba582ca09c2438c30f0d7e367c31584ab0c2a0b7c4384b9f861e1afc869437b86f63fea5cbc059081d17062f485c0971b16c42d68f428fdf0af43f74b59850a002a5a4c1b301ca41ea369c05d0da52cee3488fbd0d6e131a599c1af12f92c1624f912082231c1481a811095ff0b5c063443d8932102c21e4afd8ab206ac6be423981ee08e23dec4a103ea1ef257dc53919852b2e1cc8172958719543238374861717a435f830b0c550fe604b83f88ee314e43b84ac18bda1e92551c5eb19f52a560668c7c832f17b40cb4a338a5634fa4bcc6730d720e3485a49118d8234ea13dc1a918e902a613d80a88f7b16c43de808891e7069c4be48a580963fd2418c8a507d11f96113915c8e5f051419583488b3b039485f44b98a1620c2240cb0515ce140c59d43f58a7e3faa177c0c10186184205ec5e5017a025c1138e10817b12fc05e41db87721ac20bbc72f1f6902f629d85e5017a10b447840bd817a0fd43f240bd9526179444180bd0b3e161c51985e5017a167c2c38883152600bc08985e50b3e161c29d8b8b0b4e03dc0cf8511122102f654985e5110610a4519878d0bca02f42ce84290602191c32a800b12f212ec2618177018e076c1c4824705c705041ba41db8a9614441ea8ceb12a623cc25c8f64817b2a4c2f28883085200bc0bf8a930bca220c214802f02261684005829112f21974288878d0a9612040ed838902822a3c0b8844d04ae098405e82ee83b714ec1ea80490d52044c07b82e302e205bc12b8261033e076a171c25f04aa098c6f081db8a76068c25d862305c6076a549c5e5086234da4bcc53b0bca197435f8fe50d52167c24681e312f12a3e33a824b14e5296e2c3842b0b3d2446488816e947740140b54a3382fe00ba49fc665127d16d62da8658941b07a463949ff8a7a15da4f0c16102be09ba4eac6750b7d2726453800a923f038413747d3923e1f4a4dec4d109aa063a4d5d06316f126a619290188d372a842808a90879b0f3434d48a78d2a229a4d3c42b09a613da4cfc5e50b41267678690cf1db1266e0fe8290930f0c9c1a4498184f232d24bccd9b034625e407890c300ae0124207c40f005d23a64748a4f0a02296a474c4ff11d125f60758138919f233c45f4979805a00a4349818f208a030c816804892a725d45ae491f99be140c48f437986e205541bc493185c218521acc66d06b123ce47988e2898313045ae491f93c627a427f89f2849b19d41268658918312e4460491585a216ea47ec3b9138523ce4f08a47215e2b6a474c503149103ee1ba80fb0cb1233e4ab8279137923362d08655068d046608c802e919723ac27f88e491730ca4195802e849b0cbc46540bd817a18540618fcd0282093205ec0bd05c222e401748cb866200ba406c17b18850186030880c9183291c1e189e0917b2a2c2fd8a86917305041b7411b8a723e6c017811b09e5229e29a8d06904304841a7474387721d0a3e9cd0314051e0e3c18a9f155a13f45664783951e140427f8a948e8f3cc479083e11d851556031874689bb28ec1e189d489730ef41dc89d081eb14d471840f381e603d432c41e18cca15520edc1e103b50fe629d8c62869b14bc293424d87b20dba05fc3f909f602fc00585350d8207a425c8576817f002c25f834d10420fe427d80bf069a09340058535180a254c5de8283137a048c27c8421228624ca1a6c3f9017e0934005834d09f6402c69486750496048c6c6876a849b0fe426e824d0a2b14545bc44dd87f202fc602834d119622e44ce8b28869b0fe405f834d121a13ec4a9434d817e09346028981123d09361fc84fb12a602fe00584bf07f2002c12680bf069a242c4be84fb0a6a13721a6c3f909f6093405f834d1042002c3c1900b1b4a17542e889f08f0713ec29a87d309bb048c45384f8817f09341fc80bf0f06060426e9111126113762be88cf0cca22f446685d10a0215f488384dd1181233648a8dd5119922f688888bc919f444447f4783817e09341fc878311fa14044bc8da5222228ca3c1c7831173267428088b912f51e0e33287830fa6402a3c1c78311d1232e479850111cd14566fa8b26849b02fc28a824d1196238c49a87b9119d232e126891f1b4a28dc46589f293031e2c5bd85d315f123064e488c08a2b002c0c0851492fb17542e888ee923b3b1479183e11e6523ee107903a87f30fe448e88fb001614d4091896189f212340d1495380161ae488644b9830205e425c493f8cd62dd249bc0b7016a0f6a48fc9bf117e232c4be424d849a24ca48ec00b0a160fe2489c5c917752446131816c869b0c9c097834d001605e41a4817d12a61daa487c4cb16b5231e00586c103d2231a482c38f19cd23de16983da87f333ac1fc47fd947e0d1a38ec0d100e1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16d22d1ce19004605b61658e2f002612ac0b6454d835e06ac7098089829a385200ace1903ea3894044871f0e463f443a684a10b62111422180150a9a04f4715454d87e6384c0a98e2908b238b2157c2d5217d001e39190690e9a1b6421f800700e904f62548013027a3664714413d81c212a409e8e251cd2385403280131c5a11640638e611c3a03541578e5d05be0b6c7108e191c3606a41f085af21421c7c85987150e62076466185570c2e131a157ce2d1c4a38bc2d58e1d00ca038400980c70572153457f82570492386c1578e17052e23b22a6ce2d1c4a38bc2d584a11cd2385470e80d51c32396c3028269034e10660a88e12827b38b409e89dd1c2504f65ef840d1c46004c20a854d1c52117c03284b301c2031c15c84191cd2385409a816f04c609941cc8de50b46387454b83e11c42397409e8e2e8a9b12cc2b2854d0dea179c2968494827b39a470a81a704ba098c70c8e17027a4592396cd750f31004e3968e1d002639846bb472d802635dc71687670eaa18647178e870e5a386415e8e1f0e5a386406180c104c6385c0fa87b10b52184a743c72d1c320af40d280c3016a387c0a8813d1c251d9e30b87558e5a38640098d771c5a396c70b81f51cd238543b387310eba1d523b3c72d1c320af406190b30f6216a42d7844f1c49004e716801301a23a1a11fc625098d004e009872d1c32069411f8e250b5e117430282c90ea908fe3778e27047e38ac00980c31d1601cc3b34e8b81021cb470c90291afe1d560de8e208027027c11f8e2b0936389c0098463095b11fc7114013813e08fc715849f1c4a004c839423f8e5a38640d281c3038a384c3e08e20802741a483280af0e5a386425685a90f6208fc00981bb1c260d4c71081b70eaa3852256c09f0e5a38640d28e8b1c4212b471581c30f82384a745c1c51c5612b624d84ad1c4d3a2606a80d31c2a39a46bb472d9c3e09740de872d1d0f06cc70a4e85894212747128e838dde389a740c8051c391cb640280c11c3a35dc71083e1057e03446ed8e1705e60a5414b872d1c35201612c8e1e8ecf2f1471140058ece1ce400288049cff039c70e4c8583820512614c25d1c3d1b56231823d081a388a120c1ad00be0d4c36a909503ae42cc00982408dab00340078c28842f085c0708d76842f07dc10785b71c4a38b42d480c9006e11740388c850db6389c07386d51c3a0a5c10b847f1bc9085670f82551c2d04f6032871b0e3e429436a8fd1027a04e41a980031c3e388413181bd2056385c0638e1b05a6085470e4e7d9cb6385a00bc015002e04e481f87b08e971d243a58fd11aea04e400987b09cf70e840c881869cf301fc1629094828339dc0a0814d829a387a73bc1551c3d05b615e82c31c3a412c70d41418282050c73b80e102d939de0a1806706a238a46008bff13ba35dc0ba836306ca0d7470c8e771c4a30c437b4e77813e02bc24b845b094238bc06382db1c3607e4720823a9ce7387c1b18e189ce3104480e4e6f8b5e38b2735c013047539a60b18e1e9cc73874730c2651c3d0bd614b82f49cbf1bbc712456980fe15a23b2c23f0eca41a400088049cbb01940708bf49cb7098c70f4e41a0d241ca71dc56b0aa538e603b8d769ab7356c7094ddb84aa387a520ce1f02a205546bb845b1c5127760a88e1e84fb16c420384a1088908560fb8297042a432413e408b8116068a4edc5e9060e376a4e5c9cb13b60f0c52049cb877a0ee44e549cd93ba0ef41dc89cc9c6f182c1384d5d81a2074a556caad10e6042c4b54cdd9ae635642d88cd88267015c0994ccf999e16b42d78d5c999f33742d58cce9c6b014c6c74e33837a0eca0efc1df0aed38462c98ae291fb0ef447e47a78d6e1e9a705ca3f0695382600f8e05805a10d2628c30f04e105b60ba8c5102d9380e125826e9c030edc8314cb786fe0c9465b4dff860e18aa6fec5ef1f4d37ee2bf8df68be715fc2f98df784f2177a6fac20f055d21c62f288709be30fec0a5836e9bdf29f42d0482f8c9620ba6f2ce170b26388a6f0c24b0b7e19541b843018bd60c023fac24b060e1fd26eec5e91a69331601584d7198a149a2a4c1e302463f3a23bc4770a92149a02dc5ed0866016a6edc22305610c7e18f8103067d1d3e86d874e9bab148c7e2413b81d604ea6e9c6350679373e03a90bd0879370e0f4857695c311846a749b3a15a32a243ccae1021621e2456c65d0cb619844d9810b115936fe0d6897c944307bc5104db7804e149a262c4c51b6e402c262865d0cb6197c5958b6f09c6441a6dec69d0d4618aa6dbc65b0cbe14526dac8a902162cfa6d7c65b0cbe1e326c7c65d0cbe2702408c65d0cb6197c5a38b510ba62baa390c1e31b1d131632d865f0cc21c844cc8b2b0216226c32d88110cba2dbc27d86a50c7e18ec34e865f0f1a2be40f285c90ba615dc5ba8b7b037e131412486090b751c8632e865b0cbe1c84280878d15e2174425f8af68e43197432f8721164530fe32f8c3e845f17b4117915c9b57089c6d4c5ed0b41332e18e833e858f0b1c16182bb1dd900960168025003e332a179c2f304ed369e29f914a96d703ac0d38b6a9b43015c2784d9f8bea177a3f2c5ed0fc9366e2f585a69b2f14e427b4d8d86fa309a6c3c2db0b39290e164823e93bb290c1e189dc9afb032c0384d7b85b60a4a6bcc4a7089d34fe1c18d3b8496) (ReplayFast.packedGroup 6 0x1a4712806b17e9022600380171c320af474480151aee01dc04f8e2100d2389403580130946126c7178e2705c241ea03bc01100260222034c011002601dc0568069011305040a24077802a35dc0038e89002e386415e8e6f042e38b2034c007002e386415e80151aee3a240098e1300d216a403b8e2f1c5a12ac10b849f1c5638ec0114077800e005c70c82bd1d1212842584069800e005c70c82bd002a35dc744805d00d238bc2d884a1100e0012034ce13000e005c70c80151aee3a240098e2d0b5e117440387ef0ec238ac01180691c36390485040698fce361a00bc06905ae386c16f8e2f000e3a2400a8d771c5a18646ed8e1704fe005c2ec87311c4e40a423f8c791c4501a6034801320f6389c04480771c49022603480130d5501de034801300ee241c715407780d238b400380151aee004c06384ab1c5e16ac160854d0ec5005e15d82f4800f387471685b3000e004c2d685af1c5e389416a87e2800f00546bb800700ce01a403580171c32389422e8e1f04be385c0fa803700e21b6482b90690f6202bc2214007829a38bc00a8d77002602a409a8e190b7a022481e80c71c36001c169807f2142388485990690db201dc00a8d7708c6388c5f18e851afe38aa09ac14d1c5e00546bb8013202a0904712845d094a389c20581350e9a1b8c1298e17006e01d2120c2d10b6902a62d9814d1c5e00546bb80130596022481e80c71c36001c85090690db202a471284a1042d02a600a8d770daa02a2044c2cb002a35dc00980c5092e022410b87011c49085e22e86d6811300546bb8089002d053600980f6815338e400ace631cb602a4717806501c2004c00a84a7018e385c3b38e2d0c320ae47448e691c2a16b40fa87b1178242cc14b87311c361d7416c8e20815301940708013002a129c0638e8905ca39a470a82df05b60b8470c8e1b1c420f8472d8e1704d211a413a80a906a6106209ec13d030d00560708e691c2a01940098e25029a005471784ab018e0b7c16d82e11c32386c71090a121661cc43da8e7c802b396c70b8c29002905360708e2d00ca004c2d785ab1c3238bc16f90be827b0e841e2409f9c2606b46ad409d8a66131a044c0d10111005e7098e891c3a004c03680070e02389422e809f0136027409e8e2b087601a470c85af002e1d2c21f413d9c263a2470e801300da001c3808e2508ba027c0a6813d088601a42d78e18829b11743a4874d1fa21b8c1f9800300e9001e6bb8e891c3a027c16a82d1059e38bc70c8e1b0b5a42840a68e2508ba001a0a6cd7701a238540a68e131d1238741688e1905a638841a982d51c5e16b41678e1b214241a436c871f1fa2026c09b800300ea118c5ed8e22827b004c0648e891c3a0abc7178701018e389425281350816389a09ac45d201903fe0d5905a81ef039c15740a58f823862011c4970026154c09a8c708023004c01180f71c26181471280110942127c24c8e2f1c56389c2918faf0aa2385406b82df05aa0b8470c8e1d1c4204f40528d76802303dc70980ff01d2008c00982171c5609040088e2f088a12dc06380e50c9e38541f78e1c8023181471285551c3216c410b8e2b048211f407b8e1301fe008c00881a719063852120c5551c32181471280f71c2603fc30a85a31c5e16c41208e2105b2386c85087230e9a417413e84ac8c2b03142aa8e19042e38ac3028e2501ee384c074809b1d1238743aa82d5059e04dc7178e1b0e1616c439645a38aaa386407b8e1301fe03a417082db1c42386c0d6835321e515562aa82d11c3a3a2407b8e1305ba38840d682d71c3601fc30a44af895e37522aac2171c5611f407b8e130046004c64184a91c2a031c0d380e11aee181471280f71c2603fc07490250aaa020422b84ad895a389a23ec02300260324483421788fa386410b8e891d01085e2d1821706a2323470d807f01ee384c0d7861581fe03a4812421788fa38642d182dd01ee384c0d780ff01d2085c0eb831180fe386c1d78a44842f18147128311042d168e23e8e190c0a389401180130c2a168c0648e891c3a0abc16882179c5e085c3cc45a39c4203a407b8e130c2a271c83b847d1c3206bc02f80ff03ae39e470d82d7088a168a30ac47d1c3203dc70981af0c0a389407f8351100a387470f8e8904ba09543ad8d771c2e00dc03886e30c2a1b4c3a685a9229d1d6e12e8e2d08ba35da23ec75b1c2a11f470e86051c4a2bfc71785b101ee384c07f8e1f17be03444ee4bdf835e00423adcaff1c5e11f470e875b05a61ab4710475b8c0a389457f8e2f0b6203dc70981af01fe008c5a48e270e961d6a57fc47d1c3a03dc70981af01fe03a416a8311204a1116015802900fe020470d84451c4d27761328d76896316c4008447d9d1203dc70981af0c0a389407f8e6f002111162588293030a11f2008cc8b002211123ccc6051c4a03dc70980e90046004c06480c7095212947158c811c4d1d9e6148e188eab03dc70980230026302c0738e21202a0d4c70c461581fe1bb470d807f0da51816253802b089116d600987008b67201470c45a38d5a38ba11dc35304750c460118013019242fa10bc5ab1c5908560728e1481ff168c07f8e2f05823a0207fc4ab0b460ae401180290026031c07f82931c360aec70e8311042e0852188c3110c1d03fe15c80230b4600ac00e8c0117fe0cd407f86150b66)) (q (ReplayFast.packedGroup 6 0x13ca31ec5eb0c791d9e7b78f630bb23c6a3b2ca8d0ba62962141c7e917660a0c5de47638cbe1e346b447618a221e347a6475d8d3a100a3adc2971c791d5e2f5915c89433e6c27b441b80c61284848427d883609f23aaca450565136626c84d7005d106e20d89a88e6306dc0f8447387220fea1a9c35307460afc23987308e9702e405a85528e5b02d406184c68e47197c609454d804e153238fcf55171a3bea0dac1b502891c6e01a80d120f11c2e07384c68df7192c32a85ba8daf025c2f78b8a8dab19ac10246d3810637d2366c4ab098d1aae11383071b26193e24682b68c4f00147a64615843208940174605974623545d342c99346212c0e78962858b0b241628ee88b6b0ee486440f981f23212104c6550c96194432b8209148a35ec2dd45b3822e049c017430d8a560c32007c0e5001d168e23c8cc4817f163c05f423f81ce08fa16bc6c105ad0d76360835c81931afc064400781ce001a2b4c537166d11de29484768aab00cc6be454d8a563342057c19d015d14960dd902089731914326856f0b7e12d43498fdd1a0e0122032c065114903ee19880fa8963142c48844af8a4a1e02256c40d082e13da24ece3704dd11f602a8ff488e741dc8598e6b1895021614c808488d306f481544458a463f22221c6490f9510ee2e38b1288730b9431044198bd230fa1f6c00b078b17bc48d427b84f60c2a1c3c65d213d0e060fe8d7a849f093c106437f8d721a2a1b2c38719e90d8e3608fcb19e90d862c28aa286bb14d46e1434b8bee186a189c67106250c46287839f0d210c36519847f19a10bd62f7911285b7197489e400f8956003a16cc50f0f4d0b5e29884b8813f197c04f42cb885a1dda157c2410dda0eca145c0591c0a08d2140c281177617ec5de42818bea17dc5dc427f80fa01740659156847f12ac11f427d86fe104c0928ffa84f712ac4268ce701ca003a13bc6c120fd09d629b84f084830b74128423b837a0f6a10bc381184d02ae0fc80aa83d70d1c325868c835b07ac0d642158ab20f92101cdd30b2d07d621184ea835b0c342014187834e07520bac6b71bfd05b60c3818d037e149a0a6c083053226720a0cc31089104f6014802d060210d209bc05717f104d61c98531025213cc32b84d309aa382a06cc9b512620eca064c5e9106502ce0788188815f03c40d9818881530e047fd40a58e86275a002c0050df602942ea85cf1759029637d8bb50b1e1bec48940a18bce1af47d0409f8d7a3582045cdd7170d02262698a8e80ef0c941bf81250695012e02a804b02e101a61118d8c80c31a7c1fe403189f62bea011c42108ce0fe200bc2b7084223ea00ac5ef0015004e350869f092a004606d8098801f0b84826400d86a61d5c81f8a42800f0b543128314800b1b3469486e1163900060038e19001a000400280110026005c70e82bb057e386c7108203075e413c145818f0a5e022a003c001000a02cc0b64001800a039400080071c4e008c72f4007800e384c00a849b001d008e0038e13000a005424f80e5001f008c715400180ee0002006c0e50009000600680011c320c4400b8e1d000e384c00280c9002a35dc02e90230062000c01c803703ae388c70b83510111000600680071c2600546bb800f07be000436f80690e2a38540d381991ab9000600280c9002a35dc83c807700020182034c3ed1c3d003e00680071c260014007806900c101de00280071c2601a60d3821480c3005c70e80071c2600540308d76801f001c7098005019200546bb807f0142386c31390f8801b001c7098005019200546bb8e21035a02947408005019200546bb80071c2638840d680a500d2001c7098e21035a00546bb805d000a032400687390db2003c7118077006200dc70b808983f6001405b80b3002a35dc00882510b5200bc207840d1c4e38943b18e2c80ef001c7098e21035a00546bb805d000a03240069022801f00546bb803900ed003671080071c260004007800d1c2e01dc36c90690476376c70c4077800a032400a90791aed00360028215002a35dc00680071c260014064843904ed01a60348e2080d7159c2574069800a39fc034800d06a2001c70981ad000a00546bb80110026039470a83e1026e2b4c385819101b204f2034c351000e384c0d68005019200546bb805d0e721c3c0038e13035a001406480151aee0174008801301ca039c70a8e1d07c209ec73d8d5c800f004400981451ce6001c7128e6f002e387415e80151aee001c7128011002605140a080050192290436b401781ce0012003ce770022004c0a2814106a2001406480b9002a35dc6008bff01ca039c70a81751c3a0d8c1b0836506ba386471085e1057a06a42d48764800b01dc0348e2500d6001c00b8e19057a00546bb8e8900ba004c25380051c5a031c16d8e1b00fe022484a8569205216a463c844b1c45022600280691c4a01ac2538013018e0b8404f400580d2389405480891c4e38bc0348e25094e004c0358005013e40ac70d85d9002e38640fc8077000e0af400890a10e3642943a88281074211cc289818e800b02247138081000a01a471280a98b5235e2002c077000e005c70c82bd002a35dc744805d0009027e71084a7002606c40d48e2b1c763852044c0691cbd01de0348e2500ee38bc24e8e8280ef02247158007002e386415e8e89002a35dc03b809f1c42) (ReplayFast.packedGroup 6 0x33ac27d8b970cf21a9c1b1887f06ba33ba43fca7d10fd0d8e051836290ff22bc210850114f204044bd887f119525ee2468a0c90ff19e4240800b130223a21b1c67907320d8a353cceb0a0219ec63c8b97014619e4353899519de25ec36081ef073235346af46a78a021a9c107887990c61f0c42946a78a0213fc27d88af22ba108434f86a714f22e8443c888110fe07bc4ff8b9c98c331844574c7999d619e4638c4bf0f1931862108d64972f028c33c8c610ba217542eb8a2b172e3e72630c0a319d61a6c5cbc5d50a022c8a34dc6790f1a288434d84fb172e2792328c661003619440504c4b8cc2088c4d4839313b608241a34a7fa15e29fa5cbc3bd172d30fe36585ba9853056c0b083fe94af2a142e78a5691df173c2e588ee982710a41e44c0b80a201540d149778b0a25da1afc27106be09aa180c5eb060126de605897b0b9e26da478c5390bd623c2605c5cb132516261da8d5e8147162405185cb0bae2bca600c535221d162605185891802173c57b4c018b122dca5ffc4d90a4d028e2c480a30cea092c54d912718c20bbc25a80c705aa19d412591270b0a0e24171826917d210341e44bf5865a2cb25f4c22d043a00ba4b0d15d110608b401746cd98c21b3223ec01d0866258452d865d0b3e194c326864708f9162625f85888eef19d43bb8585049625de2148a7290cf2c0c43e8ae510ce25da5efc5011a2d277e0de89de92c3169c2d0843315f50c062d384290601162605186790bca3504261ca5b085a18f42cf85890b6507c626184bb018d030e05c80c303e1048e298812303ca142c4b049b58d2a26d2333c57f06360a963338c1d0c720cfc27d84c90549028e05185cf17be2bc2051cbdf01462da25efc0a30b8e17545794bc18a521aa25ccc3c717312eee35f80610c55014e02981a2957f149c352865894b3059c0a7837487a30a1c1584131879e0f44063411d82620472528c537149e13cc27884270b65293e29b84d3138e16cc21784f8949b06fc2a949639b4213ca27bc6a70d4218aa23ec47d09ed256602c8d808f6325644b140a399d61ec433d824b0cea028c1da86b10be216ec2de858b0ded28e67f788768c13140c2ea8b5e81470e241258675124a37841b786fb096a050c30480c7014601ec701418d81e20632198c0e70629047608e802e85c70cc417148b5878e0e0c45a494b9fde2a5a469c243043609b203bc22900ed0d761cc835c8fc30e6442544b1873212c22e8c7e12132174457848758ba2402a42fc3c307e919fe16b8af88cd3179c68842d78cfe217c4f2887505ae432c5288a4f00ca252c6d288d3019229345c3866904090b5e42f89e510ea292c1e18669157e0b5a43ac9e50cfe217c52c887510ee432c52488e903de1fac482894a90eb3e744f2485f94b219fc47e887517762f048658a3910be3fbc5274bc1977619a447e8f9d09f6432c29886bd14722c3e58783e4977723f44e1885313a62eec7f789e8977733ac27d86650d7a14c44328b0f838e2c3a43ac67f19d627945dd878c909f213c43a4bbb91fa1a6c27d8b9787ca071c35e83e31ffa0b9429e8e0f0aee17c4353862a94b32964461867e94b323f44f28b9714b219a47ce84fb0246346c5d3c6b315db2bb429f8aee972f279452c878d1f39296633f88fd14b22792587cabf0aed296629a86bd1f3a13ec0f2909d0aed1f863f089ea90971b0485847e19096402a33fc67f163a27cc52c83c30cda357c58d467f8cfe1f8433285d1172e0f0c5878d5f05050d8e27d87d306bb07a41b1835c972f212c4f5452583ca14940b748fd91fa274c47e83c314712e364bb8da511d92e2e1cc827a970f0ed45cf44198832002a09ac50b0269019609480648cff337c33f4b4985f20c1406348fba0760a0a2e8c5d115ed1f8647d8a588113194c04446e796021b9c84444a18fc2128259bc7e117d120963f0882489b31f8426c427d8fc209f223ec7e108f918563f086148b671f842d9400f8fc2003a234c7e108d10d8e3f0836284f71f8413d40a38fc2028a09ac7e1026904f63f0813c8d971f843654b118fc241ea584c7e11ce12bfe3f08b9681ef1f8407b424d8fc2093257dc7e119ad16763f0859c86b71f841ad44138fc2104a207c7e1081d046e3f0811a91731f8445c40d78fc2035a51fc7e1147d0cd63f0833486031f841804ad38fc2440a551c7e12079290e3f0902a89631f842584a418fc2320a519c7e117e927763f08c0a818f1f84063402f8fc200ba4e3c7e11f3526d633080a093530c9c1c98f9487cf1f041f38fce934723244f249318fc23f3c5a483f8923717bc62a41418cc20c940a048e991d22962489cb11160124461398cb4920f084c10148fb94a2174452b48a58bde025c15a484d876e0e9a425c9f10ba227ca0bac5e902e920164f2896f10ee1fac56f4801822a1ff63f087fc84eb109c13a41198fc204ac08c47ef880e10923f4c3910d82429a13bc5eb0a6609da3f3c6c121451dae32b876a8fc714ac68c47cb9ede3c0c2d78f608f83025c2f782b68f6b17b407a409b813601c23c0c121130d04be0978d970cae0d22033c4d11f3d01961cc865f1ae2329c3c086570ca2192c19584fb0a161ed451f806500ce2004669816a8f6b35c432b85688f631ec42e885d715e11ec65b685d515ed1e6658485d3175106b61cc81ac8f0304a46b886570a6e))) (q (q (ReplayFast.packedGroup 6 0x11d62498c72823b047451f834e86b70e4c45c835a887711d461c43b78062402a1aec39903c628ea1adc41300521ff219acb4d11fe42bc530430b872620044c341c1872607bc3f487b703822b2a16bc229024a329a152c421174108ee08087e2845f1e6c5af421994ba27ec5a188f9103e2a9a103cb570a7e2d8209ac30f04e209bc30582df05ba2eea08cc1350452086c08c4135868e0d3c09588b88233046445c834881b308ec048c3270de232b41d940318062172c04880d915ed00c6048803115e5024606c8031012219e400285d70146173c517822b1b3610b42ae8b4a81b3024406c813500620244051867905ae10ec579857f0bf6419c10385de842b276c11183070dda0e4c13441358122086406cc22b133e19541ad409186ba00c4117809106ba25ba048c35d0122197c01880a30cf20c2c29c813501b202f416b843b0b820cd418c82150afe0a9219ac0a313d6171c4f6413586ba028c1858091026a14e432f85e5139200c41db89ef13da199c4e1413581220c2c29c835d0062028c21d81350b8e27ac18c866f09922152185c33506760cd41ae80910062028c25f830b08fa171c5c5887a88fb2e2c10a443b806210ec586421596062a6410a8cea876f215432987c3041e267a19ac335076e171c1ae8091014619e416b89eb097e245c43d43b7814600c41ae833502690d762e785d700620d745b94363885a23c21aec219066b17942618090843300c42ea85cf16d1024601880a30cf2024419a82190ba226dc1b184d5044e0d7426f87c105ca0c0c1db85cb16322a7458a8e0e876f00c41b1836915310d7601887eb06c5086619a8091006219e410c80d906ba2b942e380bd15c503662f48031014619e435e80bd05ae229c18386430c5612f406c435d8cf202f401880a30cf219941ae85c713d6244c7ce435d9a1a2c0a10cc091066a00c410c8ae50b8e0cec5714219897e086219dc5e90d55086604885e9066a00c443385c7060e086437343358062175c2e78b73012200c433c835d066a0cea1aec5e90b9e17541db835d0d562d021dbc5e90b9e175435589ac86bb17a435585010b9e175452a88aa8677173c2ea8b41060e089c3e04335817a140440242198f4a089c3274091812200c410c822f95e6172c57b4219812233ac051869a826b27b45c68b0a812300c42eb85cf012214042818b4b097e2ce2048c5cf0062028c3d080310122175c05185cf1f3a28ba048c5cf0baa08bc34a80310146024435e81350a6a0e1c10c40918b9e08bc01880a301223e744fe40919f3a002c048422f866a08bc23e896f09f600c419d836309020c6426a896709be0d7427f85cb11de2c641db8a9c89ff2c4c47683b71531137e43e85cb11010cee33d80a30cf20b5c05e833b11ca29244f190af15cd0cee43c820f1b26267c210857914f2137c19d863888fb08bc23e448194ae172c5294363814627b42e589f0845f0cd401885d70b9e08bc28084bf169504d60188f9d0b9e028c09a43358062028c33c833505ae14c44658cef0fa623a42408363076e1e0c46184d5160e13fc2e58b02876f0c64700436384f219e467780a30fa60c64427886720c6259c2e5857f076e2ba42ef83630f0514c619a847d9f3a11f226acae50b962ba223ec031014630744f643638be231f219ac0310b9e2f7c117c5cf0062028c11787a10b9e175c01880a31f3a27f45178f991aca083c2108d92845f173c2ea80a304333e74513413593fa024652a885a806300c409a80a30c1219e41178c4b0ba100c63048363026a0cd426a847d0a7200c41078219044a271c051809110aa25ba048c9eb131224e2018c60906c604d419a84d508fa028c33c85d1060e17a415882b7050e02444e38cdf00621a0223ec5390bda065c23e8a5b18c91356304867901460d8c19a8539026a0b5c2c285ed032e11f46d48a5b041e046c27d8f9d09a90cd609a87e50669135649c90c113850cd605183630c1204d418585310cf20b5c7ce84fb066a195c26a84d1149e0a1c3d8ce3303110cd629b84f109e6258c21385b3066a0a1c1d98e3307b626e406284488a63182405186790ba20d8c48b82d6861719e42e885e905ae1a5404f885313d20c2c4e981cf0abe14f429f854d13cd0c2e064830b13ce17c46d3430d841e0c3209ac3630c12028c33c8135135e174209ac363135e04d2186c7c312dd04d61868363026a21fc304830d19d613ec33d86bd06c614c405189e50f62213454b47b181460d8c304830d0d7a21fc67584fb0cf62794298884d0f6121fe510830d8c12028c33c82d706c6002c675830d10fe21ec7f688d890f72a5c1de887a91b318243d888d9042b44bc1de821491b323ac6d289728f6323646d287b090f721ec4a58b0090ff028c7c9430d86c6182467584fb173e0ed47fe853d061a2bb2391c5ef0e45182630483630baa175c4d78b6c8c1318244d78362909b0ef45874609900a12fc30448059f3a17540518a0886c72e5c3f2884d06c621fc05189e312da29f4402487f98f20d8c2eb8b2886c70d8c426cb97045620163ab8b968d4f08ac3ab436390fe25bc3538b9706c621fc40280a3109a279418c87c3067e083c08088af03ca1234639484d8cf21f4c3c1800b109a23a2353c87f01461a9c4a148058146201243fc87f014631e42eb8501128d21fe28086a7972e3e641078c6086c7) (ReplayFast.packedGroup 6 0x104c08e822b03be0d6a08ec1111f8e003c1db811111820c8408e83b7118219fc10c820f16f242346e085d3066908661a7834702020c5c1d3842309d218cc2ca82830eca418c0b841ef91f6166a08ec50b0239077626e83b9077a271208ec12906f50446007811d022231740ee83771ff2179c27d86450c96198c3388d351aa60d1c2968101041e07bc10c906b16a907be0f788fd174d07be1b582d283bb003c0888c5d05a21c240f789cb066204740888c5d03de06b400789cb08260b44384856f07aa120410d899b0282077410c84fd1ed2156c29f808a83df0444209800f05a21c241fa88fd01be120410781ef207640bc210846700263ef21fac413001e044462e82d10e121204107821b02820fd2209c22920a10cc6585906716190b4608e811118ba104c0d6800f05a215bc27d83d50662086c114899b02820774117855a88270474088800f05a215bc62e83d50662083c10d82290282152c1fa88fd15da037c7b643f58fbe273423d433182220474168834f068e057c194848285a33174338839705a2086c11484130282162c198801313821b346e643318b163f7421d42d1801e0d3c0af827104da0b4419842d38fbe0fd416984230b31120e138850104d912061a3864b0d1d11ee1ee862d08f50c865408a2d17660c842404111890608a4115821b041e003c08e867f076e230408881418992104a088c1110282370459f8a03166a217c5314483868e0c5c00783b71182120a24bd0af1765120e53689ab12191206540906312510e9e1d38900823b04a4636834904360cac261811c88f71acc1ee857b040d0fd6319857b09ce0b4a1eec597051e1acc7f5866b14150f362e88a9f077a27ca1d3cb4f20c6298a1c8c69317810e3e46082811e690dee3b5834886d727347e189cd0b92272a05ac0c1016a0c521a2c51d09cd0c8e5be869904dd0bde264802e85af0a047a9428f851e07e2169c53116720fd4597428f851e081c2e2879a851f081c2e28b5e84ef24d45de8a8d215e28da120c4df163a218458b41ef9626218458c41ad835a249a0eeca1f14ee2e6c78e8918835b28ac53f8bb082e324a42e9893482832a048658a2c82230e9c51a406581d604444be400f8282171c1c78141001e01943f3826110410196007806502420e3c0a0800f06f60d3c1a482610656078c1fd8c8502dd050600781710d7605020b8c171001e0194360814080cb0194288417182e2003a0bbc28f0419023637784a7092a0234263417182421c820a0c1e3024209da007c065001d037e58a8954815f14dc24a409d813a16b42d78f44813b3bcc2d58efc801f02741c880af05a60e4435f826108060ff40078668815f0e4404e8c51013a05c408a83910d7e01541a2901114422e7c482830f035a086c0ee815b04de0f3462f878d015e09041b580df02821204018817715f102be5cf8391061e09bc16e890503ba086c35f81ad00aa045451f80c70c0e02bc27b847a82e30e4435f83490c96183413b81dd03de14440b84277872209dc1ff42d3869e055c67341719ff605c20e0c0d305ee0c8c83c409d8a3e07041c885c7013a14544258261068e0d3c195815f1e9a0c04141409d8a3e171c1c881c10b82144416b84971fb60d3c0ab835b07ba233434f83ff08060b4c12d809d09063d345de8b1b0b9a2ee21eec3910382147c2e085c70a220f7224bc1c10a3e171c24b8b788b8f0e4438390b702be355a28fc1c10a3e168e1db8b788a3f0e3c0e086bb216e438c89f8c5d0c960d1c10d824105ca2bd42d18b7687bb0a0c7a641718e5e05c21d3c3a71515037e1c78f4c813b0e4424b834f184e1bc40ab80df02be00c433c82fd1e9a1e3436087e9013a0f7224bc391006219e4130884b0ec1077e2f584291a4107061db81c0813b171c0e2809d03bd120e37d882f088e1842239c6751249037e05b80b501be0f742394141864a19840a08c311f9909de1a480f902d50906137824107f9076606881d883f325945b241eb8caa107a0e0c1f903822be43f4839110960b4c84381c103d6120c2fa8d3104ed120e5958dbb16dd0f2e0028f54858709e448041eb96f607061c8884b0d8225e428781eb04c207020fcc39103f22dec288878d0d9a17d47a741f987221c1c35d8dd1107a15bc35d83910b961a547f886f1022a056c0af81491852100c1e582e51506094c64681890906147c37c8f551d3e3bf478a8ec71bd639540d381f9058609fc0198c2f092e113c7a2451f8c42174c2e68c5d16d1120e57b8c5d0ade173c28f848318a9173e3ca8b6d0b922dca2e5c6bb0722172c325834902b630a420185c70e15172e35d83910d15171e0628ad48b832c9c3f98b628b4718842e985cd175515e621185698eb216521cbc671072d0b6e349852f05b50936365824c8abb144477b454f878621821e8c02d060e18542f483d08a6b20a464f8786887310e43e0453193f227f436a89f68a072ec440c8baa8a030b4412844ff8bca153a185c3270615137e33c85d088331a5420c44d586fa234a104c643041102160658084899314b42d143678b0e304a07cc36701f1130e2698568829b0b940a6413d803e04f2179c0d305e5121e35e8486813f17a404f42b5883e19242df4293856e0a4c15a44bd914a1f04149c2f9052511ee26c847b1482149a240c661026e25145fc4335866a280223ec14704cd)) (q (ReplayFast.packedGroup 6 0x44213ac2350d9600b4547426787a200ba127c011015d090e28687088457441c2cd90fd132a084c49542298a1a1eca104c2130411088602a8234804b0a1c012421ba11a265210bc2b1148a099a106cde90116394a104d10b0b2d07e680483fe83eb0bbc07b41779ebe16c478041738af634920a1c30f1a7d037e2c680de82430e7c090414189a609d2096c693157d04ae32d87628253103c5ff41258f1a14440924053823e014a092c3891e9904660629002822b17ec6fd40df865e093a054c65d0b4219343544091870a37c2045c74f17ad006e0df80c6801f198400d800f0d2a0c9c0fa837d0cea092c33e8ffb1b1a03bc10d8b090ffa09f4618817280ef14ec36b40498ba615e2007c01b001e0e4c024406985c630fa024c1f5064a19d4125867d08e601dc171814307b21b2c17085ba8037006c1ca8c5d009207d438188c90ce6441410b81010256083c10d832102321a3c2b784fb028201a415a84e70996243c59e808a80d3152c7aa828f1ea5012600d839518ba19840fa8069064a19cc024812900ee04546e8868f0d2e057c09b84d501bd012600d80a903e9006e02481f500d2006c4da800b03ea0df40248069003626d46c6822904363fec19381f9018214b426c80f10ffa11e413b401b80920c9c00d822103ea32dc0348d8d041e0df47fd8101001e0244092812c812301240fa8d8d043601a419380c101220f3c06b4091809207d41be8ffb00d2363410d8091181e091c1b78147064504965b7889b0fae2ea46358ba280930124092414189b211e41944125858608ac0fa837d04420a0c0808125043608a425f878d02820b42092c28302020b0c11581f500d20c941be8221097e1e3408a812505a20bdc12182090c8e0834169817685a30d14595422b8442003c0fa806904560b42169d02705a508ae107822b050204b4195893f03b50cc66c8849486572a1c5408c6b1519037e06f801280930e4c6028048864319cc1bf430b95921ac217fc25706dd0b4e0a3836e85a30e4c6c68048858704a4141c3931ff60122096cadd15a204b456b42779886149a0bbc2ff02ed0826192837521da0822111c4bf0a2108261928371001e33fc37890d5041108860fa82158146402a104c47d06e907e605980c181820a3471941f587260122096cadb025a238a0f6ccad076638cc1ed41eb818a09420d6c0e7186a1e3c18a412f876e2302090c50d06ed037e6c8802e8187030c6f340d9929e1252024c0d90092194406f83271f56036206fc0d90232037c02480d90cc204bc35c81ad09ae0e440f681210692192c23c868d069a07ac2b384748243048406c41ed83ea2fc41a641ad825e012406c81210a1e1492097c0df0ade003c1db83d5071d037e06c878101b23eac02480d90cae0cac090882103ca40140b5816f04ae1bec41781f505de063c2b2834c809303643c08048811b03141d5404981b2046404680491f2a276c10482148093003c06c808d03da02f433f8049076e23041ea80df084210341418221025e22f487f81ac825f3dbc2e481ad150d037e0168291001e0edc1ea812f09fe07b433f88c104421e342888f5701be3c620d6c92f177242bc51840df88460b0a046c02d0092003c06c808d04460d9c0fc842104ee0c840d680df05a6174c2e48bb7125a2a148578a2e84ef27344e582770b9223f20fcc04901b200b41118367011a003c185833503f206b616881ac83f3003c06c83d5061602341b383310a9607e47b58f590b2616441ee41f983f22184103433586ce0f547b78331051e152c7b6433188f2135c194c80d06990c861ea8f348617003c05242d38b36083c41042c3969e0b0c53142d18bea2b3c2818a28856b36e46e54223844612f213bc9cb21fa2732046c0490d4e036400783b707aa023433f88c1050607d420683f9025e1e3428882770442174c7b342838d123eaa046c58b0a7637341cb840d0d3e0232120c5ad0b563bfa0f5c65703d50636349912c8093003c1ea80d9031a07d402482410d9907d620a8118831b003c1ea80d903ea01240c682418bce188c8ad4221950228b424b8928843313ac27084e4831b03640c6856f0ce215bc08c84ab0b1630e20c6c00f07aa07d402480d90a761b0c8ad856f031a124c7d581210cae192c32a832b21720d3425b8c38831b03647d586570caa06320fac0d9023211e4015853b0242121485c41ed9ff2192c7d641df816e02e4309418d883e04620b9c58b0569044616a8314814b02941e187431479036600786610826044434a832713523fa41858221130e00ac080824102e6103420b8c310026198c0ef8533136a0edc06c80b701820624293853d0aca07b46bc8397031a145435785f516f506367a78f4d050604740c685f5163906362fa81f5176905ce1208111061600ac193800f03be14cc4da82d10312051426b852708ee08640b980c703da1a4400783b704420c2c19386950cc20b4c33b818d000a0a042088f891f1e114c7be42d3849216f20f6c7d5166e0eca0b9c07b03da05ca10cc1df0a660904088830b00560b440c484d71b45077e1208111061626a400782190056062429684d70a4e077c2a942d1822226a4007821884830444185802b1352003c23c81890433030406c41df818a03620c6c3cd04810446209811121c23e541948141031904762fa8b508223047425f8110823b) (q (ReplayFast.packedGroup 6 0x1c540ea8afd03523be477784a908d2277477480851dd5000e0a38e95032204cc2ab80ef02ae3acc0c38711215a1c4c83b81a70272000c043403f826600fc077c0cd072900fe099803f1dee03e474a815f0322155c6e285731d6603bc0c340f9807e0522077c0730e2500fe1c98e95032203bc7798453007e06840a38dc481df067475983931d2a03bc01f81910266155c1b28cc71992021c375871503aa06ac0d48ef91dde12cc80280f906da04c408f85e118621484126439583ca3aca1c9c03f03220e4c37580868727064409985570e2a061c0ce8eb2834315540658c1e8293052477b4141834238fa099c14102be37140998ef104f70dac0084073a05201cc77d4141828209ec3c68ef684f70d941c98ef90cf23bdc0998ef1072a3acc3d3827a872b055c6e2839188c2004213dc1331de2156413d8ef30dde3bd4204849b0dea371401c846101a201c457686d90a261cdc237413382663bcc1c8837f86fe3bda1c9c7a71f710e460af8dc502663bcc1c7cefb070b1174008413380ae05046638cc913820e14099844b0b0a03cc338878d0ab904ce0078132870b044c0a08057138210342f5896108990e060df8c4286f70a7404541418282056c1bd8eb28283050437b8ef71de60dfe008837d88b23bea1bdc4db02be13bc6e28ef106d6034401c80710db61c5c3f784251de6101437b4379834e054c74a43759b8a3bcc1b8c45d1df50dae2318efa86cb0384073826e8653316462b86a8804715f4011406187060182168c65d05a105fe0bf802e83eb07d43e0838121f5024e049843109290c361b38be906010a4e18680970bda089c0cb832902fa0a4a186c4290b0e32fa185c3e507c6071c1728fcf14f61f02184d0c1041e0f8c5e882e504e617e2175c2eb1c9e3f3a171c28505650b6e2b78f14851f1df42ef428390ba042c501427b88a62c143a487190a0d09de21b827704b6098404e8edf1df61ef47aa42779bd616ac6f44275876e28da116c5130a9504fe3c685110c4d043614788be80230dc413b8a91021a2bc409f8871041e0dac09f827715220c3c0868af104ea09ec438822d002231f44738b99070623247d28af90146436213dc13f021a0cec578427584ee2a4409f810d15e202f413d810d15e204fc2f2865d04ea2bcc4738af5139215fc2fd8308827f0a0c171813f05b50c266fb8a4a85b709dc54888e70d7604345788af513022874525413f85c60a0c13a8af315ee17dc13b8a91021a2bc416d87b50d2a04fc2b78a4b06ca34b41e189e485b709dc54882e30d760434578828305b609d45798af715da44ea171caf705c62be2141c28315be09d45798af7061237cc57c430984ee082c548428390ee2bdc0858277152209d4579909713ca37cc89f8af884ef09d4579827705050b8e13a8df315e50a0e1418af504ea107457942838506292c13a8ac904e61ac41da83bd1faa2792141c27515920ee4358827515e609de2fd8af4821b09dc525909304ea2bcc5648277149604341718af70506239a171c3b909150a0e13a8af3021a0fdc57c88c902ea36b44f2410d84ea2b245798a91021a09d45648af30d760a0c57b85f718d6084c1cd88e71bbe328a13dc39b04f50a0e13a839b119204d213bc28311ce084c13b836a826b04d4383816510a10a0e1418a9115ea0edc57c8309076a09d457985fb06150a0e57a827515e617ec56482831c1a2792141c27517ea2bca13bc27515e60edc57c88c918d62bda086c10d15f109d61868275107a2a4213ac30d05c609d414189e507160c8413b42839b5a0a0a1b8c00f12dd0c3618682e315ee2bc48888af885c70b8c14185f1107a2a4470789a284eb0c3457888e7001e25bc109836b11ce003c4b7830d15e2084c33a824b04ea2a4410a8af911920e2c57b82ed2182292c54487a884eb0c345788383107a09d443a8af8861b003c4b7830d0cea161432e82830eee092c54784b913aa25dc61888af065a083c8608a4a853f3f6414f430d93ca0c342c285a1076e2be43388808861b003c186436b8f862792141c28305c70edc57c428395ea20f4548836b15ee17d4141820f05c61ee44f242e38ce21ecc1c5824b04da16ec0a98ac2850720f45488671001e25bc3e189e51ba21ecc1c5824b0d421ae477085bb0df60de41718aef05060ed451c436b8ce217f2121c39f048508c6118821f005d0d6e0318081093242521a7c3b712a50d360fe800f04690d261cc8fba868f14343b886490d1d0d161d6833685af15bc2a5895305ad08861108270803b00a400e8234866b3bcc24f8ef8865f338c86a82b281bf0a1c06f432b89e210ac2d94329832e00bc118830080b7194c02d89c6864b1a4c296891a84ef19cc2f78dd104961a841718276864717944418a9306ce00ba17ec88506ce16cc31e40fb8b0a0d9c54740618b0a2a6c12589d5096a018417e861080c3092c2c286750cba2a6c25c80fb13aa12d469d8be9081a167c683806085ef17341a542ef8ce61a2c34f910122ba1a5c2c2865b0496449c07d840d17d10b4e11a8c630f590b4629d8450858709cc4ad428f9202042c4234023a20e008c2ee419f833e0aca13ac30f001e19d413d824b0286380c171807904e90a0e33a86550d962964605427784ee089430a86cb0b7e111c13e808f098d09f63778bdb092909de134826d00f208fc61f41df83be) (ReplayFast.packedGroup 6 0x2b2023c0031cda331c664804703763a540758d511c7e123c02780d518363baa027c0031cda03ac00d80651dea001c24d81ab01024092023c01b00123bc40328ef5000e126c0d58081008e013c033806b00ae371402e80732129015e02b8e3f0c2e00ec00d80651dea001c24d81ab0102054c86281f11d2a0a5417c805f0e663baa035c0d503960734775830f1549019e0238009009e221c03380d503a23bac187886a80cf002401d814f0036019477a8ef10812000c7368043000e126c0d58081212a439437f8751021e03a40c4851308dd015e01d801b00ca3bd4003849b035602040018e6d019a053c043404f8006019c05d40478012001c00180470fc6365c4de84190d6e0d3a023c03b19922aa4288403b801201c200dc0091de2006c13d8dc48037006c74a803b1dd60ae40048ef103761c04779801108a6054c77b403b86ca0afc1608eef08da3bf200dc0a70572019477a80091de210240018e6d0086001c0d5808101d623cc368801b1b8a050471f804700763baa023c1f304c23b5c0fb81311dd100ee15f82bb05823bbc77480b31df9006e7e886df027100260de8011001237140d08efa801306740a9837e800f3be400d80651dea001c24c8ef300123bdc0018e6d17c63bc4271803b03862fc437b8709005613d477d8aeb0146051201dc003038e05ba004cef717c60214778400780363bdc0038ef9001203e4778400980363bdc042800780123bf40358eef03523be40328ef50102000c7368365000e371401a80d100ae0b140df8b36800f002477e806b1dde006c77c81c700060d94023804f000e0b1401d8b36809f006c77c80631de63bdc0018e6d17c61bdc77884f509c61f72023cef90036071c00180d51dd603dc01dc1c302dd001e77c80091dfa12dc0358eef0352019477a808106ca439436e8739215a1cd438780071c7e011c01d819101320a540df80c705aa0e8c775403b8352019477a80810e721c3c56c80ef0aae08fc77540078352000c7368193152a03bc0e982951dd60f7c003400980d63bbc0d48ef900ca3bd404080031cda17c416680091de2013c71f803b019a064c08f805717c63bcc031840b0836321c13b870f01de3baa02bc05d00ad047e0048ef100363bdc77c80f997c60df4779405799621c72027c009091a3bc2004c01b1dee000c73684e300ae017c0048e95009e019477a8409000639b402184250e761d0439b86cf08de043c28981911bd9013e00d804e80af006c77b808500ad021e4d990e480af019477a808100363bdc0358eef03520b3402b8dc5000639b42718421010e033406a8e3f1dd6124477d8261091e3b5c2d384f91c21021e0328ef5010206a41668409000639b42718043212a1cfc212405780ba11840688cb100ad01ae035801b00e33bdc0438ef080d73be40e283650952290c774801b1dee019477a8be31de6102c77d84591466277477e90e7058e0274775900d0c32145a00dc01b1df201ac779807101f23bc2038cef9003601ac779848d1c7e01c40a9818680e30dc46e2401b9df2000c736801b03aa371401a80d100e21b6c856848d023d075600d8153037b12340ec401b80ca3bd40358ef3081612640ea843f0aca006c06880d51dd608fc13b401b8952019477a806b1de612642058ef10aca06f436d80031cda010c031808106ca01c46e28379003643920ecc1871c7d07560328ef500d63bcc20584990e8a15940dec75100ca3bd4116846e80370ae400d413185520a32035c00306ca12cc2b284c708922fc42a5852d095a0524288406580d63acc0988064829f017c099c05d1d2a054c6e2406b88fe3bc403280031cda053c74a80eb00d63be43778ef3066a0fcc386874d180e03e622a8efa815b0fcc386874d180d019603284851c7d019677b80031cda020c01d80651d6603340c980f91df211fc77884e3015a3a545b585570aa102b611c8c730aa1019623381bd0dde04cc7798ef702963a542298efb1de6101c0018e6d09c6018c0e3803b00fa0d9407581d51df206e40ec9121088202b404e80650da22cdc18e8ee903ee0cf20ecc4e30e921c642af850483ab2ccc7e98b0481f3000c7368ef7019a06ac0c9855903aa11fc3898ef1211e2c1407c41bd9dea3bdc6e2847f07223bc20d0c45d033b2f6c779418782823a520a4c6b7218d050600186c51cd904c624281311c7e1ba4856807d019a41dc3778141037e148c6b7414791e63a520a0cef300c6000c73683651df20cd40d590e512fa0ae474a81bb162104e6001871b1cd904ce23f8ef08263000c7368485023f32a471f40f98dde3bca077c0d5187502ce1b284ab08d1013e0428ef68007013c77880031dee021e008808588be3bea02bc0390e39013e0088bdb1de6000c01fc37d1ded000e099803f009e000c778805709de270429985eb04f9000e042813302be37140278e3f0aae15cc2b685651d663be40d580871dea126c20480f903b2000c077875280070f7c77a8003198e33242378513016606f477783e11dd6306c05a40f98e2603be8148bd6810f1bbc01f40858266000c01f8cc70ada15c42f791130dde1bdc078841702d9013e09983650006013c2f78cc719920f5a01fcef302be0e3c6e240038282067475980031b8a00fc7788133198e332404285631ded021606581910aae0d945ed8ef308b6155436d86df215a))))) (q (q (q (ReplayFast.packedGroup 6 0x20403f820f04261dfc4cf88890f0902de00a802502961db203bcd130f0d009603b880310261ae4012808100fe202c67c8baf100e12fc189881b0a12324c3fb4077804a005404080770a361dea03bcc9f004a0324040851b0f9d015600a8c9f0ef1011e06487cc804b204c00a818b0192020403f852d107e00943ec8cf90fb50096409852d002a062c2f78e31107e00944708785193e209a012c535002b00544208015030e00540a38015004a1e5c00a808100fe210464a82931071009600a807f0282053a00ac0c90622005400587bf031a01fc1d4401580ee025c023807d010201fc7238015004a395c5e68468804b0204023807d012e015473380250335015604b807d0102011c00a89df00a901de00a8097008e01f404080c5185a01560c68e56808f005404b804700aa01f403f89df031a391202ac01500aa435c87d405580fa025c03f8e4b004a39243568e44808f00540c78188804b063c2a5401582f2025c00a83af21f6067447b4015804a05f404b818f0d2a2aa4023853b002a015405b8b59114a2bfc06c4055812e063c34a8aa9008e14ec32d83ed08fe129458880e1126204e43e090fb00aa0ec403b8df9095e364408486710d0a1272023c08100fa01fc7238287050a011c8438e571cce3ecc0cd419d80fa01fc1c68e4283371ab4732418f8302003c0cd8097031d066e03f87c5196a26520c7c6930a5e37740fa85ef052605ec197808100fa01fc0c68e590bea325441a418d8f9a0ee43df418992d2170c0c74187897e2384421414b80fa01fc15040c98192204c3ff8fb10a1a020464987f08193032400786bb0cb6061c0a5818d0ef1061e35d879310661e7444587f08297003c3c940c9801e1ebc0a580c903021e22064c0c9028f003c3d740c980fa03243cb8cbb0ff606640a3823a8193222c3fd808100fe03244218cf91081053e65a87c882972fb43e4414780fa01fc151842d107105162a582071ea1050614a800a827f327c3b7413b981a263a06cc09701b104e607385ef01b104ce87482b68263098c17f41299e3e3cb41f08ec0824f311462386a8824b07fc0fe87b0823f02dc875410f889a113c01681ea81fb003c4c940f98b920042077d0c114cd03a61de836907ca0bc404e40938a76024a068c0fd068903362c28da881771a5462a40b3876e26fa056c58f03dd029e085886314f2083c2108d9a814729e421089710685027618c8e0f225e1f0c7ef84a30356448a04dc38b05dd023e2fa8994810f0bec171408586060f7c89f8fd7116a2e641e38383050e0ff41fd86c1010a021c0188124810f15bc14a828105ae3b847928f35030a0afc1798deb00f204fc57d8da8810b2e94528407587722b72038cbf700d7356422b8d4e80cf20c40cd40658a660bd2028c6d3193100fe1418948803f161c2d2401380d6019435b800f007e1afc35e800b003e14b42f383b7002601c40c184950c5207c4862805104d61a6416e824900ce0eca038c013001e009c01084448027003c00f803f00ca1af40058071002501ae007801f0fc6049c03286bd003e00fc00585e700e2093a02fc289113d007e03286bd003e003c1c0854c803f019435b800f007e1afc35e800b0a5a1a74349818300be01d400f8c1b03e2256444f8249076e0abc033c65700ce14f403540758a5a019435e8185064612ec21a802d149a04a202fc52d007e06141918075069a04f402f812880eb1a6400f8059009a2f22039c09d0e3d01c60138479088901ae2968db680cf2dd430288d511622d3c56d8dc71b3901962f3852d00ca1a4c29186a90cc2009a032c5e70a5a1a4c35486410a5a149c02fc183097e310a01fc5e70a5a1a4c02f86a9030600fc02783070c86179c15983b3011e28cc315405f8d7a00fc25d8a4c80af0adc63a8095050e00ba027c28503e100fe01f852d030a149c32084d7009e0254133404f8a5a060c2f3869318360b8c0f8403f801e009a011c5f5004500ee007893a806b2444452401b805a008411a4009873620f409a40078406086a001c0071d660024001801a801300fc778803b06d63712001c0031cda00ec6e2803500ea019477a849b0012013c224802b007e3bc420480071d661b6439b846f0a2606cc0c481e515d9013e2538008807f2f6c004403b800e3acc0b2800917b601c2004c0071d6600240a58ef31b8a0dc40018e6d006a019477a8dcf1de500260048e9500ca3bd4779803b087a001c7598165007d011e1d790848077000c73680eb00ca3bd4205849906ca1d143a487511fa211c409d83f31b7e0d4477c8eef1466323487340099d2a3bcc0328ef5000639b46e2803506ea002421e401b9df206e42b58c4280131d243a68fd10dc6026c4be40078076006c00380651dea000c73680091c7e033465486e90dca41dc07f88f30265002601d801b0012001c0d580651dea000c73680471de6013c1ad806720ee015a023c04709b6017c01d40678036001c0d580651dea013c1ad908f0879017e1b28cc71992129c248848f07ae1aa426386b70a21011e01d80070356000c7368cc71992011c2ab80b11b6638fa023c03b0036019477a80091de210240018e6d0086001c24d81ab01020d9402384c7094e3bcc031804f212a41dc39f842500af43bc0a98146809f00ec0048ef100ca3bd4003849b000639b40688dc502a63a5477d80eb08aa) (ReplayFast.packedGroup 6 0x353c088839901fd044632e863f0c76196c00282550b7503fe00881c51a9209540aa8c6f0042341466682bd002207146a4805d01a60e244f081671b9231346478d330e361f5436c8d4b0dde03fc6a3409981322f7468e8059022234ac6c78d1f027a16a42d58d2f02ff12ac16f860e827b347402c8d8f1a3e008467e80d31a3a11fc0dd90811a450446010826e81332f74695808388c60042015c3b716a10086352865d0d4619840158083027a297c0c9827d004209b4156801a804300840c98011013204f401584b5178a2f9422f8bef0d4a1a8c312827d01ce020c5e98a5f080a41242d4825f02c20e640aa8bcf178604445e38045055203ac0558bd4827b020c04c802b0cba18fc31d865b0b7e189400240838042020a04cc021036d00ae010802b0107096c12c8bdc805700ac6bc802b0132004432e865b01060014667830716ea17544914083835e020c010803117ed020e01580210cb62dd46bc817e805718fc31d85bb0ff21a8c01086a504b6094c5fd8bf7179e09f401880210dde2fac32e865b1c6a1cf45f28bd50b2617645d94021827a1a8c37786a504fa38d437b802b0c8200841fc84a71692190c1548e3302d9008609e86a30d4a09f437b80830cba198400d8020837b0edc48641bb9a3a123460c413d8132004407b813d091a022c615413d8132004422e848d0116308a07bc06d00d706e403540998022197431f863b0cbe198414a80990036098446d825314e611340384099852a04f40c981bb17b635e40108be50022196c32f8bf708be2fbc28884bf01ee0e645ee402183761bdc0108d7917b6039c008865b0cbe06f40e281c30a2215942b981cd08c630ac6b680991935073632f865b002207140e185110ae615940738c21191e352c04cc099097e06ac0c88cfb01ed07162328ae0838735240dfc4631ad106f601c8037195d06ee0c9801103421234038c071037306e43948be68373115422e8be4834330ac611845d177d064e12d8265032618ec31f85bf0cba196c0dc8d2a8327096c31f863b094e35e437e85ba827b068414a81930376004432e863f0c76196c32f81bd027a350c231845f17ce355412d85110b7e12fc00241bd859e225c37b41bb8326020c35286a304fa35620c9c0110326117422b813d1a9d064e0c981b797ee06be1328d2a8327004422c8455086e020c352865d0c7e18ec32d865f0cc204f45f28caf1a92096c288815f0ae616fc6668c4d0346323c2d78193213504f6167865f027a0a320d0c08300221a9432e863f0c76196c351827d034206bc22e81b704b616fc0dcc00500622dd43128cce836f2f5414d8bce835f32f414d8cf6834332cc14d8cec833b2a342fa8a8a81ef02d431f863b01ce03dc48a8314830f17ec0c34197975617d45d641878bee2ec20bfcbd317ce16c45fd40f58d2a03d400540ed8cd615ec1aa8e0f212e0ef41ac83e506d203b43018601029d05ee40c801482ef14fc0a3c1cf0abd046e5c38204821306bc0a3407d933a01f43ad8e4c81d3104419840df8c06053a064c05301d21f2a054c1b711ed027635b88d10c8a191c8a08489070d014e0c7801f813a2da406f822701be02745b485ed003e2c940cb80c9112a02a42d38da90842193432385870f6a1a2c3478b610d4213ec2b08837038e2d5c029817e8193007c592800f1326037c04e8b690bda0a942d340a982ee2ad40078993071a03f4505401f81be02745b4817b0866032408488950a7217b400f819701521a1c08d4109813a2da40bb8ab501be065c6d48fe116c2073c2ba855f09f6081c295810882f702745b48ac101bd032604e8b6901be14340648da8813b02740bd821516e905ee04e817b164a23245b9897916c2012600884fd009105ee114809c81fb383c89784a3077a0c641f183e50f863f7c06a81ab030d02760bb8ab514160ef4007899307c60f9406a809c81bf03f40bd8b731212037c5b489070337174c008417b81be2da40c7800f1326242410988c90f86282a06fc0df0622063a06fc18f02ee2ad45b0890902f62254007899301be2dcc00a903314160ee43d98a6b09f60604103855a81bf003c4c9839f11923fe406f8a0a82f72d840bb8ab5001e264c4c28b731192048450587eb164905de0c78fb10d7613ec0078993227e282c1ce820b0a1e00445928b610ac2156c0e3820702f622540bb8d8882f705ec0c081f882ef108c5b485eb16e205dc0c7c3b716e905de2968325017624248578a6a81d309040bb40df8bca191c6f7401f8856007a02dc05b043e037a00ac01501d1027600a809c831b005464e418b802a151a0c4c01520a9061e00a9122829f00541f7414d802a1b220a5c0150e71006600a8018828f00540eb4141802a1cca09fc0150ebd04e62c68a728213016c19584f28193191c34740b7a18e1a7c8ae408589fa15e2040cb8304022b1203fc07f05360a74670407f99420a64652407d933a053414d8eda80ef038c55140558e3626cc36d4047916617d44584025844e021200ac3b7008e01dc01280150102327c3c8401580fa01fc6608081001e005402a813f131d0156409839f010201dc02a8829016e04843d38ff91b4a2c8427d86471b12150c41140b7905223243dd40818622204a03bc01501021dcc0648775004a1db440988c900ed020600a800f0ede03243ba80250eda02dc3e182ed0f0e)) (q (ReplayFast.packedGroup 6 0x2d6c02183b516fe20542fa83e5134a0f8c0e581c905d21ad424d818a8087010c10a8b5b00420cb40e78fef076a0f041df83b304e6013440e8b950bea177c0ca80810c5a16042c1810702060bc41f58188809b19cc196803c80870084007895f131e08544d08673065a3fbc1da803d9bda0e2c1b940398002019201bca6f013a29d2010c3b716ba003c4c68039004200dc5aa403980220e7487182f700a500de1058b1f0022108c5d0889080632d54010c09d16b5003605286b0800b008c05f40018002003432e865b0cbe00c401b8005009a27043fc825d076e00e45ba400580620004006865d0c7e18ec32d8021007a0012010c031001a004401080010c7e18ec6a784531ab235e401ec25d0b7500c600880210062347c22c8d2a8063004401080591a3a117c69540218002008434e86a30c5600c400681530002003432e863f0c76196c01e40318002003432e863f0c76196c0188037007b35a400285bb04ba349a01bc00100c500c60188001001a008434e86a30c5603842b28fb8806300c40008021001a05a40b180371ad6343c63b8d67192e03ac16084a3029d00c6021800d007a00843ae816f00020084351869d0c56003432e863f0c76196c69580050b7216ec12b8030808700340af8d26807b05946934037801a05a4037400180860034352869d0d4600440b4815d0002314c194845908be313c02c8c4c8003010c00680370d460084000839907120974158829502a205a405584c5192e343c63b8cd506a60f4c69c403784c60032000c00d008605740b4801100d6197432d865f000200dc4948901084600f4262848d1a9100f62468c4c806f02ac006804302ba0e641c4806b004200f461b8c41186600dc14b83e1187a0f4c624403d815600340218399071205a403580c1006e13140108d0f00e20a5c1e98cf280030034021815d02d201ac058803d00020174060c4c519710176006804302ba02ac35281a300d601740b480b10cb619841098389073225ac1e984c500e100060108c3718820a7400040b18cb62432055c0ab008501ae021800d02c601aa055c163001901c60108d391a1e0f8464b406b9b2a01aa037c15d18a501ae0358daf19d501ae021800d0d4a1a740b48576808734ac021865b0022197c0358d1f08b20302035c0430cb6004432f80591a3a117c06040438cba1a8c352800d01c212ac25f80110aae18fc31d869d0cb634ac00280431a3a06ec0268d8f1a3e16fc22c82df1a4e031c0af8071034a049c0588c888087196c25f865d1a5600142d4800d00220084352869d0d46198422a845f1a3e349c2db815f000609a4093815300861bdc13e8c69080a006c15580eb01563392031c0211b790036031800d0cb6197c638406380c601bc5f7406380c601ac069806f17c63522069c011001a12fc3b481be80d7034c035801081a7008432e865f0cc2034c684848d1846022c14a829d051632ca069c00d097e197c008845d0e4e35a2031c00d0cb6197c031801100de034c25f878d1aaa117409540d380de00440318bdb038a070a067c3b7165503062888d2680c71a9434e865b0cbe01bc5f784c517861e34031857680ff0edc5b3406f8cbe003432d822280c705645ee40598d4a1a8c02c405d8cba196c32f88ad168d016671a827c806f197432d866100b22b42006c05d006e0034010801104d601fc037848d00c501fe22f846317dd01be5f284651a91018e3518021056e197432d806280bb00dc0068021002209c4135805d037205841cc803080c71a641db803d02e100c632e865b000a129c1248245049601c400884fb0c7e18ec321865f0c82018c06d8485098e031c2b28031025a1304408806f1f9e139c0c984e480df00c4010865d0c86196c34c80c102e204bc1ea8cab1a020a5c67440638d4a1a8c13e405d8cba197c246803700e20034010865b04e209ac0028249002205845ed81a10a22155c06b81a500ba02c45e5845d19210176627845d178500f6010807f182a302414b8c10806f003401b8bf7197a35a402e80fe806f00dc01e8bf700e200340108d15197a326c1388d7302aa0b04251813f18f500de01b8bf7001a00841af84ab0022008468a8cbd04d6018c07b848d06f630aa031c5b7182e00b411e403d8cb6197c6b685650a2100de5fb8063007a0034010827102ce008468a8d3d006e13ec352869d0cb6197c35186610802326c0d483e102c201bc19481910d062ab2038c65b0cbe15cc2884063801a32f201ec071001a00440698d690022008407f8bd917c22f9c15f806308a62f9423f848d17d62efc24c803d019e0a740f381a903622f2c3798bf281ff0044010846108b6350c684848d06f6308a069cbcf1966116c65c4099823a2d3a038cbf71ad201762538011178a071202cc21312d5003600680591b1e026412a865b0c7618fc2df83b716ea15bc01ccccf19b9003600880710132004407f800d17ee07140e184a70c7e18ec12a80390b76113a01cc03902aa31ec0108d1519b20af4069805d0712059c1cc8dc920f2326c69e86d9034e1f540a58d6d09361bbc6b1400d81fe026400880210cba196c231800508be044412a85a917de2f4c0aa8bc7071227840b3839917862f2c075800d034e2f84170813d0e5a0f6a0c9c423115904f6021865d0cc2155c52f8405003602ac0588bd505562efa07fc09917ca) (ReplayFast.packedGroup 6 0x36e193819507620c5c19e820f114901460d1800d0f720682002c12501b60014181805102b20a4c0e690fb0586168a06dc0510d86036a002c05101e61b0c14981cd00a2168c2a481e9033600120f4c53f208200aa0f3c00f0329062e2d1818f037610720aac19100ca055203ac14f00ea003c0c582eb016507960d081bd215e065a09bc03d03990206040813683bf15f42cc9107033607220edcd8b04e90766088810683af00b419e41cb80a603e45b641bf926e02342634185831e03e40e64081811e0202008c4570021060e22c8010830313f4008401f8306007a09dc185003d04960c0801e822314ac00f41098a52007a076c693003d03a624f8108815f027406740a987e202a2049c5eb012501c63708d82804701c40114095965a063a040c5a302de42bc0b481cb0b4602040b785a3012a05c40e58061007102560ed83b90c62418a040c08f083a063a038c01106c6174c0e640579b3e3f646af4039905a0732016c31b0632052a00bc02d001e005a014c02901d1004e00783af0d2a004c87d86290181004e008802d076a004c00f8b8b0676005c0e68039131e2c840e8842314f100e60e687d115423fbc056402d8d7a00e2014c09b07be00a429e854d069d00a6074807f028e04d200bc33b0b46073404d80130a6e03b434a85e9069e152c0138017012a12340388081005200b40928056810314dc08889c7020213c427d855b0b6604ec04081be802f14dc34a85e9015e01c400b409b8bd214e404b81d70d2a004c2a5802707f201c4099809a83af065c0eac035032903ee07d81cc80cf073c03341d38fca063a0e8c3b71b6907361db8b6e833b0edc0ce403f876e00fa023c3b7008d04ee1db813a80eb0edc03a410d876e04320e5c3b7119d07261db88de838b0edc3cc41c3876e1d920dfc3b70c0906ee1db828083730edc55641b7876e340a0d7c3b712e906a61db87aa834f0edc41541a5876e203a0d1c3b716f506861db8a10832f0edc5364195876e26620c9c3b7148d06461db8acc83170edc56e4189876e22a20c3c3b7116505d61db884682e30edc4b5416f876e255a0b4c3b71291059e1db898a82c70edc5014161876e24020aec3b7124105661db8ba882ab0edc5124151876e235a0a7c3b71519052e1db89d0828b0edc5314141876e1f1a09fc3b710e504f61db8868826f0edc45f4135876e226a096c3b710b902b61db888e81470edc05f8a1d16dd02661db800f061e023c181812b01462dbc10980990022108c056412b876e24d42fa893281470edc187809902560a042c2800f0146023a095c3b7061e0a042f88a9b001e023c080810b008e1d5c130835c811f023c0594127875e336a090c187032d0476268801e80d71a54196806a822b1f8c00f409b884e026a088c5370941041e293801e80df179c35f806e81eb1b040f48348813710bc632405b865a1a5402d8d44810b3614550400d81d2021455c800d05b22ac2006c0e9010a2ae446489d70cda003c4ae809b1566369446e81750be200343578013116d021600880f51562026c55985d301d2021455082430696014a07ac31101d103c602980a785ee004204dc00f12ba0c3404d886d014e2a84078863c813703a404e8ab9156e17d42f58883052603d446e8a3d052209e418d9063014a0e2c04d82da806b4304107803481d30edc55d4001800203a2081c001207103fe000848681ef000460040f380020fb2076c00105e9036e00083c48143000405040d3800204da064c001161103060008dfc816300044e440ab80022fe2043c00101e5020600089ba80e3000460d406f80021aa2035c0010cb1010e1ea80a5019100de13e84a7170900c6296801e804342a414b83a4803f00c402186bb004200dc00881e3073a100c172883d026a007c5ad85cd0c4100de021913f00632abc007898d006e01940184037808628144648b5b0062066c5028031006e18841768203041e010c4bc801100d6441c2ca8633166221145a9406b8042108c21c88f4806f010c1c68347004100c601b817b006100de01b8a0480bb1734008405987720c22018c031008500de01b8b5512060a4c010403780b2017401b8b5500220bb414a8043004201ac2e683e30772026c0058a7080d70bb414a804307be0e2c791809b03be3d542fb8144806f01645c4805d052a010c04d8b8f00d600dc08a8b9280d7002c010405d92f2010a02cc8c9008501462f38097010e05e40f8404d8002179c14989c880430084021c3b716b900861888020807b108c0084021801e010c0108849131e073c02c804c8043010c01e8021013a017446480511429017601e802111920172031c0d502810176021805d00ca215a02ec021008600f402e810b00c6284c032c0ed01f9018e7f781211361017602190970fae284a02cc021119200f2010c02100b20edc562405980b20edc5c14059876e228c4a98146809b43dc49e403d80422abc01e804d1122073c4328a64809b003c4c78021007a299c2da8abc807b013401e8b8100422af4007817b131d0146117912e809b013401e8021184a2aba01ec04d007a0084007893d13b2284c50d81cf143226147f783e9118a0ed4172805104e6316c50b87e512b62852028c3b3062e014419e404d807a215c0078849004221bc0bd88a0807b224401e804380422aba01ec215065a010c5c18673007a))) (q (q (ReplayFast.packedGroup 6 0x1400c80cf0c2e04d4085875702f10086067800510c604d2009c197000a0c6c0678967026900160098005032e00d4009c01300421f8417280990c3e0062010c0210032185c0ac802b0b46004c03081e480570064053818e8043008400c81cd0336080a010c1cd042606f200cc0190732004a00cc033003200840f3820f005500ce0d180130042079c34a8b99144201bc0c540218026230c0d140198026068c5108013034621c40e6800f0032059c5c5816104261e342888edc803300843c680188043068c51080128033068c0098871039a00f45c588c3001e0c3c275810d043213942b48041042608443178637099a133c0c281a9029a09a40a18705046e0d5c0b44013802600640d14011807a004200cc00d0042033c01981e70b4600e42fa810b068600fc1dc83bf0282259c5d0831f19960a3c31a80450bba102400c872b203632ea01fc6b10c62259a01cc5b5027900ce009802100a200cc0ba804712a100ce00780cf0b4600cc7078195021604fc0d0402f8fca0732010c00f005e07542d1802f007206f401f8021009e15f407d404f805e00e42fa8df6807f168c2f9818e805f003c0178193002600e401f815105da067430f403f80720a4c0e6803f031e1b842fb8c6b041e43c43e0403f805e05bc027802f02de064c010820f114a336c1f3810119e213b2017c0a3005d00e600981a28043004c0d180210b4607a42fa8951001900ce2fa85a2804304bc01990c9004100ce0108013029e064c0bd814a804305c4009800f0166024c0b44013801e065400680330026430418d8021037900ce019853b0072065a019c033019e2e8409a4013801a12fc019801300aa00fc533805900ae2e8409e4059829604bc8978e0f212e0d6407e836907ca150408280de80af004c533804f041e1fd405e8181030a15a40e6403f807e003202ac013001a01640a24033801a003c019853b007201540a2816700b205840a280af019101560f3803300aa0a4c09b40558066015429d803900ae12fc077405780660154210820f1b26073410984bf02b901560de855702b21084027820f0426364c0e6404fa182065a019c04f019e12fc21081bd001e01540ca803302690156007898f031205744a08863039a083c6c9404f8026065c01fc00f00b2065201cc695016202fc34f83868067042c033402ba182017c1a14011833615a2001c38d12f219cc89f82291ba21a7c35b80031bd200ac7a180111e76123472980391e4600cc76f803f1e4600cc76f826f044e08341238cad21b100fe246800f0e4a236c081801b04de0cb43aa40398e16039c062803e8067394c14e820c8057374435b86a10d3e25e401b40039ba21adc350869f0f6613ec4bc8229071a44fc3968c43000600dc6f18f4101063cdc246847f1ca23cf4019849b0056031405c84ab1e8a00fc78f8619058200e40e081b103560f9201fc315052a022a01cc2c104fd00ae0418f3708fe3cf424d848d1ca2032c0198de70e163b0478f81ab031a015404582e709d62a82001c9791ba21adc1c683850056014c2d585af1bd605fc001402b886e1b347034025916a44fc5c58fd70376168c1398025007100a60028134803f003c009801f06060cb4009833300521a7c0688db080530ec4158401f803e004c5c581a2803f168c00f80cd039a15f42fa8013105a09cc02b8fd703c1007e2d180131716063c03881cd00ba17b42d185f50c3a0b9407b82b08027003c01581cd00a200a401f8195002e004c02d8155065a0ecc00f804e80b7001409a800d032a073c3cf80ce807f042407f40298052005e00b8050805301440028695014200fc01480ad02ee2c82014c051002600a419683b304e600ac0e685a30d2a028441685ff0afa178c2358617052a41046c285450d5a069c1f1806307c900fe04281908053003c01581cd00a2001434a8195005200fc05081550a7e2d12014c0510d2a027c014403f807e01940dc4051834600ac0e685a300a20cb400785f50afa0a541d08195205e20b41398057076618c41da833d001a069435a83e307ca07dc24d82f101e900ae0f3805b0056168c5fa81d28057168c19c833b023600aa02dc33b0b460144196805b0129014602885a2805700ac55087b902c5046e00281950236042c84b833f04ea04942d1411b825a061a037c69500de00c484b81d10cda046a0c5c339007e058c0378031099606dc273417983160a6c0cc413f867e18c414782730b123f52096c12d02f604fa092c635062e18c402b40f784e6062a06bc1cd0392076c05940c9a1260732049c7b90b45017e09e810b028901361dc800c805f1a54002800b01ee168c0588051005e0d9c05f402f82fa05e40f580c9024a001405f869505a2013446386c31926119c049802f00be035a0f5c363017f073400280be82e3003c0b841e9800a06f2051c69f000a028a064c0050d2a05840078167016200ac0ac80f715420bb406481cd04261f0c0b1832d053e0014819816081931a540f4818f001e059c2c2915d041e08742cf87c302c60cb433a817d019107a60028161016200ac34a866b0bee07a407b8aa100ba205a058c005016107a659081250a7e44e20acc005001503d60d586c6800314ec04b85ef050e1a5460583b10002319206dc0010c290016007819501b60ed400280f50616003206dc0db07660a14002817901ad) (ReplayFast.packedGroup 6 0x5e0738034802b024c00384fb001e002c00a8b6d003200f44cb8d891131005600780090126004c00585a9000e13ec00b800d0ac201c40e7801510b1005e00384fb001e004400b4013800e13ec004809300262c84012800f003a263a012ca230022287a00ecb2116ca00440bd8038801700b400340098092001e030800d000e0164044805c800f01346bc8007001204a43a3818312390026004825b009e08fc0268d7900150026003807f009e1cb43db40078012001c0178649008e1a8434f8061009e020c026807f1af203946f3809501b2031425580571c120944021401b8e5a310c26384a5020d00260278061008e1a7c017864b000e0024026807f076615bc14286ed054e037441284a7001701340398052801301640448ad30152067c050400780c2013c003803b00b2002c0044007810a00bc32580610106013403f800707661bb480281b3003609a401580768037012c1a6400780c2013403f8007011600ac0719015089e010a003c0610106003c003801d036a003c041801b00c20134025823503f611340214007801e00bc32480470d4201840e38083009a09c413480dd02ae00945fe84f3000e01bc032806701f208aa003c04f00c2013403f800d00a6131c25280070ac202b40524085809a01fc2b7408380c200bc325804701061a7c3238dab0b4202140628090810b0184017864b008e020c34f8883009a0abc3238dab009e01fc042891f098d02b62e081830ecd02967ae8f5b1ec23c5c2ec85c0810700bc3238dab008e1a7c4418061009a01fc2b78291014a020c01d800f008e1a7c01786470b42083c79a8f0f1e5e17644ca90c10f86273a052c0470d3e00bc323889281470104685406580ca00f4037400980121cc2002c009037d000e00180048087002402140a18012300a04ec09d0009027e05b80048137002408c40998012049a04ac0090185024e0a48004812300240f6408f86420012046d0c70009022e00480b4811300240464085801206b2041c009014902067fc800480ff0ddc002407580124352038c009059101be00489ca80cf00244e6406580120772031cdd1000901863d9800480bf2e44002405d9676001202dc00918590166004893680af1dc400240559bb20012028cdcd0009013e3488004809b1c2400240498a1e0012023cfbd000901163398004808319c4002403f8d6e0012006c009001900ee00483d480730024563403580120c52019c68b000900be3478004805b1434002402b801208ca00cc019111900a61cf8004804b00143d9810e8047048401e82b4804300240328aa0803300240028aa1003227d43d9897909f615d4590401980322c841888004803300246128aa0802f00245508b2913ea05ec4bf4009800a0e6c00480190842005c01e8023004a2db200bc023002e008200cc023002e0064010c00916510066004801900422264011c02301e1008600280211f6213ec6c440098012001200cc1e3000a230c868872d000a1aec86880f3003207e2011c83d00090086002883d001e005c4bf8023084200840078991004b001485d86470791008e0028fb109f6008c41b8030804700140108023001e009405d85eb13210096002800f227e265c4a680530a9e00ea011c005001e02744c84021800a0084004c8c900110086002800f002e43444c78021009225fa010c00f132d006689f8004802f082c002401384860012003ca0710322d92002c021000e003400c8135002600140d7814700fd00160078007000a008c00b8195023a14dc0e68aab0379008e0cb8007009a001c00c8013001a04d47f7807e802712fc0d181cd0336004a00cc1e7000e006419c80bf000a07342d180250136008c03a4025839a02fc0cb90930379006609180048027360c2d14007800a12c40038019002601fc42f81a08027004c0cb40198026001c0158029001e0014012802f0b4602040168019084210b40ef81cc803300142d1811d022a04041a08117041e00641b08467039a40bc109812a805f001408e87a30842003c012802b085a00fc0e64025805200bc07680050e46003c0ca80130056001c0168005023a04442d1857d113a083c1818c7504e620b465a819c803f1d2c7dc40138b46003c0128195000e00ac0d1800503c217d409286af0a7a06bc08880130276007c233820f205e0d040e68101134e08c2012c0250066040401c81bc8067003c0158025039a00cc01a8421007f077c2d14039801e00ac0e6800701ae066c30d8209011d00d60028d37022a13ec0d7855a806700144c7815d038a084c8a182090b2e10840808633022a06bc28c4025805226bc0024007805219d400380250fd9001e00385ef005200ac03081cd001e00cc05981c92182053a019c02b001e00a403081cd032a066c48381bc800f00a40158061005200ac12583830066168c0078303032a0734003820f0776085c1398091105a0ed45e8819c806707340de802b001e06541098007800e43040e1402b8052003c0028b8b059614dc01586750286092c044801b02720b4a015c029000a245c16581cd0056003c0ca821303ad00ae5c581bc805300140148b8b0b46003c17e81cd030a06543c581bc80530e642b781bb0796008617e8004803304440b64013823a0762002c1e70026168c002801900520494067810b0682083c00f4005837a00841078213039a)) (q (ReplayFast.packedGroup 4 0x3a7c73a8ec701d603547aa86f500023a7c7a983511e8a03a400682e903950026002800700020114040802d09f6048401182b50022072c2b44005800201140408007005a13ec031800300be09a434f815302be059412385a706e61084180805b013205f409d83bb218a01f445d800509ca0ad2002c00106a23a7c73a8ec718fe3952000d005001a0004002809f011a1a7c2c2859f0d421a5c020809d001225dc12482570e5a00dc1868055010e16740b5400580a6000404e80a7141e383c2fd8b7680030024000800b001e014c006801316da28242fb83bd023e00146338f348027014c01e80f921f9003e006800b0002003c009803d002a014c07c9107132900560098007001600f400084fb00a603e488381730102191401f890b018220ea009ca0901021924004912f16be14f4007853f0062041c01390cb14d1002e00589f51646003c010897e8003001c01680150126002402080330d421a7c0098697000e13ec396811f002e025c01b8001060a08fc06c868901a6334c2ed4001812e010401986a10d2e1a7c003800f0f8243ec099822500323f3c0008113066e036a00cc04102b6167449886890155005e0498009023e005c396804100661a8434f8013000e13ec01b80a30032031c25580510ca6260c00d4019801e0384072822102d5) (q (ReplayFast.packedGroup 2 0x16000800500da000a002c00500020114040801e800b00140008045010215ba002c001008a020400380050012054c098825700f62b0c221806b0136131a004c003000100160008005000600040228081000e054c12d8ac308860dbc035872d00e9001600080450102001c00280091bd63c940a9815f02ca) (ReplayFast.packedGroup 0 0x148001011e000400180050126038426384ab00020114125807900d1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30994 : (runProg 6 (evenMask 217) (s30994,get4 s30994 0) p30994).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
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
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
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
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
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
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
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
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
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
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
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
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h63 h64 h76 h77 h84 h94 h100 h102 h104 h107 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u13 := (R u77 Z599 77)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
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
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s30994 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4594 u43 43) u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z847 65),Z5470,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1656 u94 94),Z6032,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u63 Z2842 63),Z6865,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4999 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1049,Z5575,Z1049,Z1049⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6296,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7151,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z440,Z5275,Z440,Z440⟩,⟨Z1217,(R Z5687 u100 100),Z1217,Z1217⟩,⟨Z2256,Z6498,Z2256,Z2256⟩,⟨Z3417,(R Z7603 u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u77 Z635 77),Z5375,(R u77 Z635 77),(R u77 Z635 77)⟩,⟨Z1424,Z5820,Z1424,Z1424⟩,⟨(R u57 Z2524 57),Z6723,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z4102,(R Z7821 u116 116),Z4102,Z4102⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4650,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z899,(R Z5490 u117 117),Z899,Z899⟩,⟨Z1712,Z6070,Z1712,Z1712⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),Z6892,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z308 7),Z5033,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R Z5608 u43 43) u107 107),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1996 7),Z6354,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3202 126),Z7265,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 Z478 76),Z5296,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u57 Z1248 57),(R (R Z5754 u43 43) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u77 Z2334 77),(R Z6544 u28 28),(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3505,(R Z7693 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u77 Z683 77),Z5395,(R u77 Z683 77),(R u77 Z683 77)⟩,⟨Z1447,(R Z5843 u117 117),Z1447,Z1447⟩,⟨(R Z2608 u116 116),Z6756,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z4290⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4715 u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z943,Z5515,Z943,Z943⟩,⟨(R Z1789 u43 43),Z6126,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u121 Z2952 121),Z6964,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z5210 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1139 7),(R Z5628 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z6400,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u126 Z3306 126),(R Z7446 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u76 Z522 76),Z5321,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5774,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u63 Z2409 63),Z6600,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3637,(R Z7751 u28 28),Z3637,Z3637⟩⟩,⟨⟨(R u71 Z748 71),Z5418,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u63 Z1563 63),Z5956,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R Z2664 u116 116),Z6800,(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R Z4405 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4972,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1008 84),Z5548,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1833,Z6180,Z1833,Z1833⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7020 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z5243 u117 117),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u71 Z1175 71),(R Z5665 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2145,Z6450,Z2145,Z2145⟩,⟨Z3357,(R Z7530 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u76 Z588 76),Z5345,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1373,(R (R Z5797 u43 43) u107 107),Z1373,Z1373⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z6664,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3825,Z7781,Z3825,Z3825⟩⟩,⟨⟨(R u76 Z795 76),Z5441,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1614,Z5994,Z1614,Z1614⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z6840 u28 28),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,(R (R (R Z4478 u43 43) u100 100) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4606 u43 43) u107 107) u117 117),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z854 65),(R (R Z5475 u43 43) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1666 1),Z6046,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2858,(R Z6872 u116 116),Z2858,Z2858⟩⟩,⟨⟨(R Z270 u38 38),Z5015,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1060,(R Z5581 u117 117),Z1060,Z1060⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z6310 u28 28),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R Z3118 u116 116),(R Z7161 u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z458,(R (R Z5280 u43 43) u107 107),Z458,Z458⟩,⟨Z1222,(R Z5691 u100 100),Z1222,Z1222⟩,⟨Z2280,Z6506,Z2280,Z2280⟩,⟨Z3427,(R Z7616 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u77 (R Z647 u69 69) 77),Z5379,(R u77 (R Z647 u69 69) 77),(R u77 (R Z647 u69 69) 77)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5825,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u121 Z2542 121),Z6728,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z4115,(R Z7832 u116 116),Z4115,Z4115⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4663,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z904 84),(R Z5495 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u102 Z1744 102),Z6092,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u104 Z2924 104),Z6897,(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨(R u7 Z313 7),Z5040,(R u7 Z313 7),(R u7 Z313 7)⟩,⟨Z1105,Z5612,Z1105,Z1105⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z6364 u28 28),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u126 (R Z3210 u94 94) 126),(R Z7288 u116 116),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R u76 Z482 76),Z5301,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u121 Z1270 121),(R (R Z5758 u43 43) u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u126 Z2377 126),(R Z6560 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3521,(R Z7716 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z713 7),Z5400,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R (R Z1471 u13 13) u30 30) u61 61) u157 157),Z5850,(R (R (R (R Z1471 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1471 u13 13) u30 30) u61 61) u157 157)⟩,⟨Z2613,Z6780,Z2613,Z2613⟩,Z4303⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4944,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z950 84),(R Z5522 u100 100),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6134,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u121 Z2956 121),Z6979,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z334,Z5217,Z334,Z334⟩,⟨(R u7 Z1146 7),Z5633,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,(R Z6412 u28 28),Z2083,Z2083⟩,⟨Z3319,Z7454,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z576 76),Z5325,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1337 u94 94),(R Z5779 u117 117),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2429,Z6614,Z2429,Z2429⟩,⟨Z3647,(R (R Z7757 u28 28) u116 116),Z3647,Z3647⟩⟩,⟨⟨Z761,Z5423,Z761,Z761⟩,⟨Z1581,Z5964,Z1581,Z1581⟩,⟨Z2669,Z6811,Z2669,Z2669⟩,Z4415⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4977,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5553 u43 43) u107 107),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1883,(R Z6194 u28 28),Z1883,Z1883⟩,⟨(R u57 Z3022 57),(R Z7032 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z387,(R Z5250 u100 100),Z387,Z387⟩,⟨Z1191,(R Z5669 u100 100),Z1191,Z1191⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6458,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3375,(R Z7568 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u76 Z592 76),Z5349,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1384,(R (R Z5802 u43 43) u107 107),Z1384,Z1384⟩,⟨(R u104 Z2488 104),(R Z6694 u116 116),(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨(R (R Z3939 u43 43) u107 107),Z7793,(R (R Z3939 u43 43) u107 107),(R (R Z3939 u43 43) u107 107)⟩⟩,⟨⟨Z800,(R Z5447 u100 100),Z800,Z800⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6004,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u126 Z2813 126),(R (R Z6846 u28 28) u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z4498 u100 100) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4614 u43 43) u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z871,(R (R Z5479 u43 43) u107 107),Z871,Z871⟩,⟨(R u65 Z1694 65),Z6054,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6883 u116 116),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z290,(R (R Z5021 u43 43) u107 107),Z290,Z290⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R (R Z5589 u43 43) u100 100) u107 107),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6322,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R Z3123 u116 116),Z7195,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R Z464 u12 12),Z5287,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u84 Z1227 84),(R Z5696 u100 100),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z2289 u100 100) u107 107),Z6520,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3470,(R Z7648 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z652,(R (R Z5384 u43 43) u107 107),Z652,Z652⟩,⟨(R u76 Z1432 76),Z5830,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2563,Z6740,Z2563,Z2563⟩,Z4227⟩⟩,⟨⟨⟨Z35,(R Z4679 u117 117),Z35,Z35⟩,⟨Z909,Z5501,Z909,Z909⟩,⟨(R u102 Z1757 102),Z6104,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u57 Z2941 57),Z6910,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z5052 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1124 u94 94),(R (R Z5618 u43 43) u107 107),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2019 71),Z6372,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R Z7409 u116 116),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z486,(R Z5307 u117 117),Z486,Z486⟩,⟨(R u121 Z1277 121),(R Z5764 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2386 126),(R Z6568 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3547,(R Z7737 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z725 7),Z5405,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u77 Z1490 77),(R Z5857 u117 117),(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨Z2632,Z6785,Z2632,Z2632⟩,Z4319⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4950,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z969,(R Z5526 u100 100),Z969,Z969⟩,⟨(R Z1817 u107 107),Z6148,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2960 121),(R Z6994 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z339 7),Z5222,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1161 71),Z5641,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2115 121),Z6424,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3323,Z7470,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z580 76),Z5334,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1341,Z5786,Z1341,Z1341⟩,⟨(R Z2451 u127 127),Z6628,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3663,(R (R Z7766 u28 28) u116 116),Z3663,Z3663⟩⟩,⟨⟨Z778,Z5429,Z778,Z778⟩,⟨Z1591,Z5976,Z1591,Z1591⟩,⟨Z2677,Z6818,Z2677,Z2677⟩,Z4442⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4987 u117 117),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5561,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z1894 u38 38),Z6206,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u121 Z3046 121),(R Z7116 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R Z5256 u100 100),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1202,(R (R (R Z5674 u43 43) u100 100) u107 107),Z1202,Z1202⟩,⟨Z2183,Z6472,Z2183,Z2183⟩,⟨Z3384,(R Z7589 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u76 Z596 76),(R Z5355 u100 100),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1389,(R (R (R Z5807 u43 43) u107 107) u117 117),Z1389,Z1389⟩,⟨(R u104 Z2497 104),Z6708,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z4062,Z7797,Z4062,Z4062⟩⟩,⟨⟨Z808,(R Z5451 u100 100),Z808,Z808⟩,⟨Z1640,Z6016,Z1640,Z1640⟩,⟨Z2825,Z6852,Z2825,Z2825⟩,(R (R Z4555 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4626,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z891 84),(R Z5484 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1701 65),(R Z6062 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2885,Z6888,Z2885,Z2885⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z5026 u43 43) u107 107),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1079,(R Z5593 u100 100),Z1079,Z1079⟩,⟨(R u7 Z1990 7),Z6340,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3197 126),(R Z7225 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z472,Z5292,Z472,Z472⟩,⟨(R u57 Z1239 57),(R (R Z5702 u100 100) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173),Z6532,(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173)⟩,⟨Z3498,Z7656,Z3498,Z3498⟩⟩,⟨⟨(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142),(R (R Z5388 u43 43) u107 107),(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5838,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6745,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4254⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4687,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z928,(R Z5509 u100 100),Z928,Z928⟩,⟨Z1768,Z6118,Z1768,Z1768⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z6943,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u71 Z322 71),Z5200,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1129,(R (R Z5622 u43 43) u107 107),Z1129,Z1129⟩,⟨(R u104 (R u102 Z2058 102) 104),Z6386,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u126 Z3302 126),Z7427,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z5315 u100 100),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1288,Z5769,Z1288,Z1288⟩,⟨(R u126 Z2393 126),Z6586,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3613,(R Z7744 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z740 71),Z5410,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u63 Z1557 63),(R Z5864 u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2660 u116 116),(R Z6791 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4338⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4960,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1001 84),(R Z5530 u100 100),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1826,(R Z6164 u116 116),Z1826,Z1826⟩,⟨(R u121 Z2964 121),Z7008,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z5235 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1169 71),(R Z5647 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2128 121),(R Z6442 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3351,(R Z7502 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z584 76),(R Z5340 u100 100),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R Z1364 u28 28) u155 155),(R (R (R Z5792 u43 43) u107 107) u117 117),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2461,(R Z6646 u116 116),Z2461,Z2461⟩,⟨Z3756,Z7773,Z3756,Z3756⟩⟩,⟨⟨(R Z783 u12 12),Z5435,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1603 u127 127),Z5986,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2735,Z6832,Z2735,Z2735⟩,(R Z4455 u117 117)⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z4995 u100 100),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1032,(R Z5568 u117 117),Z1032,Z1032⟩,⟨(R u102 Z1902 102),Z6224,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z3071,Z7145,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z427 65),Z5271,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1209 84),(R (R (R Z5678 u43 43) u100 100) u107 107),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2188,(R Z6488 u116 116),Z2188,Z2188⟩,⟨Z3390,(R Z7594 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u77 Z628 77),(R (R Z5359 u100 100) u117 117),(R u77 Z628 77),(R u77 Z628 77)⟩,⟨Z1393,(R (R (R Z5812 u43 43) u107 107) u117 117),Z1393,Z1393⟩,⟨Z2507,Z6714,Z2507,Z2507⟩,⟨(R (R Z4087 u43 43) u107 107),(R Z7813 u116 116),(R (R Z4087 u43 43) u107 107),(R (R Z4087 u43 43) u107 107)⟩⟩,⟨⟨(R u1 Z823 1),Z5466,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1652,(R Z6024 u116 116),Z1652,Z1652⟩,⟨(R u63 Z2833 63),Z6859,(R u63 Z2833 63),(R u63 Z2833 63)⟩,Z4582⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4595 u43 43) u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),Z5471,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1658 u94 94),Z6034,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u63 Z2843 63),Z6866,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z247,(R Z5000 u100 100),Z247,Z247⟩,⟨Z1050,(R Z5577 u117 117),Z1050,Z1050⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6300,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z7154,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z446,(R (R Z5277 u43 43) u107 107),Z446,Z446⟩,⟨(R u84 Z1219 84),(R Z5688 u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2259,Z6500,Z2259,Z2259⟩,⟨Z3422,Z7604,Z3422,Z3422⟩⟩,⟨⟨(R u77 Z641 77),Z5376,(R u77 Z641 77),(R u77 Z641 77)⟩,⟨(R u84 Z1425 84),Z5821,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u57 Z2525 57),Z6724,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨(R Z4106 u117 117),Z7827,(R Z4106 u117 117),(R Z4106 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4651,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z901 84),Z5491,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1726,Z6074,Z1726,Z1726⟩,⟨(R u104 Z2912 104),Z6893,(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨(R u7 Z309 7),Z5034,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5609,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1997 7),Z6356,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3204 126),(R Z7270 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z479 76),Z5298,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u57 Z1254 57),(R (R Z5755 u43 43) u107 107),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u77 Z2336 77),(R Z6546 u28 28),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3506,(R (R Z7695 u28 28) u116 116),Z3506,Z3506⟩⟩,⟨⟨(R Z704 u94 94),Z5397,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1458,Z5845,Z1458,Z1458⟩,⟨(R Z2610 u116 116),Z6757,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z4291⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4723,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z945 84),Z5516,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1790 u43 43),Z6128,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u121 Z2953 121),(R Z6972 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z5213 u43 43) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1141 7),Z5629,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z6404,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R Z3315 u127 127),(R Z7449 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u76 Z525 76),Z5322,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5775 u117 117),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u63 Z2411 63),Z6602,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3642,(R (R Z7752 u28 28) u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u71 Z749 71),(R Z5419 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u63 Z1566 63),Z5958,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2665,(R Z6804 u116 116),Z2665,Z2665⟩,(R Z4406 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4973,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1010 84),Z5549,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1834,Z6184,Z1834,Z1834⟩,⟨Z3018,Z7021,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z368 71),Z5245,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1177,(R Z5666 u100 100),Z1177,Z1177⟩,⟨Z2151,Z6452,Z2151,Z2151⟩,⟨Z3359,Z7548,Z3359,Z3359⟩⟩,⟨⟨(R u76 Z589 76),Z5346,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1375,(R (R (R Z5798 u43 43) u107 107) u117 117),Z1375,Z1375⟩,⟨(R u104 Z2482 104),(R Z6666 u116 116),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3854,(R Z7785 u116 116),Z3854,Z3854⟩⟩,⟨⟨(R u76 Z796 76),(R Z5444 u100 100),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5996,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z6841 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R Z4486 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z4607 u43 43) u107 107) u117 117),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z856 65),(R (R Z5476 u43 43) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1672 1),Z6048,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6878,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z287,(R Z5017 u117 117),Z287,Z287⟩,⟨(R Z1070 u69 69),(R Z5582 u117 117),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z6312 u28 28),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R Z3119 u116 116),(R Z7168 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z459,(R (R (R Z5281 u43 43) u107 107) u117 117),Z459,Z459⟩,⟨Z1223,(R Z5693 u100 100),Z1223,Z1223⟩,⟨(R u76 Z2281 76),Z6508,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3428,(R Z7628 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u77 (R Z649 u69 69) 77),Z5380,(R u77 (R Z649 u69 69) 77),(R u77 (R Z649 u69 69) 77)⟩,⟨(R u84 Z1429 84),Z5826,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u121 Z2547 121),(R Z6729 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z4189,(R Z7838 u116 116),Z4189,Z4189⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4665,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z905 84),Z5496,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1746,(R Z6094 u116 116),Z1746,Z1746⟩,⟨(R Z2926 u116 116),Z6898,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u7 Z314 7),Z5042,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1108,(R Z5613 u117 117),Z1108,Z1108⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6366,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u63 Z3230 63),(R Z7290 u116 116),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z483,(R Z5303 u117 117),Z483,Z483⟩,⟨(R u121 Z1271 121),(R (R Z5759 u43 43) u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 Z2380 126),(R (R Z6562 u28 28) u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3524,(R Z7728 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z714 7),Z5401,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157),(R Z5853 u117 117),(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157)⟩,⟨Z2619,Z6781,Z2619,Z2619⟩,Z4305⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4946,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z952 84),(R (R (R Z5523 u43 43) u100 100) u107 107),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1814 u100 100),Z6136,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z2957 121),Z6981,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z5218 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),(R Z5634 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2089 57),Z6416,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3320,(R Z7459 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u76 Z577 76),(R Z5328 u100 100),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1338,Z5780,Z1338,Z1338⟩,⟨(R (R Z2448 u107 107) u127 127),Z6618,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3649,(R Z7763 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z772,Z5425,Z772,Z772⟩,⟨Z1582,Z5970,Z1582,Z1582⟩,⟨Z2671,Z6812,Z2671,Z2671⟩,(R (R Z4434 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4981,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5554 u43 43) u107 107),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1885,(R Z6196 u28 28),Z1885,Z1885⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7051 u116 116),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u1 Z389 1),(R Z5251 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1196,(R Z5670 u100 100),Z1196,Z1196⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6460,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3376,(R Z7578 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u76 Z593 76),Z5350,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1385,(R (R (R Z5803 u43 43) u107 107) u117 117),Z1385,Z1385⟩,⟨(R u104 Z2489 104),Z6698,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3955,(R Z7794 u116 116),Z3955,Z3955⟩⟩,⟨⟨(R u76 Z801 76),(R Z5448 u100 100),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1637,Z6006,Z1637,Z1637⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z6847 u28 28),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,(R Z4502 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4615 u43 43) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z882,Z5481,Z882,Z882⟩,⟨(R u65 Z1695 65),Z6056,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2876 u127 127),Z6884,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z5022 u43 43) u107 107),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z5590 u100 100),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u102 Z1969 102),Z6324,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7200 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u76 Z467 76),(R Z5288 u117 117),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1228,(R (R Z5698 u100 100) u117 117),Z1228,Z1228⟩,⟨Z2295,Z6524,Z2295,Z2295⟩,⟨Z3471,(R (R Z7650 u28 28) u116 116),Z3471,Z3471⟩⟩,⟨⟨Z663,(R (R Z5385 u43 43) u107 107),Z663,Z663⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z5832 u117 117),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2576,Z6741,Z2576,Z2576⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4682,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z910,(R Z5503 u117 117),Z910,Z910⟩,⟨Z1758,Z6110,Z1758,Z1758⟩,⟨(R u57 Z2945 57),(R Z6915 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z319 71),Z5054,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1126 u94 94),(R (R Z5619 u43 43) u107 107),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2021 71),Z6374,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R Z7413 u28 28),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z491,(R Z5308 u117 117),Z491,Z491⟩,⟨(R u121 Z1279 121),Z5765,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 (R u102 Z2388 102) 126),Z6570,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3548,(R (R Z7739 u28 28) u116 116),Z3548,Z3548⟩⟩,⟨⟨(R u77 (R u71 Z733 71) 77),Z5406,(R u77 (R u71 Z733 71) 77),(R u77 (R u71 Z733 71) 77)⟩,⟨(R Z1495 u94 94),(R Z5858 u117 117),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2652,Z6786,Z2652,Z2652⟩,(R Z4322 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4954 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z997 84),(R Z5527 u100 100),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1820,Z6154,Z1820,Z1820⟩,⟨(R u121 Z2961 121),(R (R Z6999 u28 28) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z5223 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1163 71),(R Z5643 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2117 121),Z6428,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3324,(R Z7472 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z581 76),(R Z5336 u117 117),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1358,(R (R Z5789 u43 43) u107 107),Z1358,Z1358⟩,⟨(R (R Z2452 u107 107) u127 127),Z6632,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3665,(R Z7767 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R Z779 u12 12),(R Z5431 u100 100),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1600,Z5978,Z1600,Z1600⟩,⟨Z2678,Z6822,Z2678,Z2678⟩,Z4446⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4989,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1023,(R Z5562 u117 117),Z1023,Z1023⟩,⟨(R Z1895 u38 38),Z6208,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u121 Z3048 121),(R Z7126 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5268 u43 43) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1203 u20 20),(R (R (R Z5675 u43 43) u100 100) u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2185,Z6478,Z2185,Z2185⟩,⟨Z3385,(R Z7590 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u76 Z597 76),(R Z5356 u100 100),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1390,(R (R Z5808 u43 43) u107 107),Z1390,Z1390⟩,⟨(R u104 Z2498 104),(R Z6710 u116 116),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z4063,Z7799,Z4063,Z4063⟩⟩,⟨⟨Z811,(R Z5452 u100 100),Z811,Z811⟩,⟨Z1649,Z6018,Z1649,Z1649⟩,⟨Z2826,(R Z6854 u116 116),Z2826,Z2826⟩,Z4566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4639,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z892 84),Z5485,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1703 65),(R Z6064 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),Z6889,(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z5027 u43 43) u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1082,(R (R Z5594 u100 100) u117 117),Z1082,Z1082⟩,⟨(R u7 Z1992 7),(R Z6342 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3198 126),(R Z7253 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z473,Z5293,Z473,Z473⟩,⟨(R u57 Z1242 57),(R (R Z5703 u100 100) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R (R Z2319 u13 13) u46 46) u61 61) u173 173),(R Z6536 u28 28),(R (R (R (R Z2319 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2319 u13 13) u46 46) u61 61) u173 173)⟩,⟨Z3500,(R Z7658 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5390,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1438 84),(R Z5839 u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z6746 u116 116),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,Z4274⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4694 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z938 u20 20),Z5511,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1771,Z6120,Z1771,Z1771⟩,⟨(R u121 Z2949 121),(R Z6944 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z327 71),Z5201,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1132 7),(R (R Z5623 u43 43) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z6392,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u126 Z3303 126),(R Z7432 u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R (R Z5318 u43 43) u107 107),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨Z1296,(R Z5770 u117 117),Z1296,Z1296⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6592,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3632,(R (R Z7746 u28 28) u116 116),Z3632,Z3632⟩⟩,⟨⟨(R u77 (R u71 Z742 71) 77),(R Z5412 u117 117),(R u77 (R u71 Z742 71) 77),(R u77 (R u71 Z742 71) 77)⟩,⟨Z1558,Z5866,Z1558,Z1558⟩,⟨(R Z2661 u116 116),Z6792,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4343⟩⟩,⟨⟨⟨Z88,Z4961,Z88,Z88⟩,⟨(R u84 Z1002 84),Z5544,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1827,Z6166,Z1827,Z1827⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7009,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z5237,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u71 Z1171 71),(R Z5648 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2136,(R Z6444 u116 116),Z2136,Z2136⟩,⟨Z3352,(R Z7512 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z585 76),Z5342,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R Z1365 u28 28) u155 155),(R (R Z5793 u43 43) u107 107),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R Z6648 u116 116),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3757,Z7776,Z3757,Z3757⟩⟩,⟨⟨(R u76 Z785 76),Z5437,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1604 u127 127),Z5988,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2738,Z6833,Z2738,Z2738⟩,Z4459⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R Z4996 u100 100),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1038,Z5572,Z1038,Z1038⟩,⟨Z1908,(R Z6226 u116 116),Z1908,Z1908⟩,⟨Z3079,Z7148,Z3079,Z3079⟩⟩,⟨⟨(R u65 Z428 65),Z5272,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1212,(R Z5682 u100 100),Z1212,Z1212⟩,⟨Z2242,Z6492,Z2242,Z2242⟩,⟨Z3412,(R (R Z7595 u28 28) u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u77 Z629 77),(R Z5360 u100 100),(R u77 Z629 77),(R u77 Z629 77)⟩,⟨Z1421,(R (R Z5814 u43 43) u107 107),Z1421,Z1421⟩,⟨(R u57 Z2509 57),Z6716,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z4091,(R Z7815 u116 116),Z4091,Z4091⟩⟩,⟨⟨(R u65 Z840 65),Z5467,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1653 u94 94),Z6026,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u63 Z2836 63),(R Z6861 u116 116),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4583⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4602 u43 43) u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z851 65),(R (R Z5473 u43 43) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1659,Z6036,Z1659,Z1659⟩,⟨Z2848,(R Z6867 u116 116),Z2848,Z2848⟩⟩,⟨⟨Z268,(R (R Z5012 u43 43) u107 107),Z268,Z268⟩,⟨Z1051,Z5578,Z1051,Z1051⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6304,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z3104,Z7155,Z3104,Z3104⟩⟩,⟨⟨Z450,(R (R Z5278 u43 43) u107 107),Z450,Z450⟩,⟨(R u84 Z1220 84),(R (R Z5689 u100 100) u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2264 u12 12) u43 43),Z6502,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3424,Z7605,Z3424,Z3424⟩⟩,⟨⟨(R u77 Z644 77),Z5377,(R u77 Z644 77),(R u77 Z644 77)⟩,⟨(R u76 Z1426 76),Z5823,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u121 Z2535 121),Z6725,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨(R Z4107 u117 117),(R Z7828 u116 116),(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4658 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z902 84),Z5492,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1734 u38 38),Z6076,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u104 Z2914 104),Z6894,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u7 Z310 7),Z5036,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5610,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6358,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u126 Z3205 126),Z7274,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z480 76),(R Z5299 u117 117),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u121 Z1265 121),(R (R Z5756 u43 43) u107 107),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u77 Z2339 77),(R Z6548 u28 28),(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3517,(R Z7696 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z705,Z5398,Z705,Z705⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5847 u117 117),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2611,Z6760,Z2611,Z2611⟩,(R Z4298 u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4932,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z947 84),(R Z5517 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1791 u43 43),(R Z6130 u28 28),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 Z2954 121),Z6973,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z332 71),Z5214,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1143 7),Z5630,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 Z2076 104),Z6408,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3317,(R (R Z7451 u28 28) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R Z545 u107 107),(R Z5323 u117 117),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1322,Z5776,Z1322,Z1322⟩,⟨(R u63 Z2417 63),Z6604,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3644,(R Z7753 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u71 Z751 71),Z5421,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1574,Z5960,Z1574,Z1574⟩,⟨Z2667,(R Z6808 u28 28),Z2667,Z2667⟩,(R Z4407 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4975 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1013 84),(R (R Z5551 u43 43) u107 107),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1838,Z6188,Z1838,Z1838⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7024,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z5248 u100 100),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1182,(R Z5667 u100 100),Z1182,Z1182⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6454 u28 28),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3372,(R Z7550 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u76 Z590 76),Z5347,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1377,(R (R Z5799 u43 43) u107 107),Z1377,Z1377⟩,⟨(R u104 Z2485 104),Z6672,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3866,Z7791,Z3866,Z3866⟩⟩,⟨⟨(R u76 Z797 76),(R (R (R Z5445 u43 43) u100 100) u107 107),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5998,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u126 Z2809 126),(R Z6844 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4490 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4610 u43 43) u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z859,(R (R (R Z5477 u43 43) u107 107) u117 117),Z859,Z859⟩,⟨(R u65 Z1689 65),Z6050,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6879 u116 116),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u102 Z288 102),Z5018,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5584,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6316,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z3120,(R Z7170 u116 116),Z3120,Z3120⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z5283 u43 43) u107 107),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u84 Z1225 84),(R (R Z5694 u100 100) u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u76 Z2284 76),Z6512,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3430,(R Z7633 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u77 (R Z650 u69 69) 77),(R (R Z5382 u43 43) u107 107),(R u77 (R Z650 u69 69) 77),(R u77 (R Z650 u69 69) 77)⟩,⟨(R u76 Z1430 76),(R Z5828 u117 117),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u121 Z2548 121),Z6733,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z4190,(R Z7849 u116 116),Z4190,Z4190⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4666,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z906 84),Z5497,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u102 Z1755 102),(R Z6096 u116 116),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u57 Z2939 57),(R Z6899 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z315 7),Z5045,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1114,Z5615,Z1114,Z1114⟩,⟨(R u71 Z2016 71),Z6368,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u63 Z3231 63),(R Z7292 u116 116),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z484,Z5304,Z484,Z484⟩,⟨(R u121 Z1274 121),Z5762,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R (R Z6564 u28 28) u116 116),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3545,(R Z7734 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z722 7),Z5403,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u77 Z1485 77),Z5854,(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨Z2620,Z6782,Z2620,Z2620⟩,Z4306⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4947,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z954,(R Z5524 u100 100),Z954,Z954⟩,⟨(R (R Z1815 u100 100) u107 107),Z6138,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u121 Z2958 121),(R Z6982 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z336 7),Z5219,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1149 7),Z5636,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2091 57),Z6418,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3321,Z7461,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z5331 u43 43) u107 107),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1339 u94 94),(R Z5783 u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2449 u107 107),Z6620,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3651,(R (R Z7764 u28 28) u116 116),Z3651,Z3651⟩⟩,⟨⟨Z773,Z5426,Z773,Z773⟩,⟨Z1584,Z5972,Z1584,Z1584⟩,⟨Z2672,Z6814,Z2672,Z2672⟩,(R (R Z4435 u43 43) u107 107)⟩⟩,⟨⟨⟨Z141,(R (R Z4982 u43 43) u107 107),Z141,Z141⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5557 u43 43) u107 107),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1888,Z6200,Z1888,Z1888⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7097 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u1 Z396 1),(R Z5253 u100 100),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1197,(R (R (R Z5672 u43 43) u100 100) u107 107),Z1197,Z1197⟩,⟨Z2164,Z6466,Z2164,Z2164⟩,⟨Z3378,Z7587,Z3378,Z3378⟩⟩,⟨⟨(R u76 Z594 76),(R Z5353 u100 100),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1386,(R (R Z5804 u43 43) u107 107),Z1386,Z1386⟩,⟨(R u104 Z2491 104),(R Z6702 u116 116),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z4055,Z7795,Z4055,Z4055⟩⟩,⟨⟨(R u76 Z802 76),(R Z5449 u100 100),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1638,Z6008,Z1638,Z1638⟩,⟨(R u126 Z2816 126),Z6848,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4506 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4621,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z885 u20 20),Z5482,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1698 65),Z6058,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6886,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z5024 u43 43) u107 107),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1076,(R Z5591 u100 100),Z1076,Z1076⟩,⟨(R u102 Z1975 102),Z6328,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7217 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u76 Z469 76),Z5289,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1232,(R Z5699 u100 100),Z1232,Z1232⟩,⟨Z2306,(R Z6526 u116 116),Z2306,Z2306⟩,⟨Z3472,(R Z7651 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142),(R (R (R Z5386 u43 43) u107 107) u117 117),(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1435 84),(R Z5833 u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6742,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4246⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4683,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z915,(R Z5504 u117 117),Z915,Z915⟩,⟨(R Z1762 u100 100),Z6112,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u57 Z2946 57),Z6935,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z320 71),Z5193,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1127 u94 94),(R (R Z5620 u43 43) u107 107),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2022 71),Z6376,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z7416,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z493,Z5310,Z493,Z493⟩,⟨(R u121 Z1280 121),Z5766,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2390 126),Z6576,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3550,(R Z7740 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z736 71),(R Z5408 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1553,Z5860,Z1553,Z1553⟩,⟨Z2657,Z6787,Z2657,Z2657⟩,Z4330⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4957 u43 43) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z998 84),(R (R Z5528 u100 100) u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1821,Z6158,Z1821,Z1821⟩,⟨(R u121 Z2962 121),(R Z7000 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z5231 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1165 71),Z5644,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2119 121),Z6434,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3325,(R Z7484 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u76 Z582 76),Z5337,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1361,(R (R Z5790 u43 43) u107 107),Z1361,Z1361⟩,⟨(R (R Z2453 u107 107) u127 127),Z6638,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3729,(R (R Z7768 u28 28) u116 116),Z3729,Z3729⟩⟩,⟨⟨(R Z780 u12 12),Z5433,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1601 u127 127),Z5982,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2680,Z6823,Z2680,Z2680⟩,(R Z4453 u117 117)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4992 u100 100),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1025,Z5563,Z1025,Z1025⟩,⟨(R u102 Z1898 102),Z6212,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u121 Z3059 121),(R Z7136 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z422 65),Z5269,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1205 u20 20),(R (R (R (R Z5676 u43 43) u100 100) u107 107) u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2186,Z6484,Z2186,Z2186⟩,⟨Z3386,(R Z7591 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u76 Z598 76),(R Z5357 u100 100),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1391,(R (R Z5809 u43 43) u107 107),Z1391,Z1391⟩,⟨(R u104 Z2500 104),(R Z6712 u116 116),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z4071,(R Z7801 u116 116),Z4071,Z4071⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5464 u43 43) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1650,Z6020,Z1650,Z1650⟩,⟨(R u63 Z2827 63),Z6856,(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R Z4574 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4641,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z894 84),Z5486,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1704 65),Z6066,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z6890,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z305 7),Z5030,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1088,(R Z5595 u100 100),Z1088,Z1088⟩,⟨(R u7 Z1993 7),(R Z6344 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3200 126),(R (R Z7255 u28 28) u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z476,(R Z5294 u117 117),Z476,Z476⟩,⟨(R u57 Z1244 57),(R Z5705 u100 100),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173),(R Z6538 u28 28),(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173)⟩,⟨Z3501,Z7659,Z3501,Z3501⟩⟩,⟨⟨(R u77 Z679 77),(R Z5393 u117 117),(R u77 Z679 77),(R u77 Z679 77)⟩,⟨(R u76 Z1439 76),Z5840,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2596,Z6749,Z2596,Z2596⟩,(R (R Z4279 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4702,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z940 u20 20),(R (R Z5512 u43 43) u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1787 u43 43),Z6122,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 Z2950 121),(R Z6949 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z328 71),Z5205,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1135 7),Z5625,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z2064 104),(R Z6394 u116 116),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u126 Z3304 126),Z7437,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z5319,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5771,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2401,(R Z6594 u116 116),Z2401,Z2401⟩,⟨Z3633,(R Z7748 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u77 (R u71 Z745 71) 77),(R Z5413 u117 117),(R u77 (R u71 Z745 71) 77),(R u77 (R u71 Z745 71) 77)⟩,⟨(R u63 Z1560 63),(R Z5869 u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2662 u116 116),Z6798,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z4371⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4964,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1004 84),Z5545,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1828,Z6168,Z1828,Z1828⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7016,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z5238 u43 43) u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1172 71),Z5650,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2138,Z6446,Z2138,Z2138⟩,⟨Z3353,(R Z7527 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z5343 u43 43) u107 107),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1370,(R (R Z5794 u43 43) u107 107),Z1370,Z1370⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6650,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z3823,Z7778,Z3823,Z3823⟩⟩,⟨⟨(R u76 Z790 76),Z5438,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1605 u127 127),(R Z5990 u28 28),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6835,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,(R Z4473 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4997 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1044,(R Z5573 u117 117),Z1044,Z1044⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z6228 u116 116),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z7149,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R Z5273 u117 117),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R u84 Z1213 84),(R Z5684 u100 100),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2253,(R Z6494 u28 28),Z2253,Z2253⟩,⟨Z3413,(R Z7596 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u77 Z631 77),(R Z5361 u100 100),(R u77 Z631 77),(R u77 Z631 77)⟩,⟨(R u84 Z1422 84),Z5817,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u57 Z2512 57),Z6718,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z4098,(R Z7817 u116 116),Z4098,Z4098⟩⟩,⟨⟨(R u65 Z843 65),Z5468,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1654 u94 94),Z6028,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u63 Z2839 63),Z6862,(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R (R Z4590 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4603 u43 43) u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z853 65),(R (R Z5474 u43 43) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1663 1),Z6044,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2857,Z6870,Z2857,Z2857⟩⟩,⟨⟨(R Z269 u38 38),Z5014,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1054,Z5579,Z1054,Z1054⟩,⟨(R u102 Z1957 102),Z6308,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z3116,(R Z7156 u116 116),Z3116,Z3116⟩⟩,⟨⟨Z457,(R (R Z5279 u43 43) u107 107),Z457,Z457⟩,⟨(R u84 Z1221 84),(R Z5690 u100 100),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2267 u12 12) u43 43),Z6504,(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3425,Z7614,Z3425,Z3425⟩⟩,⟨⟨(R u77 (R Z646 u69 69) 77),(R Z5378 u117 117),(R u77 (R Z646 u69 69) 77),(R u77 (R Z646 u69 69) 77)⟩,⟨Z1427,(R Z5824 u117 117),Z1427,Z1427⟩,⟨(R u121 Z2541 121),Z6727,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z4111,(R Z7830 u116 116),Z4111,Z4111⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4659 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z903 84),Z5494,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u102 Z1743 102),Z6080,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u104 Z2920 104),Z6895,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u7 Z312 7),(R Z5038 u117 117),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1103,Z5611,Z1103,Z1103⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6360,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u126 Z3207 126),(R Z7276 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z481 76),Z5300,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 Z1268 121),(R (R (R Z5757 u43 43) u107 107) u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2342,(R Z6554 u28 28),Z2342,Z2342⟩,⟨Z3519,Z7714,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z710 7),(R Z5399 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157),(R Z5848 u117 117),(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157)⟩,⟨(R Z2612 u116 116),(R Z6762 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,(R Z4299 u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4935,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z948 84),Z5519,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1803,(R Z6132 u28 28),Z1803,Z1803⟩,⟨(R u121 Z2955 121),Z6976,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z5215,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z1145 7),Z5632,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z6410 u28 28),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨Z3318,(R Z7452 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z574 76),Z5324,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1336 u94 94),Z5777,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2423 u43 43),Z6606,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3645,(R Z7755 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z758,(R (R Z5422 u43 43) u107 107),Z758,Z758⟩,⟨Z1580,Z5962,Z1580,Z1580⟩,⟨Z2668,Z6810,Z2668,Z2668⟩,Z4413⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4976,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1017 84),(R (R Z5552 u43 43) u107 107),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1871,Z6192,Z1871,Z1871⟩,⟨(R u57 Z3020 57),Z7026,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R (R Z5249 u43 43) u100 100) u107 107),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1184,(R (R Z5668 u100 100) u117 117),Z1184,Z1184⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6456 u28 28),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3373,(R Z7562 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u76 Z591 76),(R Z5348 u117 117),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1379,(R (R Z5800 u43 43) u107 107),Z1379,Z1379⟩,⟨Z2487,Z6690,Z2487,Z2487⟩,⟨Z3868,(R Z7792 u116 116),Z3868,Z3868⟩⟩,⟨⟨Z798,(R Z5446 u100 100),Z798,Z798⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6002,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z6845 u28 28),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,(R Z4494 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4613 u43 43) u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z864,(R (R Z5478 u43 43) u107 107),Z864,Z864⟩,⟨(R u65 Z1692 65),Z6052,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2874 u117 117),(R Z6881 u116 116),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u102 Z289 102),Z5019,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R (R Z1073 u69 69) u117 117),(R Z5588 u100 100),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6318,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R Z3121 u116 116),(R Z7172 u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R Z462 u12 12),Z5285,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u84 Z1226 84),(R Z5695 u100 100),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u76 Z2287 76),Z6518,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3469,(R Z7643 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u77 (R Z651 u69 69) 77),(R (R Z5383 u43 43) u107 107),(R u77 (R Z651 u69 69) 77),(R u77 (R Z651 u69 69) 77)⟩,⟨(R u84 Z1431 84),Z5829,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2560,Z6735,Z2560,Z2560⟩,⟨Z4226,(R Z7851 u116 116),Z4226,Z4226⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4674,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z908,Z5500,Z908,Z908⟩,⟨(R u102 Z1756 102),Z6100,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u57 Z2940 57),Z6900,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z316 7),Z5049,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1123 u94 94),(R (R Z5617 u43 43) u107 107),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2018 71),Z6370,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),Z7404,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z485,Z5305,Z485,Z485⟩,⟨(R u121 Z1276 121),Z5763,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2384 126),(R Z6566 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3546,(R Z7735 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z723 7),(R Z5404 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u77 Z1487 77),Z5855,(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨Z2623,Z6784,Z2623,Z2623⟩,Z4307⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4948 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z958,(R Z5525 u100 100),Z958,Z958⟩,⟨(R (R Z1816 u100 100) u107 107),Z6142,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u121 Z2959 121),Z6985,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z337 7),Z5220,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1158 71),(R Z5639 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2093 57),Z6422,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3322,(R Z7466 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u76 Z579 76),Z5333,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1340 u94 94),(R Z5784 u117 117),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6622 u116 116),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3661,(R Z7765 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z774,(R Z5427 u117 117),Z774,Z774⟩,⟨Z1590,Z5974,Z1590,Z1590⟩,⟨Z2674,(R Z6816 u116 116),Z2674,Z2674⟩,Z4439⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4983,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5560,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R Z1893 u38 38),Z6202,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z3033 57),(R Z7105 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z5255 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1198,(R (R (R Z5673 u43 43) u100 100) u107 107),Z1198,Z1198⟩,⟨Z2177,Z6468,Z2177,Z2177⟩,⟨Z3382,(R Z7588 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u76 Z595 76),(R (R (R Z5354 u43 43) u100 100) u107 107),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1388,(R (R Z5805 u43 43) u107 107),Z1388,Z1388⟩,⟨(R u104 Z2495 104),(R Z6704 u116 116),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z4059,(R Z7796 u116 116),Z4059,Z4059⟩⟩,⟨⟨(R u76 Z803 76),(R (R Z5450 u100 100) u117 117),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1639,Z6014,Z1639,Z1639⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6849,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,(R (R Z4554 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4622,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z887 u20 20),Z5483,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1700 65),Z6060,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2878,Z6887,Z2878,Z2878⟩⟩,⟨⟨(R u102 Z293 102),(R (R (R Z5025 u43 43) u107 107) u117 117),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1077,(R Z5592 u100 100),Z1077,Z1077⟩,⟨Z1977,Z6334,Z1977,Z1977⟩,⟨(R u126 Z3195 126),Z7220,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u76 Z470 76),Z5290,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1235,(R Z5700 u100 100),Z1235,Z1235⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6528 u116 116),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3489,Z7653,Z3489,Z3489⟩⟩,⟨⟨(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142),(R (R Z5387 u43 43) u107 107),(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142)⟩,⟨(R u76 Z1436 76),Z5835,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6744,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z4247⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4686,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z917,Z5506,Z917,Z917⟩,⟨Z1765,Z6114,Z1765,Z1765⟩,⟨(R u57 Z2947 57),Z6939,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z321 71),Z5198,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1128 u94 94),(R (R (R Z5621 u43 43) u107 107) u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2023 71),Z6380,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3301 126),(R Z7421 u116 116),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R Z514 u12 12),Z5314,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1282,Z5768,Z1282,Z1282⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6580,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3611,(R Z7741 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u71 Z739 71),Z5409,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1554,(R Z5863 u117 117),Z1554,Z1554⟩,⟨Z2658,Z6790,Z2658,Z2658⟩,(R (R Z4334 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4958,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z999 84),(R Z5529 u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1822,(R Z6162 u116 116),Z1822,Z1822⟩,⟨(R u121 Z2963 121),Z7003,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z361 71),Z5233,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1167 71),Z5645,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2126 121),Z6440,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3326,(R Z7491 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z583 76),Z5338,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R Z1363 u28 28) u155 155),(R (R Z5791 u43 43) u107 107),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2454,Z6644,Z2454,Z2454⟩,⟨Z3754,Z7772,Z3754,Z3754⟩⟩,⟨⟨Z782,(R (R Z5434 u43 43) u107 107),Z782,Z782⟩,⟨(R Z1602 u127 127),Z5984,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2683,Z6831,Z2683,Z2683⟩,(R Z4454 u117 117)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R (R Z4993 u43 43) u100 100) u107 107),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1027,Z5566,Z1027,Z1027⟩,⟨(R u102 Z1899 102),Z6218,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z3069 u107 107) u127 127),Z7137,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z5270,(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R Z1207 u20 20),(R (R (R Z5677 u43 43) u100 100) u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2187,(R Z6486 u116 116),Z2187,Z2187⟩,⟨Z3388,(R Z7593 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u77 Z626 77),(R Z5358 u100 100),(R u77 Z626 77),(R u77 Z626 77)⟩,⟨Z1392,(R (R (R Z5811 u43 43) u107 107) u117 117),Z1392,Z1392⟩,⟨Z2503,Z6713,Z2503,Z2503⟩,⟨(R (R Z4086 u43 43) u107 107),Z7802,(R (R Z4086 u43 43) u107 107),(R (R Z4086 u43 43) u107 107)⟩⟩,⟨⟨(R u1 Z817 1),Z5465,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1651,(R Z6022 u116 116),Z1651,Z1651⟩,⟨(R u63 Z2830 63),Z6857,(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z4579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4642,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z897,Z5488,Z897,Z897⟩,⟨Z1706,Z6068,Z1706,Z1706⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R Z6891 u28 28),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z306 7),(R Z5032 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5596 u100 100),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1995 7),Z6348,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3201 126),(R Z7256 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z477 76),Z5295,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u57 Z1245 57),(R (R Z5753 u43 43) u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u77 Z2330 77),(R Z6542 u28 28),(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3503,(R Z7690 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u77 Z680 77),Z5394,(R u77 Z680 77),(R u77 Z680 77)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5841,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R Z2607 u116 116),Z6751,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z4286⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4710 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z942 u20 20),Z5513,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1788,Z6124,Z1788,Z1788⟩,⟨(R u121 Z2951 121),(R Z6961 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z329 71),Z5206,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1137 7),Z5626,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z6396 u116 116),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u126 Z3305 126),(R Z7442 u116 116),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R Z519 u43 43),Z5320,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5772,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u63 Z2404 63),(R Z6596 u116 116),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3635,(R Z7750 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u77 (R u71 Z746 71) 77),Z5415,(R u77 (R u71 Z746 71) 77),(R u77 (R u71 Z746 71) 77)⟩,⟨(R u63 Z1562 63),Z5954,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R Z2663 u116 116),Z6799,(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R (R Z4387 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4967 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1007 84),(R Z5547 u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1832,Z6176,Z1832,Z1832⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7018,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),Z5239,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5663 u43 43) u100 100) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2140,Z6448,Z2140,Z2140⟩,⟨Z3355,(R (R Z7529 u28 28) u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z587 76),Z5344,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1372,(R (R Z5796 u43 43) u107 107),Z1372,Z1372⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z6652,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3824,(R Z7780 u116 116),Z3824,Z3824⟩⟩,⟨⟨(R u76 Z791 76),(R Z5439 u117 117),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1606,(R Z5992 u28 28),Z1606,Z1606⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z6837 u116 116),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,(R Z4474 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4998 u100 100) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1046,Z5574,Z1046,Z1046⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6232,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7150 u116 116),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z5274,(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨(R u84 Z1215 84),(R Z5685 u100 100),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2254,(R Z6496 u28 28),Z2254,Z2254⟩,⟨Z3415,Z7598,Z3415,Z3415⟩⟩,⟨⟨(R u77 Z632 77),(R (R Z5373 u43 43) u107 107),(R u77 Z632 77),(R u77 Z632 77)⟩,⟨(R u76 Z1423 76),(R Z5819 u117 117),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u57 Z2518 57),Z6720,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z4099,Z7819,Z4099,Z4099⟩⟩,⟨⟨(R u65 Z845 65),(R Z5469 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1655 u94 94),Z6030,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u63 Z2840 63),Z6863,(R u63 Z2840 63),(R u63 Z2840 63)⟩,(R (R Z4591 u43 43) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30994 ok30994)
