import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s14043 : Store4 := (node (node (node (node (node (lf 90117) (lf 55531042086981) (lf 1941725) (lf 1035951066443415606)) (node (lf 81605370723245044590002182) (lf 1695823) (lf 131948912001035) (lf 9150612004428334268512)) (node (lf 10470252690) (lf 1777877) (lf 1117019159478976536) (lf 134703463465030)) (node (lf 24741830492172) (lf 66528037642343) (lf 9150638997438796218412) (lf 24741830492172))) (node (node (lf 2483101701) (lf 1468229558850871302) (lf 3244303) (lf 1117012562409111610)) (node (lf 11879456905) (lf 12396716473473078771728) (lf 94561624227864) (lf 134699301502984)) (node (lf 6375596055) (lf 14832853197) (lf 1026906483658768412) (lf 5534689831825006821388)) (node (lf 16174686381) (lf 15906726093) (lf 8412634130898297126964) (lf 16174686381))) (node (node (lf 581639) (lf 118761216065732) (lf 3309873) (lf 9150611993433217990732)) (node (lf 1220629) (lf 14698586323) (lf 116553870131224) (lf 1103473178103300116)) (node (lf 12013887651) (lf 123709823778976) (lf 8855446047466539712540) (lf 765688909446594572)) (node (lf 3557179428) (lf 62129454063665) (lf 8634085131775761973300) (lf 3557179428))) (node (node (lf 42334217805837) (lf 1679437) (lf 3285391) (lf 8855473099850629562452)) (node (lf 954862087519248530) (lf 9003002018649834406036) (lf 981901273039798296) (lf 134703462531108)) (node (lf 12349390984) (lf 57731139264549) (lf 1035922479140749356) (lf 12349390984)) (node (lf 32438948806682) (lf 134155586912434) (lf 1026932871938015286) (lf 32438948806682)))) (node (node (node (lf 286731) (lf 14295802051) (lf 3252619) (lf 1053967664244621366)) (node (lf 3288473613) (lf 5302214727) (lf 1026943867054456843) (lf 9150666047623862812768)) (node (lf 17594132414484) (lf 2040025) (lf 8855211860285916020764) (lf 1103500669115629636)) (node (lf 129753983303820) (lf 1925227) (lf 1008905279020384308) (lf 129753983303820))) (node (node (lf 4630683653) (lf 1892551) (lf 3227927) (lf 1117019159478976570)) (node (lf 14027202705) (lf 15101206733) (lf 1080958476085461016) (lf 1103492968507588616)) (node (lf 10805813393) (lf 15101304989) (lf 1116978477548388380) (lf 6124985642184786214924)) (node (lf 1974449) (lf 16175177901) (lf 8265096207105371308084) (lf 1974449))) (node (node (lf 1630343) (lf 118761216049288) (lf 3162439) (lf 9150666036628746534988)) (node (lf 29139004497941) (lf 1728707) (lf 128649974431768) (lf 1103489670777962516)) (node (lf 55528894275589) (lf 6913040483) (lf 8855473069064303984668) (lf 909808493555646484)) (node (lf 134152768102578) (lf 974947) (lf 8855464075059188760628) (lf 134152768102578))) (node (node (lf 112710479126669) (lf 43985633099788) (lf 125351036649483) (lf 9150666041026793046100)) (node (lf 10256524826167014998022) (lf 14564253847) (lf 1053958868151468056) (lf 1103500667102363686)) (node (lf 58827831894059) (lf 55531914428452) (lf 9150503889449974857772) (lf 58827831894059)) (node (lf 12416589985) (lf 2007221) (lf 1008922871206674486) (lf 12416589985)))) (node (node (node (lf 1204357) (lf 15369674949) (lf 3178761) (lf 1080990361923141686)) (node (lf 3288604689) (lf 14027448519) (lf 85765531074584) (lf 8855491123045232099428)) (node (lf 990879889489084564) (lf 50033282596890) (lf 8264952078723155656732) (lf 134703462809670)) (node (lf 3154468903) (lf 58830449360938) (lf 1080962874132054068) (lf 3154468903))) (node (node (lf 13221568645) (lf 13356277897) (lf 3195173) (lf 8412670172889455689804)) (node (lf 10134659219) (lf 16175079633) (lf 1008905279020367896) (lf 1103463281961631756)) (node (lf 123156108116112) (lf 1576312102422429726) (lf 8486457122796149047324) (lf 7231790286609372577804)) (node (lf 3691421747) (lf 1974507) (lf 9150539922645040398388) (lf 3691421747))) (node (node (lf 1188963496369373188) (lf 58829979623499) (lf 3178833) (lf 8486511196778003169364)) (node (lf 46732801187861) (lf 48933972369429) (lf 123151745237016) (lf 1103489670912180246)) (node (lf 10847144907794593103878) (lf 15504023779) (lf 7822230229749414133804) (lf 7674611227969055965204)) (node (lf 64874877435942) (lf 811059) (lf 9150639001836842729524) (lf 64874877435942))) (node (node (lf 918828891648401540) (lf 114912724082829) (lf 1053941277911760948) (lf 8855464095949909688410)) (node (lf 18143619768329) (lf 14497136790) (lf 1026943867054456856) (lf 134701583761450)) (node (lf 11544125602) (lf 134156258156740) (lf 8855392013067104190508) (lf 11544125602)) (node (lf 5033746499) (lf 2039929) (lf 1080980466318344246) (lf 5033746499)))) (node (node (node (lf 1335443) (lf 125908377182341) (lf 3293449) (lf 1117004865827602490)) (node (lf 10805715085) (lf 1695943) (lf 1026906483658555416) (lf 9150639029324633423974)) (node (lf 2214846487) (lf 990912328639266970) (lf 8855247889082935050268) (lf 134704133898320)) (node (lf 1369155862660497424) (lf 15772246187) (lf 1026919677798334516) (lf 1369155862660497424))) (node (node (lf 882786900221427845) (lf 14564335813) (lf 3244331) (lf 9150566957436944203852)) (node (lf 10403111059) (lf 1728595) (lf 1080962874132037656) (lf 134702523580428)) (node (lf 3422855203) (lf 53332622901280) (lf 9150566931048665137180) (lf 7969660049559096819724)) (node (lf 12148170915) (lf 15772475599) (lf 8855419039062914973748) (lf 12148170915))) (node (node (lf 221195) (lf 981897982156300482) (lf 3318163) (lf 8634103163766457532500)) (node (lf 117110136348821) (lf 46734747664404) (lf 136347495383064) (lf 134701583253540)) (node (lf 12416508041) (lf 15772475619) (lf 9150395803058917769260) (lf 972878684514615316)) (node (lf 1515701) (lf 2007251) (lf 125351036928054) (lf 1515701))) (node (node (lf 647179) (lf 8707854109071898132676) (lf 125351036895239) (lf 9150639022727563657306)) (node (lf 1269787) (lf 53332287332377) (lf 1035953265466703896) (lf 1103496269726875696)) (node (lf 26941055131685) (lf 15503777959) (lf 8486529189186280128556) (lf 26941055131685)) (node (lf 13624729795) (lf 8121024600) (lf 1053962166686400566) (lf 13624729795))))) (node (node (node (node (lf 286725) (lf 11953868503918561476612) (lf 16376496348) (lf 1080987063388209206)) (node (lf 1695889) (lf 5436465227) (lf 136347495383051) (lf 8855473106447699329120)) (node (lf 14631002258) (lf 16711885013) (lf 1080992560946429976) (lf 134704134553680)) (node (lf 96768634470540) (lf 66528037642341) (lf 9150666019036560490540) (lf 96768634470540))) (node (node (lf 4630585349) (lf 12027736546106338197510) (lf 3260687) (lf 1026943867054456890)) (node (lf 14026940553) (lf 14027448525) (lf 954857684640038936) (lf 1103478674856214536)) (node (lf 1318945) (lf 14832853149) (lf 1035913683047727132) (lf 5682263784414951669772)) (node (lf 11879686289) (lf 15906726061) (lf 8855355988668131672116) (lf 11879686289))) (node (node (lf 1122439) (lf 114362498449544) (lf 3350935) (lf 8855473095452583051340)) (node (lf 29138736029715) (lf 14295916739) (lf 123151745204248) (lf 1103475377126588436)) (node (lf 15235113123) (lf 123709555343520) (lf 8486529180390187106332) (lf 792710507210866700)) (node (lf 3557179412) (lf 7584153680) (lf 8855446060660679245876) (lf 3557179412))) (node (node (lf 80999653353768227677749252) (lf 44535388921925) (lf 3252619) (lf 9150621005030519259220)) (node (lf 954862087049461892) (lf 9002984002601856041108) (lf 1008922871206674456) (lf 134704133701668)) (node (lf 12349472904) (lf 57731139018789) (lf 1080958476085542956) (lf 12349472904)) (node (lf 1515697) (lf 2040053) (lf 1035940071326974006) (lf 1515697)))) (node (node (node (lf 548875) (lf 15369543875) (lf 3260675) (lf 1080989262411497526)) (node (lf 2214731785) (lf 6375989323) (lf 1035951068658057312) (lf 8634112179761805312100)) (node (lf 17594132365324) (lf 15101272277) (lf 9150359765465805717532) (lf 134703328591940)) (node (lf 129754184654988) (lf 7181451338) (lf 1026919677798301748) (lf 129754184654988))) (node (node (lf 4630814725) (lf 15503843527) (lf 3277079) (lf 1117021358502264890)) (node (lf 7674638256168252833928) (lf 16174948557) (lf 1116987273641295896) (lf 1103496267042521096)) (node (lf 123705863938193) (lf 14832804045) (lf 8265060165114212745244) (lf 6272559594774731063308)) (node (lf 16174686353) (lf 15906676941) (lf 8412670159695316156468) (lf 16174686353))) (node (node (lf 9739988966106397196292) (lf 1663051) (lf 3227975) (lf 8412697198885266473044)) (node (lf 46731190542357) (lf 1728659) (lf 131948911968280) (lf 1103490770289606676)) (node (lf 10773132750418740527108) (lf 7181475939) (lf 9150620974244193681436) (lf 936830091722522644)) (node (lf 134152566751380) (lf 974931) (lf 9150611980239078457396) (lf 134152566751380))) (node (node (lf 112711552868493) (lf 42336164282380) (lf 136347495104519) (lf 8412724223781565628506)) (node (lf 10134634630) (lf 14497235142) (lf 1080980466318344216) (lf 134701315325990)) (node (lf 90067113590792198824411146) (lf 134156258156770) (lf 8265096202707324796972) (lf 90067113590792198824411146)) (node (lf 12349472928) (lf 8121147495) (lf 1026937269984591926) (lf 12349472928)))) (node (node (node (lf 1335429) (lf 14295801989) (lf 3211529) (lf 1117019159478976566)) (node (lf 5436088337) (lf 1712335) (lf 85765799510040) (lf 9150639028225121796196)) (node (lf 990879889489084556) (lf 120960977617098) (lf 8412526031313100505116) (lf 1103496271471706186)) (node (lf 1450033) (lf 15906726091) (lf 1116991671687888948) (lf 1450033))) (node (node (lf 10000375941) (lf 14564335815) (lf 3162407) (lf 8486457149184428113996)) (node (lf 10403094675) (lf 15101206673) (lf 1026919677798285336) (lf 134699569938444)) (node (lf 1335331) (lf 1843297) (lf 8855392004271011168284) (lf 7305577262904345001996)) (node (lf 3959857203) (lf 1974503) (lf 8412697181293080428596) (lf 3959857203))) (node (node (lf 1188963496839159814) (lf 58829979607107) (lf 3244369) (lf 8855446078252865290324)) (node (lf 117108525670547) (lf 48933972254741) (lf 125351036928024) (lf 134700241584150)) (node (lf 15503515811) (lf 15772459235) (lf 8264952087519248678956) (lf 7231916391796985692180)) (node (lf 64874877435926) (lf 679987) (lf 9150666023434607001652) (lf 64874877435926))) (node (node (lf 918828892453732493) (lf 112713566560397) (lf 1116991671687872519) (lf 9150612001129799385178)) (node (lf 48930482233367) (lf 14094483606) (lf 1035951066443415576) (lf 134702523875376)) (node (lf 128654404575394) (lf 1892455) (lf 9150539918246993887276) (lf 128654404575394)) (node (lf 5570617411) (lf 66528440295513) (lf 1117009263874179126) (lf 5570617411)))) (node (node (node (lf 1597587) (lf 8412670172895966150788) (lf 3326217) (lf 1008922871206674490)) (node (lf 11879456909) (lf 1712209) (lf 1035913683047514136) (lf 9150666050922397696102)) (node (lf 6375612447) (lf 120410617757850) (lf 9150395794262824747036) (lf 134704670769240)) (node (lf 1369155862660481040) (lf 1062978719843958954) (lf 1053941275965210676) (lf 1369155862660481040))) (node (node (lf 73735) (lf 14027366537) (lf 3178801) (lf 9150593979034708475980)) (node (lf 12013723795) (lf 6107603027) (lf 1116991671687872536) (lf 1103496267310956556)) (node (lf 11476983971) (lf 53332220182560) (lf 8412724189696705167388) (lf 666609716973174796)) (node (lf 12148170899) (lf 1925327) (lf 9150566944242804670516) (lf 12148170899))) (node (node (lf 352267) (lf 1053955576194228418) (lf 3178857) (lf 8855464092651374805076)) (node (lf 117110136283269) (lf 48384216432660) (lf 954875276826345496) (lf 134701985955876)) (node (lf 12416589961) (lf 15504007331) (lf 954857684640120876) (lf 93465468026916)) (node (lf 3959832618) (lf 1859795) (lf 131948912001078) (lf 3959832618))) (node (node (lf 385055) (lf 8707854109071898132620) (lf 125351036895243) (lf 9150666044325327929434)) (node (lf 32437673631771) (lf 66526426865689) (lf 1080989262411497496) (lf 1103500667773452336)) (node (lf 26941055131661) (lf 127008761233574) (lf 9150611975841031946284) (lf 26941055131661)) (node (lf 14161633475) (lf 16712106200) (lf 1080983764853276726) (lf 14161633475))))) (node (node (node (node (lf 548869) (lf 11953940561512599404548) (lf 3162371) (lf 1117015860944044086)) (node (lf 13825605766) (lf 5436465223) (lf 1080980466318344203) (lf 9150621011627589025888)) (node (lf 1286173) (lf 1843417) (lf 1117021358502264856) (lf 134704671424600)) (node (lf 129754184655018) (lf 1621357445551800420) (lf 918833285130797108) (lf 129754184655018))) (node (node (lf 2483134469) (lf 1630403) (lf 3293455) (lf 1117015860944044090)) (node (lf 11879587985) (lf 123709085573325) (lf 1008900880973791256) (lf 1103489669972656136)) (node (lf 53328528777241) (lf 15101305045) (lf 1080949679992520732) (lf 5903624713299868942348)) (node (lf 16174686381) (lf 16175177957) (lf 9150503893848021368884) (lf 16174686381))) (node (node (lf 1237127) (lf 118760544960648) (lf 3178821) (lf 9150621000632472748108)) (node (lf 46730922074131) (lf 14295916691) (lf 125351036895256) (lf 1103478675661520916)) (node (lf 29140078338083) (lf 1013430876934635680) (lf 8855464061865049227292) (lf 936849886958714892)) (node (lf 29140413874196) (lf 7583957040) (lf 9150593965840568942644) (lf 29140413874196))) (node (node (lf 81000834017446539126980612) (lf 44535388872717) (lf 3187075) (lf 8855491114249139077204)) (node (lf 954862087519248516) (lf 9003002017000365523092) (lf 1026937269984591896) (lf 134704670638116)) (node (lf 1400875) (lf 57181383442500) (lf 1116987273641377836) (lf 1400875)) (node (lf 1515681) (lf 2007269) (lf 1080976068271767606) (lf 1515681)))) (node (node (node (lf 548899) (lf 14295867589) (lf 3318163) (lf 1117018059967332406)) (node (lf 3288473609) (lf 6375989319) (lf 1080987064931844192) (lf 8855473108646722584676)) (node (lf 88521223348365) (lf 52232909840411) (lf 810733698457960476) (lf 1103496271203270726)) (node (lf 3288719403) (lf 7181451306) (lf 1035926877187260468) (lf 3288719403))) (node (node (lf 9463472261) (lf 14027382981) (lf 3326231) (lf 1117024657037197370)) (node (lf 1204243) (lf 14027432081) (lf 98959670804504) (lf 1103500665089097736)) (node (lf 15100813469) (lf 14832803997) (lf 8265096193911231774748) (lf 6493920523659648335884)) (node (lf 16174686353) (lf 15906676909) (lf 8486457135990288580660) (lf 16174686353))) (node (node (lf 9739988966106397196292) (lf 58829174317131) (lf 3293511) (lf 9150566961834990714964)) (node (lf 46730922074117) (lf 14698569923) (lf 136347495350296) (lf 1103500665894404116)) (node (lf 10773348923200854310916) (lf 7181492323) (lf 9150638988642703196188) (lf 7231889370199221420052)) (node (lf 134152768102548) (lf 974899) (lf 8855473082258443518004) (lf 134152768102548))) (node (node (lf 112711552966797) (lf 43985633050636) (lf 98959670804491) (lf 9150593986731289870426)) (node (lf 18143619768341) (lf 14497235094) (lf 1117009263874179096) (lf 1103478677137915946)) (node (lf 90068884478223274941366282) (lf 134155788370116) (lf 8412670155297269645356) (lf 90068884478223274941366282)) (node (lf 4765294659) (lf 8121147447) (lf 1035944469373550646) (lf 4765294659)))) (node (node (node (lf 1597573) (lf 15369543813) (lf 3227913) (lf 1080992560946430006)) (node (lf 5436219409) (lf 13893198023) (lf 954848888546885656) (lf 9150666049822886068324)) (node (lf 990878240020267148) (lf 120960977617050) (lf 8486313007608072929308) (lf 134703731245130)) (node (lf 1369121227842879504) (lf 15772442827) (lf 954862082686664756) (lf 1369121227842879504))) (node (node (lf 13221601413) (lf 14027382921) (lf 3309863) (lf 8855392030659290234956)) (node (lf 12013707411) (lf 16174948497) (lf 1035926877187244056) (lf 1103475376589717516)) (node (lf 2617548835) (lf 53332690018385) (lf 9150539909450900865052) (lf 7453151215494289850380)) (node (lf 3557187603) (lf 1974479) (lf 8486484157588052852788) (lf 3557187603))) (node (node (lf 1187977) (lf 120410416455883) (lf 3277139) (lf 9150593983432754987092)) (node (lf 117110136283283) (lf 48384216547396) (lf 126450682773528) (lf 1103489671583268896)) (node (lf 126455045701766) (lf 15369789635) (lf 8412526040109193527340) (lf 7453277320681902964756)) (node (lf 531454995955236886) (lf 64877763379250) (lf 116553870164022) (lf 531454995955236886))) (node (node (lf 918828892453707908) (lf 114912724033677) (lf 1116991671687872523) (lf 8855473103149164445786)) (node (lf 48929945346057) (lf 1777753) (lf 1080987063388209176) (lf 1103490772168654896)) (node (lf 15704875170) (lf 57731273252903) (lf 9150566939844758159404) (lf 15704875170)) (node (lf 13624713411) (lf 8121139304) (lf 1026940568519524406) (lf 13624713411)))) (node (node (node (lf 1597603) (lf 1468216364241534982) (lf 3195149) (lf 1080980466318344250)) (node (lf 14026940557) (lf 62128917192781) (lf 1080949679992307736) (lf 9150666053121420951658)) (node (lf 2080595991) (lf 15101305051) (lf 954848888547098652) (lf 16442523742)) (node (lf 1450157) (lf 16175177963) (lf 1116991671687921716) (lf 1450157))) (node (node (lf 188423) (lf 14564237449) (lf 3211569) (lf 8486529206778466173004)) (node (lf 14161207443) (lf 12470404363979179180050) (lf 3892756504) (lf 134699570495500)) (node (lf 12013854883) (lf 123709823844560) (lf 8486511165991677591580) (lf 666609717644263436)) (node (lf 98968060313746) (lf 1892559) (lf 8412724202890844700724) (lf 98968060313746))) (node (node (lf 614411) (lf 1053962173398221003) (lf 3309929) (lf 9150611997831264501844)) (node (lf 810733704834072708) (lf 119311307415701) (lf 1008918473160097816) (lf 16443179044)) (node (lf 12349472934) (lf 8634112179769926238370) (lf 1008900880973873196) (lf 96764002959396)) (node (lf 3959832602) (lf 1859763) (lf 136347495383094) (lf 3959832602))) (node (node (lf 647199) (lf 8707854107422429315212) (lf 131950455947318) (lf 8486529217773582450784)) (node (lf 50031738724379) (lf 66526963769369) (lf 1117018059967332376) (lf 134701986414640)) (node (lf 24741897609229) (lf 62129454243941) (lf 8855473077860397006892) (lf 24741897609229)) (node (lf 15235375299) (lf 2007277) (lf 1117012562409111606) (lf 15235375299))))) (node (node (node (node (lf 155659) (lf 11953940565910645915652) (lf 3187075) (lf 1035953265466703926)) (node (lf 1187857) (lf 6376005711) (lf 1026943869403299936) (lf 9150639026026098540640)) (node (lf 15944730714125) (lf 16711950553) (lf 1117024657037197336) (lf 16443179112)) (node (lf 1062946280693907596) (lf 1621361844068098150) (lf 981883680853508148) (lf 1062946280693907596))) (node (node (lf 2483200005) (lf 1695943) (lf 3162391) (lf 1117018059967332410)) (node (lf 14027071633) (lf 15101206735) (lf 1035922479140667416) (lf 1103490769484300296)) (node (lf 10625473221738958618640) (lf 15101305037) (lf 954848888547131420) (lf 666609713080860684)) (node (lf 1450129) (lf 16175177933) (lf 8043735278220454035508) (lf 1450129))) (node (node (lf 1368199) (lf 118761216065672) (lf 3342661) (lf 9150639015030982262860)) (node (lf 29139004465171) (lf 1794259) (lf 126450682740760) (lf 134702523645972)) (node (lf 55528894341157) (lf 1859683) (lf 9150611967044938924060) (lf 882786895388770324)) (node (lf 3557064724) (lf 132506990543024) (lf 8486529193584326639668) (lf 3557064724))) (node (node (lf 95118293082253) (lf 43985633099844) (lf 3219847) (lf 9150639019429028773972)) (node (lf 1237015) (lf 9003002018649834291348) (lf 1035944469373550616) (lf 16442523684)) (node (lf 58827831877675) (lf 57181383442468) (lf 1116987273641410604) (lf 58827831877675)) (node (lf 1450145) (lf 2007253) (lf 981901273039798326) (lf 1450145)))) (node (node (node (lf 77978150488493595035746308) (lf 15369609413) (lf 3326211) (lf 1053968763756265526)) (node (lf 5435957257) (lf 14027448523) (lf 1117015861950873696) (lf 9150621013826612281444)) (node (lf 121506572181645) (lf 51683154083866) (lf 7822230220953321111580) (lf 1103500669249847366)) (node (lf 3288719399) (lf 7181254698) (lf 1053941275965177908) (lf 3288719399))) (node (node (lf 10000343173) (lf 14564253893) (lf 3277089) (lf 8265096220299510841420)) (node (lf 1812127763) (lf 123709085556881) (lf 98959939239960) (lf 134699302060040)) (node (lf 15100813457) (lf 14832738461) (lf 8412670146501176623132) (lf 828743704692031500)) (node (lf 1466419) (lf 15906480301) (lf 8855392017465150701620) (lf 1466419))) (node (node (lf 1188959098322862084) (lf 58829040083011) (lf 3342663) (lf 8412724220483030745172)) (node (lf 46732801155093) (lf 14698569875) (lf 116553870163992) (lf 134700107366420)) (node (lf 1368103) (lf 7181459491) (lf 9150666010240467468316) (lf 7453250299084138692628)) (node (lf 30239925518358) (lf 811091) (lf 9150620987438333214772) (lf 30239925518358))) (node (node (lf 918820095555379332) (lf 114912724082885) (lf 98959939239947) (lf 8486529214475047567450)) (node (lf 48929945346069) (lf 118761350283414) (lf 1117012562409111576) (lf 1103496269324222506)) (node (lf 129204227498147) (lf 1099008066820260036) (lf 8486457131592242069548) (lf 129204227498147)) (node (lf 5033730115) (lf 7986798647) (lf 1053958868151468086) (lf 5033730115)))) (node (node (node (lf 1204359) (lf 125908377247941) (lf 3260681) (lf 1117024657037197366)) (node (lf 9731940489) (lf 1695947) (lf 1008892084880637976) (lf 8855491124144743727206)) (node (lf 990879889489035404) (lf 120960977551514) (lf 8633886960198017777692) (lf 1103500669920936016)) (node (lf 11216124826914795126800) (lf 15772442795) (lf 1008905279020417076) (lf 11216124826914795126800))) (node (node (lf 13221666949) (lf 14564253833) (lf 3162411) (lf 9150539935839179931724)) (node (lf 14161191059) (lf 8855446076609906966672) (lf 1053941275965161496) (lf 1103478675124649996)) (node (lf 2885984291) (lf 53332689952801) (lf 8265123215508996046876) (lf 7674512144379207122956)) (node (lf 3959873587) (lf 1925351) (lf 8634058110177997701172) (lf 3959873587))) (node (node (lf 106507) (lf 129207314784459) (lf 3277151) (lf 8486529211176512684116)) (node (lf 99516339626117) (lf 48384216547348) (lf 131948912001048) (lf 134700912672800)) (node (lf 12416589991) (lf 15369789603) (lf 8855247897879028072492) (lf 7674638249566820237332)) (node (lf 64874877337622) (lf 2007267) (lf 123151745237046) (lf 64874877337622))) (node (node (lf 385041) (lf 121510062301325) (lf 3892756491) (lf 9150621008329054142554)) (node (lf 48930482233365) (lf 66526963769429) (lf 1117015860944044056) (lf 1103492971191943216)) (node (lf 1417261) (lf 15504007335) (lf 9150593961442522431532) (lf 1417261)) (node (lf 14161584323) (lf 8121139288) (lf 1035947767908483126) (lf 14161584323)))) (node (node (node (lf 873787397950718084) (lf 12027736546106338197510) (lf 3162383) (lf 1117009263874179130)) (node (lf 10805715081) (lf 12396716465226540220432) (lf 1116978477548142616) (lf 1103458883646619656)) (node (lf 6375596059) (lf 14832853205) (lf 1008892084880850972) (lf 5460866824533992112136)) (node (lf 11879686289) (lf 15906726117) (lf 7822338320538517733428) (lf 11879686289))) (node (node (lf 319495) (lf 14564335753) (lf 3244337) (lf 8855464088253328293964)) (node (lf 12013756563) (lf 1745107) (lf 112155286749208) (lf 134700106809364)) (node (lf 15235080355) (lf 123709823844512) (lf 8634085118581622439964) (lf 76972793561100)) (node (lf 1482805) (lf 131957100691662) (lf 8486511179185817124916) (lf 1482805))) (node (node (lf 1155085) (lf 1053962173398212802) (lf 3342697) (lf 8634112170965712289876)) (node (lf 954848892909928580) (lf 9003002018649834406084) (lf 1117004865827602456) (lf 134703328296996)) (node (lf 11812520072) (lf 1876069) (lf 1026915279751790636) (lf 792726999885283370)) (node (lf 3959767066) (lf 1728691) (lf 954875276826345526) (lf 3959767066))) (node (node (lf 647215) (lf 8707854109071898083468) (lf 126450682773515) (lf 8855464099248444571744)) (node (lf 120407060603027) (lf 15101272277) (lf 1080990361923141656) (lf 134703329247300)) (node (lf 26941055082509) (lf 66527500755045) (lf 9150620983040286703660) (lf 26941055082509)) (node (lf 1613893) (lf 2007261) (lf 1026943867054456886) (lf 1613893))))))
set_option maxRecDepth 524288 in
private def p14043 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1f7a437c3a506dd21b61d684028fab07b43ea486b84a209a2434c3ad06e1219e024804710c70d441bd4407880e0542430c2c903fa0f8216ec03704360b74123421984320dba23ec3ed08fa176a407c3050a5f0cf4407876488fb0fac1f688630a5e0fac1f6861108fa17ec1de88610bca0c9c0428865825e0abc1a047d782261e543eb452f879a0c7429787e690c718441db8614908f0bfc41887a7108d21861e4882c8a5f03e40ee449990c2218c24c80cf0a5d218e06480d109c921862598513019616aa42fc34b06c921761e582d690b70ca41a0436786ce0f241fa485982260444019807090af0d441b7485586920d92429c34d071521461058215003d213e01a8074909b0fbc1a683d49097030416b484986920f52423c2bf05d9211610083649087080416a427b865e09ea420c0cf038520fe06881c2907b0c2c16f483b87da0fd241cc1b1106f03240e148358362070a419c401030d20c619282ff0fe120be17b87ec905b09441c5482b85760be406782d6905306740c147e185121f82413c1b701fa077218cc2c70631209617b876290470bdc4094745853a01843a2414382ce076a0a0c14102860f82410c0a9056d207e19087e6903b0174145841e90370fac1fa481987020fd2407c045101d205e1a58368902b1d840af481385760b5a408c73901ea1c82407c04905e1203605380990e6d075e14287dd0441073e0e783cd03ad202e1bc815490130c1c3bf404d882e01323c7c03d0f1d05b60c6813702f205b2403c06104d92016197806d022d200e1a4836690030c9420140e5864a0b7a070c0e5002203823ffc2c105bd1ff61ce84028303051c0c047fb813a01c23fcc1b103811fde18f82c105c11fd610882e3857e0b8a3f9c2fb07ed1fc615f82e084af0c8412b83128fdf06a40f547ed85ae1fae1e583f68fd30b0418947e7858e0c523f2c2ff067d04ae095808488ff0bd41fb41df88fe016402d81de8fc70a74134478d86960e42004c03f089a1e6c3c6879d001205423f0c1f10fbf088c3eec7af009d1f6e01187d9811a013a3ebc329022d1f5601182230f5e01323e9c02d00dd1f4605c80ea8f9f0b1c18947cd8172040213ec3af04f91f2e163831d06251f26182833c8f8f0cb420147c5857e0b7a3e1c35306dd1f0602280848f7f0cac201478786020afc106476f83da087222ec045086d014622e805084ef06cc0ed410f813a043c13b806e88cf06dc0ee44658042013a08ec3a3030902be08e80af01d10aae15583c688c3083c1d5876f06dd10e621c804e88bf1054027445d8822109c074443d811200940bf805780ae10f2211c0570845109601f84248813063c20444078082101a22cc1190f0d087e142821e809f00ec027405180760142026c03b0099019602b806482db016c0b6406380ae018a10ec0410439088e02082228443010411040e9807a03a222bc29d04cd0fee1f183fa883f119420f440588ca1012221c44308bd111e221844688ab116422e42bd88c20af2218c46108ad10be230842e881f119c21842bd88aa0af2007c40f001d102e205800e880b1014007436b87ca0daa0e5c3e903951d9e023876682ab011c0aa42e187ce0b821b8c3e506e10db61f2836c86df0f941b742e787ce0b9a171c3e705c50b7e1f382de85cb0f9c17241cd87d207320e4c3e903911d86023876087f70c241fd47bd875e06123ddc2c706351ee602b808902fe0094031478984520bba150c3c10541108e0bf80890f11054601f81508103108c04047b7860a0d123dac29101091ece14c80848143028404247b185620f1a3d7c44908211e6604e807288c702a4042444b806a01ba210c0810842118c22581f104390ab615680848873105421c4283850600ec3cc421f8076087a204c08d051a0dd420447ad80761eb23bac3370ee9102601d8408883f107c04047ad8102107c2328411009d10962128150809700ec02547ab882a10fa029c03b00a5012e010804a8f5308a41bd47a7816203aa227c443089d1dd604082a10eea107a31ec66f04a218f20b5c05b02d51e9609d81748f470aec17d82d68f4306cc0e1479f836607823cac0b3020510ee0d981dc886f0a4c04240eb808a03aa21ac465086d10562318414824f03c409344338366070220ec4670839103621d8196880f10cc21a8407081a104422687948f3b108404044098102107c21084070812104422587958f2a013a3cdc46308951e660f88222887b018c0ca841d08ce10f23cbc28f010910a62318428888310342204795800a087a213c465084d1e1e01e8021011603c402580810f0e10423c9c4650865112623284488f2302042108409089608723c7c0810842102421480e88f1b103421a478b86960e2a212c435010210342124789832a10ee040843b0f0f119420f420d87ce083419582de8f0b04f409f83e08ef30cbc3bc4783834e07aa3c0c0fd02111dfe1f183fa8efb06b4042477b8032006c1ae4779825201a4089476f87ae1dba101c203001e111423284048eef0fa40ec81c88c8702c406e463f8c7e190c1be83830c89190e324837f0c8518fe320863f070218f2215c461085504c604f81308eeb1194228477387da1dc617e83f68edf0cbc201476d827605c23b5c251071d1da612883108ecf0de43b04765854e0acc042476387da0fda161c2c3058a007a3b0c13b02a9) (q (ReplayFast.packedGroup 6 0x1140f286d692d304b419f481b92c2206c273495f867a029c19f493d87d20f8c25d896110fa12d23e3c135031e0542225c0450e0d09ce139821a812f0914123809704eb09d42254289845a1c2a022c2f512c224f44af828905ea25a402287c70109257e1ff880e927b0bd41f2893d05f625b44af897112f313e44bbc38109f525b617d82f711420dfc278493d85ea0f941f3896d12be07541bf893d0c9d075632882fd09cd03be07781d492eb12ec0a384fc91430bdc17d84f285130f941f183e712e60f8c1f482891142171229ac535019e146a4b8c96d07060dfc4b8493385ee24ca4b9c65d0cd20df4331428987ca0f8c14480cf0a0e0df427e497185f613fa4b6c3e507ce25b44b7c3810706195a4b6c3e507ce25ae32d837f0cc125a61fe88e7856a239a4b3c54105ee14ca022c3d9008a0124177496587b20baa4b1c54b06fa153a4b0c3d911bd257e1ff82b106791f1e1ec822705d513d615a83c685130f8c1f48501019e173a04bc09d012e091a105c20b09e20ecc27a83fb051213da243c3e70f8d0d9e0a3836685130e0c144432b828e10ca105c351090e257c19584b106da082c0e4432b86a20fec27b84c303620fb4195495f86a20fec27b84c307da076425881b1065708a41bd81d1829e074210ac1ff04d9082e10a820b12990a2641d84c2842f0cac10b82de83f70b1c0fd400d811a0f04006404b8512012a4a9c3830a8522661f3831f08051fc601689528c870afc3f882df006e190a43fc03705bd21d61d6887687570eac1b842e5865a0b923d5c375001102d605a80dc85131eac0ca422383e20a241114425851e23fa0ccc061095503b6076872e801b06340cc400b805e038a004c0090446002c0068424807b00f401f81d48ad70bd43b144a5857e08a418082ea894715ac25282f7094521be2b9857705f212aa2b5c2fd05f615aa433c2cb05dd206614882ea881707bc015840a891f0a143b7448d851207c410e448b842221ba243c3fb091e219c24684871032122a433c047008606a40af448787f6123c024804510fe219c43a848705ea0ecc44c848c929705940c2408980da252a012c089004903fe19180fe92bb0eb447947ff863e1ffa4adc7dd0439029e053843692b304bc0424957876a021212ac2550625255615d82d781960b5a4a9c09700e118be01b80e2859f0bf431740ff81fe0b3a20fc1670f3d001e0748007083d253e17b84ce84b3253c2ac41fb83f609624a8c1b30285253e2ce81670ba125360dc81bb003d0dae163836a81a70cb4161801f01a60b8213dc06d04f502d605a80b707c1252e197827c86d70c8c189435386a60e8c1b5494980ce044a095c12b010a019c3eb42cf859e0c524a3c06d031125161948402830f019c0d1818692870dfc1c185cc8fdf07643f742af8b06051c2e942a5855e0a940424941865a0b8249fc7630be924f617e84e49223162c3b182fd0965232e18088cb0fe10d6e1ad8910894f21f4253493b8ee6163a49cc32d126f0c043f8493584520902499c2fb09e924c641d85e89007051c401492f81f20442496c29d067524ae17c80cf114924a60b282ad86960e32151c2a30559249e02487b2924b089c1df4923828e0702490c0cf1069247e0888113123b00cc071491b85f61d8a484c909006a045248cc21506d9245e3b1859085a30b4442649158452091a489c835099924460a9837a921f0bec476490d880a1114102490b86a21ea2484c111022a0264038476985761da216ac3f707960b52133c25104cd241e1f683eb0bd924161a6838c86070c0c3bf490384222252480c3e5074a100a47fc1f504b5225615f832d112923161d588c4862303e418848fd853a018413448fb86a20db247cc0c10fe123de2fe88dd0ae923d6060883490f321e41fb48f386ae0daa40bc1ff102d23c641a876301820bd417048ef904a162a476c0cf0fd923ae17b85fe87a70f4c0e248e9906a1832473c1ab078d23961f5858c91c70bdc2df48e18ec6143246fc22905d50b4616881c291bb051c3fc426b80c209aa0d0c1a10309236e068882e91b321441b841fd83fa096a46bc28f04b5228e06882d991460b6246ac0d10fd9234e0fc829504b5234606087a0919f03e43cf48cd8592007a465c0c10385232600d801501c5231e0ff82d4917f03443d041fd83fa22fa40cc3eb1031231610788569187150417b88c18ec6149245fc1f506dd22f643c83f491770aec45548b986920df41b248b785760b6245ac0eb05e51e8e06587a2916708a444448b1833a062a457c7630a4122b606888349157034416b48a987d60fda453c0d105b5229616b88a387a6070a450c2f705f212ea3ebc3290fad015e044805690fb0dfc40d41d7811e075a012c02510f90aae1d382aa907b0c9441e427f865e09fa401c37d1005227e0ec81cc821f00cc087489d84ba096c16081f505c91f1618087c49137016402d879e90b704b442d489987060fe244bc4010f91225618082de91270d4c1cf836a91230a5c1cc83be880f000c203488f8402205a446c201100d1f4e04b87d2911704ec0b94889858e0baa443c32f022d221617a83f891070304418488187b20bca43fc049008e0dea43ec17f00c921ee0a381c690f30f340e1487786a20daa43ac3db05dd21ce19587f090e3002c111427f875e01b413f47df85760b52001c00d0006) (ReplayFast.packedGroup 6 0x2603c873700a201043998009000e1c7c17487390e760cd40298453014d003602880410e660124004800d0e52063c003871f012200ec03e879d00ba1cd414a808480fb001c38f800900f21cdc20a807d0e620104399822f00a501f6011875280f3010439980490f69014639d80410e660124143828b0e6e1e5c39a4041808201f40284041800e1c7c0048091001a1ca40c7804080a300240068729031e001c38f809100a20dcc437840680a300240068729000e1c7c39e837503be102439d4041930a101a006c00d0e6e011c21b400d808e0024042800d05321ccc0208154801b1cf4006822b0e6500361b980070e3e00241e08091052e0ee439a8283089a1104006819b0e5605dc44540098e5a1cf4040800906ea249c3994009800e1c7c00480470092022c39487330e4e04d4010804f082211243c9815100fe0882004c0070e3e002439b808501260a6414b8733032e1cd2003c74d000e1cdc0518043086d001e028800700f61c82003c18f01221cf404f87250232001c39982850f55001e05e8007013e1c9408c818f007e1cf41e0809108521cea003c09f0e4a04640c7803f01221cf403c82370e7203cc00382a0817b027c39283370e75010614b87350e7607c402e804101260a0409d872b031a261c3c840ad810e013a029c0910002105402980eb1021029e150873c81430404391408b81161c9404881e90e5901ee00080ea80730e8c0c54017845a1cc438f803b00921ca420680170e6a002439687db08220124004872d0122029c392873b0236207200bc0010d6207e40248009045a0a440af8039003e0a8c09f813d03f60f82004c0a9086d0006000873310de1cec0048729002e1c8409080010e6601ec0ab872d0e5e02440ac871f0e4e0084027841b01421eb4227837310e10026004872d017a02b40f38724817b006402d805d0e5602f439a40ad80121cb40c880170e42048403d80ad0f1e03c4076815b0e3d002604880170e420484000873300f6261400440bd873205d205cc1e30e59014609b87288003000439b82350e3e08b439880230466005c4088721015a1cec090805080031cec04982cb002e1c84090828700021c7c11b82ec8003005c390807b015a02e407480010f1d02e600b872101e21cbc0f28724814301ec3b0872b00b61eb2026c1210e7500062158001009902060ab8728802f005c10e8085010e0284394803f01721c8c02c80bd017601ec00d86b107c21cec08f81d70e6a0a2c18683310101075e1ca81d6843b087414c8732843b02843948191050200fc05c872300b201ec14b873b0e6a047c21041d784be096c19083148323005c043809303ad028635880bd017600641bb815480f70064358819102aa01ec39080bb017a0dda03dc017014200640c88155077202141b984310e6601fc03d80ad043a015438f80e901e20884392844f0836118e4c18726843b00640c8815506e610c4399807f043910c60c88019101502860c8801902aa0ef40c88017003202140ba872b031a1cb421880a10e4d10c60d583be86ef0ddc1f041918e52063c3968431002e02140c8872b0032068c0b844318e5206443958019077605d2206c29308c50cc621883308127023c049840c885b05040ba409181220234206c725013e1c7a10ec42d089e08820abc1570e5d01de03f807703e21c9c010895a832f1f840108726813f027c09bc1590e5d027e04f8739026e08dc39941378e521cbc0ad81370e59027e04f8043032e075e21b8736832f1cf404f8043043a1ecc3994137813e010c053873713120212050c05b06f21ccc020873d010e020c09b871f0146027c05087370e4a1cb414283c1031a05e4363840c826f04dc1bc87330e7a0dcc04380830042013c3f084110826106439a843503ae103c220872d031a05e40b6814d032e0e244b683c103ea1cdc137825a83af02a439b802106e60de40eb87328eeb0a1c39d404b831a05e4025445188921d9c3b0873306e60882214c2870ee9001e22984510852001a050c0430141118e0c784630e5926260c78095052e1cec39a805d050a0104246879b0f3a261e090811f0e421f44391498586ea1cf24c1c09f101a1c7c4c0c0210ea521be146873a83d307a43974753811e013a10ec09f008608740f88735052e021210ec285043a1e6c22982850e760cd4150874d8e5a056c39742a1812a0a823a3c731084b09bc21246c782361cea24bc495092e0bdc24f453185f60bf432741a187520682251c7470e9a05e43a941278116049a225c6c708961c12139c4a310dd00d601a83e507ce07d41394515893614c4067851492ff0c8c18c48578422215c20087c490f3032443c497d875a22c24bdc3dd06d925c60ac837a92db1c9c1b18730803b007400d81bc92030cb44804219875a08620c4c189013601ba4b0c1b5018e070a49ec4f7053a137a144c2890b61206e1fe83c68b8f0dfc27f44f39286171c1c085c8851308042d240f7811e023437c4045808a0bd41ff83e507b203dc169881b019e24f417b84f309e20bac144833c89e703dc02282d31036033c49e82f705ea0ffc1ec82eb12c20a2419e887d09e524f61f182f507ca13f44b088550a01065604a819490370bd41f283e307d2206c2e5896110aa173a40dc3e905ea0f9417d893d096503de02282f507c60f9c07b881b09d903de02280f70e0e))) (q (ReplayFast.packedGroup 6 0x1fe41b8c6030be20bdc1b844378ec60bd406a44318b5e20942e142a38c060a8c2f8442d8ec60bd421842df886e0b7c2ab85a30b9210b42d742df83621fe416f814706c614244518570886f182c2b182e10a4a22342f2443191ea21ca216c88d0a3103c613a80f085bf196c41f854481e30b7c43480f112f90b7e05e83b507ce0afc2168431033a0b7c200818488631e1c15f830104520ef41778821056e02744198642885f02f419843b585e20e0c05a82f1073f0e0c3b183b485e302f419880bd073d0ace1598229060a1174178442b870602d21dac5ff0bd6162c46d85208547236c292428f854619fa00ac31f02020a3c00a42e18be20e0c2f541f786020b8a0d6c1f705d506ae1f6813187d6181a069c761030902f60d68131052a0ad40d58055065a0f9c18082bf0f8a0b8410480bd01a5037e24580df076a0f6c18087c105d904c615583b303d204c40d6842108020b7e1f38301057e24dc16f808a8843239c14a41ad835a0aae06f8294835b07a41d98041052a06b4155842083d30ac41da81e888430fdc1e583ed07d6241c21085e288530fb447244219086181a20bc4c305f617a2020c04106fe02d220ac67d05fa13e2206c8e30b59102630082f70bd902d629880b482631fbc0ec81310352058a07fc2c701fe22d2148c3df05d5035e0e481cd01ae0a42183c799060d101e28688ed09210e3e3c5838f02ce1762135c1ff04d50f4e3b1861087a31d8c30341eb8cc207ac34143b9875e079a1d5c5630bca201c292439f8ec616441c9c4cb10f21492037c16700dd0dde0708000820f041c042437181a20f4c45542d591f607fc16a435d810a0a643c143558fe612ca1a0c7630c150cf6020838106610c2e108830a866f11fc00b430b8616035219ac0cf105d0cc6499865305fa13aa188c5a3014a09442dc41eb91b6152206ac36d06e20f6c0f5405186da01441aa835701a90c3e1828914860f213c3f8824885ff1fac42142e98c7a1a2a05ac4f105ee1392038c0f9103d004600880708117022c05a427b86d61f343dd41e984f6021409781e885c3084c124802f05cd036e18983ff07c1035606d80d485bf21fc17042cf87ee032c42e40d581aa007a161c90f0cb50a9633f83810cf90a8e2a2865b11b61722150c07b07c107ae20082de835f0494496419191ea20c2072c2ff01c9042e0ec819d0eee07340f581af0182048c0ed810b02ca06420cfc19f01090a7e19687f705c20b14081811481430e4c1b540438086028203dc04300f50a660218958852b010c4ab405d80860172069c04301a50a46021894c8517010c152412b808604aa143c04305450a06021885084f7010c3be40858086021213ac0430ec9007e021801e84bf010c1614257875e100a115c043077a0212044c06d011204541258310844303e40b2879e80970674025420d875e251a086c1b707da0f5206ec3a3080501be0ed83d10719011e037810d01ba038405b820c8087010c0f182208087011c021815e809701b40254221808e010c0b040998422026210ec1291291085e19682e6841f154c17b8550801b00340c141fb87fe0cf20fcc061000107c6100826c83d31ec4200834083cf0f9c3df40318062086a0ebc2c705d90756024849d01a212e20e2c57f0b060df42bd40158202096c00a889c832f033c409419180be060a0c7c20f0131055e3e981828243055c09084ae82af0324065859481cb0afc072415182a214d406580c90b610546276849f01a212ea09fc1b3108104f63d088350bb504de17d82ce824f1a2417c86688243048429380cf0925048606880c9099d047e3e687e682370de4492411986021fd2083c32710c9040618f87e880df043403740f1813a09d2052c4b707f61744052893b0b8103b61d4848681d3237c49282ea81bf06b41d284f4817b1e140af40b98576204c18780ad818224ba055c229057e0baa054c32912d1029e1f2886c814b029c052858f0ad6029e238895f06520c742db85170b1e209c2cd40a5860e1742051c3ad033a0612050c3bb0109027e1a4884481330e7c3e14093858e095a048c285053d022e00a835d0ef6004c06e4087841e0eaa040c0130032037a03fc51500fe032c06884b480ff139c06485ac80fb1f74246407b816e233203cc3a9113101be04c803300dd01de14e83c280bb23cc46c405392f61dda028c36d07ba072a026c3511231012e1d7818a802b006c00a80dc8093012406580cf0a31012629980c90b5d010645081d4800f001c3a1873f02f21d0201dc4db09ba0bdc26f40398366051c20f81670302041c0e24017857e085a004c3af04f5001e003875f02fa1d72003c17f02f61d6a000c03b0e52055c01d872900f61c84003871f00721c94078800100fe0024043872d0156063400b872b0e661d8403b83730e6a1f541cc874680771cbc000818f017100e60008009014a1cb40c6872b031e1ca403f803908a2104201cc4630011005e000818d0e56063c3b387288003002400080170eea203200bc001000e00e400480ab0e4a21bc39980170e4e01ec39080070e3e03c401c872d0012021c01d804b0e5500ee000886f0ece1cca01cc001001202a43ba8736801b00e43d2400180f61c84003871f00021c9c0068417085e1cbc0f287250232049c22c810500b20282006c727000e1c7c01080ad00130034004804d0e41) (q (ReplayFast.packedGroup 6 0x59410686150ac6059c2ed420f817a182c17f85e4821702f408585f103cb0fb40f2410b837602f4198820f0216243c48b420f81020fdc0e583cb1095079605e81bb06620fda0ddc015035b0ca405e82070f9102061ee81b903760a041b6405390b608e40544015802a003c029805184220142029c89f0eee014c04081bb050100560d68847002906b600a80bd035a074e2528450835b02f41f681ad04d21dc408f41ad894a00520a1c773023f171c27d410b817a1d8c26540c7860a031a018c3bd06b9005605e803105ea009c08582fb0cca196c1bf834b0cc208a400a410b801e02f424e850309ae043408584a8806302f40788031017a1d8c26584510c160bfc16b85e505720aec11482f30bf60c8408f410d836e050a018c0bd1181009e2f882fb0995005630e810d05720baa007c027017a00c400a84f30616003c1c084b50b1a246c2d6400f804e02f4018801509e60c2c070800f0b5e12e40ea82fb060a1d64063c1e5068500c600780150062009c0638383035a12942d541ad8b160fb41aa40c7894a009c05e801508fa01fe2d787f3097100f601e838112a5009e01388470029009e01380c7070206b42f6807f106906b61c0890f098e22b424d40c7817a031c05e801508fa009c0e983f705f613fc0d6850283a702f400a847d0fe6132a0d6c1b105a20fda013c027002a003c018c89710ed009e0138383093206b400a800f05ea24d401883270f9106b63f680bd01e31d8c17040c78be213ac0248834804f009c00a8327001e1f22013c027002a003c018c30f060a08a40d68030804f005405e847d001e0fdc17a8934802b031c00a838101e2009c42b80c7002a0e0c48885bc818f009c00a8381018e083c3c3821103a610dc29141d3842221a40e987ff05ea21e43b184c6841f031c00a83830702181c20a8762818f031c42b8026818f031c17a80ab004d031e00a8383115e21e41c187630989009e00a8381018e009c2c683ed081a0fda013c015018e0e0c01388c5049d009e00a80c7076a083c01388e0841f031c00a800f041e16a417d84b0849f16ac47785bc83d7119c2cc40c7817a093c147824f03d600541c08409018d093e0f588c5076907ae00a8381017a07ac127828f87da0cf41fb424f8bda102447684c683d70ed400a800f03d606c43b1820f049e14b441a80c909c5093e1f882fb107e125a107c87505ea0c1c1f882f705fa242c48a8273092e136c0ac874483d707ac105c41705ee0a9a0f5c1eb080e14720f5c1eb03fe21e445384c083d723ec1da4015802a0bc4108843703d602f4301820f049d07ae00a885705e1005e3e98814802b02f400b801503d61e1c10542698cfe0dfc341420b87e202f431f8451057e082c1bf869711e20c7c1338674841702f415f83f10c7e11443468691069a23c418f882d0ce107ae00a8787002a07ac10580bd0ec60bd40d883ed11ba20d43fc836107aa0ae4478840104d2150417e849c84d3003c05e80c9122a1f4c45884a884cf09443c5420b817a180c105820f85fa132a105c0bd072507ae05e860b0a8a06c441b84fa802b02f400a85af0b860bdc0f54015817a0a3c21780bd0ec617c4292837106c6229a007c015108e003a01ec54906fe151200ac20b002a00f41c080f18b7e16343b984b4807b02f400bc5910b861dcc25c40158416003c078801505ea0fcc00b8381007a084419b87ff03a710dc29186010bc61584307820f0bed00f61c08383017a0fc4303867d0a8615e421688350c7e030447e87f705d1005e00a82f5001e03c414d80bd03a608443ff8017086e158c29285e50c2a00f42fd41d3817a00541f982f50416003c22882bf0362070c06082e3045a074c07382ee802b082c00780f104ce0e041348787042210dc29186010bc6158430788fd04a200542fb426987060e041e842678416093e05e88a907a5082e0078787001e215c05e80f1001e082c1278383014a15540378598849f0a6c2d185570a32018400a831104d1083e12888fc8417082c17a80ab001d082e007885704160e0c07887630abe182403785d8841702f4460800f10ae03c405e87630682158c30a80390bb507ae05e8916818f031c1c083830ec6021c30340c7817a0f4c3b1837f010e182a007c287017a081c007403d80c221aa007c1eb070203c400780a5007a103410780c70a1e0bdc28840c7818e16a40a2c2fb0415031e17a82f70b3e23f445982510b4d00f600788e1001e07ac013c7630b12161449681250959003e0f580f104ce0a8c007852d05fa1252007c29b07020af40d883f3070620d43fc8027018e00f4169865103be15bc32f8633028a23f4403824f001d0b4e15e83f305a623ec11681d110c50b4e17a83830c6215b432c864f116623f4128864a857b17a4153c2fd09810a8e13380f10ec617bc2ad89510ba9099e0f5838105360a8c17a82f7054e147c295853f0a7a06c445981c30a6e0b4c13342a785ee034441a8416854707ac46a82a307021d8c16a852285470e7c0f5c0bd03d6081e15382b3077d003e0078447040d07ae05e81eb086216420f5c0bd05be03c414d844f07560a8c1f68763036207ac01e8967036222b44b086350ae219942428061028a201c426826903de094415e840a87570a6c47d81ff07560cc43b144518c160dfc30842df81e202f414d82de889f113c4618532889f) (ReplayFast.packedGroup 6 0x82c2664107863a0cfa068c9750955031e06880c71079040e49e850681a30eb41ab836e818f0f6c10c825e80e712ac26f80e102a201cc0fc849e816715cc068850a815b174c1be85ce809b05040a2403180da0cbc40280ad0225005e00b804d001e01240188017016600e617a80a8802f013400b804d06fe0e0c1af80b30072062408f40b3809a003c1db835f018d02b6059862e809b01341fc403b87e204dc01d404d80620bd4054804d015a0bf41fa887d07da129426340ad87ea1294102404d80620bd4054804c815707340e5861a80ff1e84056843a8023094c00881028063035c0068031001e0e8405581e706be0e0c006800f0762042c1db807f020d042e049800e815702ac007410786fe0e0c4a186750a9222ec3304031812e20ec018820681570eec08340978f0e003203fc26905fa047a024c39d03521ec2013c5ff10760ec433f8381076e19f200dc1ab07e9003602e800d004e006c1d980d70092129405a4049850e0fdc1e683ed009202ac0e1404980fe168200dc05d004e00340d5813100360fd44bc82fd0549006e0d583f5002f0ec4007400d802e006c08582f5033a08a400683b706b605d40c18157012d006e013810b002e0ecc00d838300731294198401b8216005c01383b30036058c17e83b70071006e17a80d7003607fc1db885f0149005e024815d001e0e8c00b415d804e042c0d782fd107621f4263404981ae01740ae800f07060dfc1d8804882bb042c01381af02ba0bf41b384a6835f08141fa40399076128424884bd007213220b1c36703c9057606b828e821701741fc800f07620edc063c3830ec6114203fc51300fe06bc259407f89e214ec43c85bc809313cc30888dd0af900360ae81630fa60032013c0d7108e009c0f4805d0062003c0708499009201fc1ac830504520dec085875907e620d426287f305c101fe4bc807f0702243c32b407f858625e2024c4b30b5613cc28987a30b660c14459402783d201740188305070611f400780e1009201fc063835904520dec0858759106a009a085c15904ea0c3a063c38307e218fc01e810b0286080417d88a680ff0e0c03f4031852207a414c80c700610a661db8291908e035c14783f5079a0fac1f68907107e148a147c42907e90a1e27d85450b9220e43054017833a22c400b8184808f0c943f240338066011a090c1050241045e3ca811685030f9c1d18800803b0074430426b86020352008c01104a1094e096832910b1094609687d6849f23e445e420784160fe2102c3eb07da18020f2c83b0ab901761558205049e01740f2804c80bb224c10282f50a5e03a420082cb00b9031e10380c6849f081417a80d48483079441d420f84d6039205dc0bb07c108161fc81e59126003a0ecc0610ae50756143824683a713bc12884de839b0bf44a741cb85f613420e4c63b0c6e0be426f41bb8206242206ac21101a903be077864881ff0dac46980fe821304241be81b98cba0be434041ad87de06dc424407b803e01ec05882ec833f182c1c0860683130bf434141318ec604c41fb4161863a203a0adc1651209055e0ad815682a7067c0af40bd907602f20a2c1890309050e4b58668824f0df4283410b8706047a084c5010cc60be434240f1824e141a077c2010cd1035e0ec81cd0392035c02a83df01dd035e0ec80d702c503be3d380ee81af069c0ec822b01ad03be042822705e5035e0e4816103720552066c3a31161032e1de82b305320d12062c323014d02f647585ea8093075402484ea80cf019c04240ab898a0324290408985ea2452040c97104850146007883a809b20ec105401b845209141208055077a0ada00ac3f9001f003c040810a801f00541c0804d00a2020400785ed0c02163419a84c6801f0204007801b009a01444628089017a08a407f80ab0bf213242f7882b014902f62ef8585066a12fa055c01b045201440268081001e082c07f83f707920e2c12882d50bcd022610584c30b1223b42f4408181e2006a028c01b00a2240c007405180a2006e00a804d07060e0430380bd098a02ac00d858b010223b41704081802a0e0c02683810c0e131400d858b108e17fc19a8080803700541c1804d017a0e04303801b0156131425282e1059e1484038c329101d006e0268015070617fc1c086070156131405e8229094a0b8400d80710a42022407f85f481130cbc130804d002a0e0c30485ff0702181c05584c508f211ec41182bb0fbe030406680c503fe02242af838f0bb2094c0b38205071a11141a7840480e3032c4aa8125021201c42fa401b845217fc26285e1125a049429081d901ae006c16488b48157131417d8081894a17aa026c0ef0102013400a838107060c043b180ab082903be42380818ec60134040842b0029020608580810ec60bd411482910eed0206026801507020e0c32b8015009a0e041c1876305f613e2026c1bb0ec60bd40a181ad10ea013446283ed07e209cc485814f010203bc3b9803b099e13a40b3876b11661382077c5a909c606c4077883481030bdc0a2404d835a02040e5804d06a20f944858153054106b60d681bb842210da0d6c0bd051e050e078810b835a003a078c0810eed005605e80f1002a074c00a81bb01e202f4252814304d1005600a890301e302f408581bb066203c405e81bb0662042c00a81e50c2a182c1a5820f071a)))) (q (q (ReplayFast.packedGroup 6 0x13dc3cf8053049603e4018832f063213bc1868905007200ec19c403181ae069402d8505001202ac08f879f01f2014c125897f03310026029805b0012012c06281988013015c06b806d065e014c125827d0062048c0ff80090536011c27b805900b6141427e834b06ca0cec01d80f080af011c02c850709fa05dc02984ed00b6141406b81a509be040c0cc82010646015c05480530496035c0a081a480af0d2c08280ab02d20da4136814900ae0f1202cc4fd00b6055c282405380d60594029805b0a0a1e34482805909f901ae02984ed008e068403584fd033a1ef40c184df0206017c0f8406b8146014e02d8505023e016c28280d7008e13b402980d107220f3c1a6803911f600ec463405381ae07340d2404d810e0342023c05b01ae013402381610332014c255819100d6054407080730312020c03a809b04ba004c3aa874902e605e43a7406b80a612ac02d804d02c20664023849f041e137a029c01f008e127c06b81a509da22b42664047808e014c06280d7034a12ac02d850512a202aa029c047009a016c282819900a6214c47d8038808f01ac096804680d701ac06084fd009a137c27682010176013406b806b1192016c3e588d710b502ee45b84ee80d7016c282812d0652013426f811101f201ac00f84ed01761da427740bb825a0c14083406b865204b408880f900b6141406b81a50956107c054404d81ae0694035804b09560134230806b81ae069405d891280b7016c1db803907620d7c07880d7034a141c40184ab019a007c02184ed00d6027c26f40bb81ae03044188150809b013427e405b912613f202cc875007101360a387f90999012606b805900b60124236846f036e0782024c049009a02ec1f680e911361202074c04d07ea003c1c083b703bd02ee02c805b0f3e11da024c04d002e02ec23d83ed01d2003c02484890ee611a2074c3f5009902ee02e804c811709c43fd404d81ae0fec23a889b0905007e25280bb021e084c1048787057e0f9c0458401009a055400f80e90776010c02a815281d31e1c04580bb021e084c00c8144811702ec06b810f042608441f3893701ba022a05dc0ed021e035c1fd80bb002e00e415f8301128203040ff885506fa04f205dc0e905020e8c1fd80d7021e08441808787057e02ec24383b103ca00343408547024a05d20f2c0f1003613f20bac5cb0a8e19cc31381750f0103a60ce8301057e03a41d484f5052905d606080c91282151a087c19d0f8a100444a878703ee0c040c587d3021d04f609e816c828b10040ba8144821f043c12441d5846208f443340eb802e02d201dc3bd05ea22cc11483b709ee021402a8245122a07540ff82b50076066422b80e281770b1c0eb88890fa20894113827b0fce207c075825b072a0ffc05d41d3927202d20e6c4330155072e45c80388393060c3d2815e837f017c10a414381e2035c05680cf0286032406081bf127200f20dfc93912c6151a0a1c14312de25ca078c0f109fe13e4090c383007102ae1fd80a989b2035c0d281bf09a6072409083f905ea02a4055832d049d04860e48493001a06941fc88bd05ea0304439812083930dfc1c184d50766135a0dfc4d9048212f2063c211018d06f6190825482db05b42e9403b807607220dcc5310371014602883fb0b89014602881bd0b7e0fac1fa81bd0b7e0e041d885c2837b0edc028c0510b11061e0c384010439026606b85970bae02640de8126813306fc04c81cd0c4506fe0e581be839b005c0df41cb80a2175a0dfc3030c4906f649084d0837712ac2ac80cf0ae506be41b8538826304c42b241a5835e069425941af80ba0fec25d41a5802e12ec3bf8017061212ea0ccc1d30a09064626f8199093d04c6098860c825f04bc115418982a20dda0b7c61706fa18320b6c16d0b5e245c17d84b882db1e1c006816d120617220b6c16d0b8612e417e83f906be1294279416d894a0c2c1f885cd07d602b41fa40bf865e01b405f820c815b13cc0564167811a05b40108438824f059c1fd8655002e049a0b3c3fb0caa003c49841279126193a08ac3270652003206fc0b1005e037a078c0f112ee13f2078c37f024d038e19880f081bf035c07140db8d9e100a05fc221022901e60ba8184807318a406b85cf02ce062406f8039075a121c33183e5128a1a1406281a50ced00e628080d70b9e064405f867701be01e41d184870cc620ac0cb80390d0902fe0c48079076206fc03c80df058e06bc0b783971122036c18d80bf03790696415850080f306ec347869900f219dc06f83b904ce191203cc0df0d1e01e41dc869b0d32040412588470c8a0d2c06f8685072205943f1805f105101e606f80790cee0ea40d28613036e121c2a580fd129607820b3c54b02ce184a06fc0df0323152c30980d70b9e059e41c850081bf062406f81670cc6064430940df81be06ee33180d70b9e059e30989210a01037e2bf80d70b9e184c0dd8893065a15fc06b85cf0396191434286130d3218a40b3879f01f220d446e80c10d1e037c0ae81110d360bd4091892c839715fc0c4861308c206ee46e868e835f067408e418981ae173a056c0ad0b9502ce059855882c7032409287808217042c10585f305f218120aec32d0fee250410b82c50375055e49481a08283233c18c4131828e04c209bc0f9083d04c606b8592823f12ac0b384d88217) (q (ReplayFast.packedGroup 6 0xc37380210fb210442098449081e088c38a8035001a1bc400381670f16053201bc0050d5d00960c586e7006a00843ec87150f5e0a0a00bc005007a1bf2002c025007a001435180130df20dcc36d89810832115400b4025807a001435180130df2023c1b983e307ce0ff41bc86f50486091c14282f500061b6c4c080210822104c3f08449083a103c37b821f006a07cc35b818b001a008c0a6814b00ca018c1c188ab03b100361cc888a800b0dcc01b800507820de4009870d048600f407b83e507fa1b8c01084650fc2104c389841d052e07d401a86bb031600943dc8261020a0b7400688fe800b00dc1b98013002e00f407b837308b6110c224841b009e119400286e3043e0de43704017870e005c1c2403786e600dc00786ad00261aac1e0803d07ca0f8c1fe83e9070e1a5422d84490d42014c157822f03161a9c01a82230d5100de0448013807a057c0208037048a08a4009405d86fa0482006c00d07120f8c1f383e902ce05fc05983990d8501061168965006f00f41fe8293006e01040c540538d420d8c352403780561db4119802b0526053c01b8041813a021201bc00f07c6008c2b281cf01ce2202011c03d00821adc35981790d69004e1498023007a0f941eb83e307fa0efc1c4800f0ec205540c2839b0026071404580410d6e01743594023807a00dc119823900461c2c35786fd0e221f6420884490ede0a3438e403787b2206438d86af006e018401e86fd0dce0914388808d0042013c20884490f26088c3e387150dd61094029805e80c300dc357803d045a1bf43738023011a013c20887930f8e1bac02986f102ce0e2408d4053807a0ff409d8085013a062c0b84037806e08b401186af007a1bf4046804f0826103c2088427086a0dcc1ff83fd008a036c373803d0dfa057c3b081550f4e1bc409986d302f206340b580f5015e10ec0a540378d5e00f41ff83fd0dfa1b9c1228711011a0084022807d01b61c5401b805280bf1bc41c4816680bb1a7c0b386b4805700f40af402380461a9401586a080b70f941f1816e80b30dd401c40578d960dd4360405387ca0f9c0fa826f0435008e01180210dbd00f60d3822b03520f941f183e9007a02b40a181c703520fa41f283e3007a02b4007819d028620d4098403d83c61c1a013c00f0011005643a80a302b600e2008c627028e1672007c05d00220054013800f01d60fe2013c015002e003c1fa84a50355005600b80d7004e0054488401b813a006a00ac03d002e00542ec804302521314487807f065a17aa01ec3ed002e004400a83f7106a03040e94027802e0044013401b822e044a008c01510b60054008805300ae0a4c0424011802a04b4194801b00a60044128809d0f6d006e00a828b10b5005600a83b1002a0edc00b80d703560fc41fa80f109e6067c41c803c802b003c00d8015060a0acc0978342802b005c0078015012e02f200dc0170035014e02c80530142005c02e805300b205841db81ab090e02d41fb405980a6024c006405380ba005c06b805300b203e402d81eb0b15016e007883b0876176202cc323062a0c5c166829704b61de40424053801a0b1c19083150f9a003c44281d6809b013433380d70b62254430f404d81ae16c42f988dd11261972024c0490405011e023804d00a60fec33d40538762011c02682ab08420fec33980d70b760ea42ba8147074e18e433c805301ae16ec1d48575028e19e420088170f89014e447864c809b014c15583b1002e0132029c01700ba19c2026c00f07ea0fac1d9866e808f011c02e804d008e014c02c811505521f2202cc0710019015e041812a80a7005c00f866b0c960bdc49f4047809a0fec31083fb008e014c3d080c100b2031c192830105ce19cc06581ff0395014e02383fb00ae0ee4029405787f6011c3368639053a06cc02b81af0011015e0d981c30182015c02cc64d019e002202bc301042e06fc14f40538c9a06cc0e1883f018202fc29c404d808e0fec026805d0bfa09ac326892100110136026867300a620ec2fa4053801e0e041db866e809b005c47b404781ae0fec2dd804707f6035c2dd804d07da161a026c0d707f60fd42dd404781ae003c1c083b70b690106020817d02fe1bb2020c6d902f61b6a01dc0f101c60104084403182c21a02004c00900760c7c018824b0f9d00c6018805b0a0a035c004803b063e0f9c4298039077a1f3c00e825a8077011c27b803b0a0e00c426f805b0012066422b81ff0fc6007c44a81908077002400f8295007612ac02d85050062002406b81a500be06441968129015604dc089403b81ae00ec02d8009003e12ac28284fd034a047c0c0403b801200ec1a3848a807700c402d8505074a002444c8199071500c63c38009807600c406b81a50012054402681c6807700c41d7805b0a0a00ec27e819d1252061201dc03104c2035c0048151093e014c27681a508d60d7c02482d9038e20fc0f7802b027206d4486403181ae0694004815109da0b6401884ab09be13b40ff820110d213f2018c4df01ae00240708151093e014c02d817700c201cc0c4809b109e1e6403a801302e6128c131874b0eae05e43a840098012016c282811f0156035c0d28053049613b43cf80f9120a00e4018832f063213bc186803b0246044448f80b9016202dc17a87888077035c0d2804700b6141400480ab023e) (ReplayFast.packedGroup 6 0x35c4048017003b01c400040199012005e00980690385004e06b80711106202402f400b808a003400e8827009100060018073002e0064036800b014a004c0358013077a000200bc053004a05b40068051053a012400e805b0082011403b83c5036e119c0ed818d01f203ec03a80a500f60ef400b800703e2223c3c5824d0845005e1d681fd002d01ee0128015015901d61db802502da01dc1a980ac80e70124039801c8007012400e8005000601ce07e84670089011e191804680db0c7c023401587f60052032c06d00ca01cc049804680e700e40328073031e001a039c78700820aec02481ad008901b61db806582ee019400482ad000e2414462803880d7092c4298038804b0fec01281a9052a01540af4069836606c4015402581ae10841ce83a9001200940228049021a0082012c42100d2001c012806b036601a4491800680d723740154025875200bc0d983b3007200941f781d080d30ecc1d288f302a9003e41a803e800f003c0034011801e0042026c00f0099005600780148073003c01c4065801e0962031c00f055d018600780ee80bf003c0a8405b801e11ca02cc00f0c6d015e007856880a7003c2d2404f801e153a024c00f0b39011600785928083003c2d8403f801e17ca01ec00f0ae500ee0078582806f003c2bb4035801e1a22019c00f0c0900c60078618805f003c2b3402d801e18b2015c00f0bb900a6007861e804b003c2b24023801e14a2010c00f0ab10076007851a8037003c3344009801e18ac0078009001e035c05281b3003620dc2a640018002096a00dc00f0036007400f86668037003c00d8667003b003c0388687003a035c0528009105603fc023401b801e160406b80a50c56008434e890100350086007832d003a01c4343864701ae029431581b3038603040ae82f5125a048c03f401d801e18ac06b80a508c2012c2c0801b8656001a00cc2c1008d005e3dd804680270c4c023400781ae172c003801b0a8d001e313801300121a0406b85cb002e011c415865d00321e1c00340198012035c2e58017008e1a0441580188037002406488e8802f005c1998030802f006c06b80168037035c00485cb003e197406788e8802f189c0048681002e001c16085cb037a0214094806911a2221a00cc01f0cb9004e1998031025a0ca442d829300360212003c6410666008406b80070b961a5427e8013002e007402340078d02001c19680188043189c06b85cb0d2625442bd401d85820404125845703fe0b9406080d90f42172a00cc4fd002f197406b892b0b95004e31384fd02c6151c0d9882b0cba0cb4465400d82c2011a000c0010039002e00080dc800f00043fe40058002095a001c321008d0006001800b007a0ff411f83c7047a08dc0038001001e0ffc1f283d707c60f9c1f4808102861bf4373800503760034448817f04f21fc435e40058006002c01e83fd047e0f1c00083e507c6001c1eb823d046e02040a181590dd61c4438581ed0052003c38c86e707ce0fa40a8818504fe224400282630e29002e00080450e36003c00380030016005c0ac8012802f0114000400b8002003c00182350462011401e83fd078e0f941f186fb002e1b92000c00f000e000c01e83e507c60ff4000815900161bec372871b002608d411883c7002f1c5c38483c106c61a52009c6e90e360f5c1f1870f06f60162005c001000608dc00583e701be2202005c003000e056400783ff07ae0f8c1fe80db0d9a08fc11b823d0102015c01c40018002000c1f483e700160064464802f05ea01ea000c3fd007a004c0c5800f000e000c1ff83e507ae0f8c1f380db000209cc0ac87b10f520712009c3e3001e002417a83ff07ca0f9c00980170042008c35f83630a5e06e2011c003005a0bd41f383e91192002c00c807a8043000c17a83ff07ce0ff41f480db0066037c36b80f30da5004e00183ff07ce0ff41f4801301b6002c06f81d4802f000c17a83e707d21b2401980df0daa03cc36840138006001c0ac82f5001e00f41ff83e507ae0f8c1f383fd07d208ec11883c706f600ec01c83450066015a000c03d0d7e1b140bf8000800f000c01e86f3000e1c1c009823f046e08f438187010dfe02541e0848f089a1e6c22084530122098413286b90fe205dc0cd40138e0a1c1c001803d07ca0f8c1f383e907b2112c00580b105de1e2411a881b0075001e383803d0de609d4381800700060f941f183c1002608f437f86dd06c6003c34a401384ea07ea003c2b1000d000e1ec800305da000c00982331101000e0098003056a1172009c003000f00f440d4005826a00fc1f283e307ce0fa400285a1001e0a22002c3e3004e033c0618048800700ac0018013007a001437c86e3000e05e43b086ee800f00f40098003000a1c641fe80d3000d001600180050ec20f941f183e900460034056800f0072005c3fc805a802f003c1f183e507d202b40a386950782055400c803d07ca0f8c1f383e902862474362400d807a1bf437381790de1001601e8013000a03dc00183fd0ec2061400386fd0dce1bc4010818d032a117c21f400787ca0f8c00781c4800b000c357800f07c60f9401e86a300261aac1e0869507d20ff435080d3055d000e00286af007a004c0018017000a0dcc1fe871906f21c44012824280070de401e8013006e03dc00b800506e61c643888243050a))) (q (ReplayFast.packedGroup 4 0x6400a800c803b00640068001002a004414e83ad078a064c4ae889300f1000600880d7001a00040298075008a002403b81b703ba01ec0ed80f9045605940c3401781ae0044012801702da014c010801d00120edc03b889301590076037800c802b005402c4017801a006400b80150079004e008892b004d004606b8011002600740284013801a004c00c8127004e248401940118022002c01b8017801a00640268015827e009a009c0130f41004606b800b00a1003606b8049001602640068027105600a2006c031002a00bc06b8049004a00340168099053a01a40e080111126002400b803911f607fc136817f0789005e48281790789005600b801f00620094016800901320a7400a801f00460ef40ce808500ce01540e440238046035c024802b1072009a00ac3c300ba0054003401f86a6001c01883b7003e00e404f8029803200a200fc025005a0edc02e4019804a007c1fd801901ca0c2c02b401986020afc46f830101aa035c1fd801f000e00e402d80c10f0e00d400c805d00ee00ea00cc019000d016e1fd801f060204641718057800e07fc06b84a500720d241b488b900c5011e1d684870036029c023802701c6065a020c065004100d601a80371006014201dc05710f6014a00cc03b10f605b2005c0191012035c038800a802f) (q (ReplayFast.packedGroup 2 0x606b8025000205b400c801b002e00441998009008e009c0718007019e018416d4009804a0064000801b01ae05b400688bf009d000600b800d0002002402181a304ee059408e400980120044000800d003200740038015002600fc01388390ff20a741568077078a05a41b1843d04d9004e0098000802b) (ReplayFast.packedGroup 1 0x1fd80190006001c06b80410001000e00380d7000200141978002800f002c0138007019e2294490810a800f035c026803d000e017c00740078096)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14043 : (runProg 6 (evenMask 217) (s14043,get4 s14043 0) p14043).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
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
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h69 h76 h82 h84 h91 h94 h96 h100 h107 h111 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u96 Z3294 96) 126) 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u119 := (R (R u127 (R (R (R Z3258 u111 111) u123 123) u125 125) 127) u128 128)
  have u95 := (R (R u127 (R (R (R Z3260 u111 111) u123 123) u125 125) 127) u128 128)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have u87 := (R u119 (R u95 (R u71 Z1175 71) 95) 119)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
  have u55 := (R u119 Z2825 119)
  have good : Claims4 f s14043 := ⟨⟨⟨⟨⟨(R u1 Z4 1),Z1729,(R u126 Z3207 126),(R Z5489 u91 91)⟩,⟨(R u7 Z317 7),Z1977,(R Z4411 u93 93),Z5841⟩,⟨(R (R (R Z646 u69 69) u79 79) u93 93),(R u107 (R u100 Z2270 100) 107),(R Z4896 u76 76),(R Z6542 u28 28)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z2671,Z5308,(R (R (R Z1101 u30 30) u54 54) u150 150)⟩⟩,⟨⟨(R u1 Z38 1),(R (R Z1790 u36 36) u43 43),Z3385,(R Z5564 u93 93)⟩,⟨(R u71 Z366 71),(R Z2055 u36 36),(R (R Z4769 u76 76) u91 91),(R Z5974 u82 82)⟩,⟨(R u7 Z723 7),(R u126 Z2382 126),(R Z4960 u91 91),Z6884⟩,⟨(R u84 Z1221 84),(R u126 Z2806 126),Z5367,(R u84 Z1221 84)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R u100 Z1865 100) u116 116),Z3550,Z5741⟩,⟨Z440,(R u121 Z2115 121),(R (R Z4803 u76 76) u91 91),Z6118⟩,⟨(R u65 Z854 65),(R (R Z2504 u111 111) u128 128),Z5039,(R Z6980 u116 116)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2897,Z5399,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨Z267,Z1924,Z3823,Z5780⟩,⟨(R Z489 u76 76),Z2185,(R Z4860 u76 76),(R Z6374 u82 82)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u116 116),Z2564,(R Z5217 u91 91),(R (R u84 (R Z1020 u82 82) 84) u116 116)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z5458 u91 91),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩⟩⟩,⟨⟨⟨(R u1 Z13 1),(R u100 Z1740 100),Z3322,(R Z5495 u91 91)⟩,⟨(R u7 Z337 7),(R u7 Z1990 7),Z4651,Z5850⟩,⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R u107 (R u100 Z2276 100) 107),Z4934,Z6614⟩,⟨(R (R Z1127 u82 82) u94 94),Z2719,(R Z5320 u91 91),(R (R Z1127 u82 82) u94 94)⟩⟩,⟨⟨(R u1 Z44 1),(R u107 (R u100 Z1799 100) 107),Z3425,(R Z5579 u93 93)⟩,⟨(R u71 Z370 71),(R u100 Z2067 100),(R Z4781 u76 76),Z6006⟩,⟨(R u96 Z798 96),(R u126 Z2390 126),(R Z4977 u93 93),Z6888⟩,⟨(R u96 (R u84 Z1226 84) 96),(R u126 Z2813 126),Z5375,(R u96 (R u84 Z1226 84) 96)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R u100 Z1870 100) u116 116),Z3642,Z5750⟩,⟨Z452,(R u121 (R u107 Z2123 107) 121),(R (R Z4809 u76 76) u91 91),Z6138⟩,⟨Z884,(R u57 Z2509 57),Z5048,(R Z7089 u82 82)⟩,⟨(R (R Z1336 u82 82) u94 94),(R u57 Z2939 57),Z5405,(R (R Z1336 u82 82) u94 94)⟩⟩,⟨⟨Z288,(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z4027 u76 76),Z5786⟩,⟨(R Z515 u43 43),(R u107 Z2224 107),(R Z4864 u76 76),Z6434⟩,⟨Z1038,(R (R (R Z2585 u54 54) u58 58) u178 178),Z5266,Z1038⟩,⟨(R u96 Z1649 96),(R u126 (R u121 Z2998 121) 126),(R Z5466 u91 91),(R u96 Z1649 96)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u100 Z1752 100),Z3351,(R Z5500 u91 91)⟩,⟨(R u7 Z342 7),(R u71 Z2010 71),(R (R Z4736 u76 76) u91 91),Z5857⟩,⟨(R Z701 u94 94),(R (R (R Z2320 u46 46) u61 61) u173 173),Z4945,(R Z6646 u116 116)⟩,⟨(R u7 Z1141 7),(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z5324 u91 91),(R u7 Z1141 7)⟩⟩,⟨⟨(R u65 Z65 65),(R u100 Z1848 100),Z3489,Z5711⟩,⟨(R u65 Z415 65),(R u100 Z2073 100),(R Z4792 u76 76),Z6030⟩,⟨(R (R Z806 u76 76) u79 79),(R (R Z2427 u43 43) u63 63),Z5016,Z6893⟩,⟨(R u57 Z1239 57),(R u127 (R u119 Z2853 119) 127),Z5380,(R u57 Z1239 57)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z1879,Z3689,Z5769⟩,⟨Z459,Z2140,(R (R Z4819 u76 76) u93 93),Z6202⟩,⟨(R Z940 u20 20),(R u121 Z2535 121),Z5198,Z7113⟩,⟨(R (R (R Z1363 u28 28) u31 31) u155 155),(R u57 Z2946 57),Z5413,(R (R (R Z1363 u28 28) u31 31) u155 155)⟩⟩,⟨⟨(R Z296 u69 69),Z1954,Z4298,Z5825⟩,⟨Z551,(R (R (R u107 Z2240 107) u111 111) u123 123),(R Z4883 u76 76),(R Z6486 u116 116)⟩,⟨(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R Z2612 u82 82) u116 116),Z5274,(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨(R u1 Z1672 1),Z3071,(R Z5470 u91 91),(R u1 Z1672 1)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1758,Z3357,(R Z5540 u93 93)⟩,⟨(R u71 Z362 71),(R u119 (R u71 Z2022 71) 119),(R Z4745 u76 76),Z5864⟩,⟨(R u7 Z710 7),(R Z2346 u125 125),Z4949,(R Z6682 u116 116)⟩,⟨(R (R Z1207 u20 20) u32 32),(R u119 Z2761 119),(R Z5334 u93 93),(R (R Z1207 u20 20) u32 32)⟩⟩,⟨⟨(R Z87 u82 82),(R u100 Z1855 100),Z3521,Z5730⟩,⟨(R u65 Z424 65),Z2083,(R Z4796 u76 76),(R Z6062 u28 28)⟩,⟨(R u1 Z819 1),(R (R (R Z2477 u46 46) u64 64) u176 176),Z5034,Z6897⟩,⟨(R u121 Z1270 121),(R u119 Z2863 119),Z5394,(R u121 Z1270 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z1919 u69 69),Z3756,Z5775⟩,⟨Z485,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R Z4824 u76 76) u93 93),(R Z6354 u82 82)⟩,⟨(R u84 Z1004 84),(R u121 Z2544 121),Z5206,(R Z7133 u28 28)⟩,⟨(R u96 (R u84 Z1431 84) 96),(R u121 Z2952 121),(R (R Z5425 u91 91) u93 93),(R u96 (R u84 Z1431 84) 96)⟩⟩,⟨⟨(R u7 Z310 7),Z1971,(R Z4345 u91 91),Z5833⟩,⟨Z599,Z2255,(R Z4889 u76 76),Z6514⟩,⟨Z1077,(R u119 Z2658 119),Z5298,Z1077⟩,⟨(R u65 Z1698 65),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z5484 u91 91),(R u65 Z1698 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R Z1734 u36 36),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z5491 u91 91)⟩,⟨(R u71 Z322 71),(R u7 Z1981 7),(R Z4415 u93 93),Z5844⟩,⟨(R (R (R Z651 u69 69) u79 79) u93 93),(R u107 Z2271 107),(R Z4898 u76 76),(R Z6550 u28 28)⟩,⟨(R (R Z1123 u82 82) u94 94),Z2677,Z5310,(R (R Z1123 u82 82) u94 94)⟩⟩,⟨⟨(R u1 Z39 1),(R Z1791 u43 43),Z3386,(R Z5566 u93 93)⟩,⟨(R u71 Z367 71),(R u100 Z2057 100),(R Z4774 u76 76),Z5986⟩,⟨Z758,(R u126 Z2384 126),(R Z4961 u91 91),Z6885⟩,⟨(R u96 Z1222 96),(R u126 Z2807 126),Z5370,(R u96 Z1222 96)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R u100 Z1867 100) u116 116),Z3613,Z5744⟩,⟨Z443,(R u121 Z2117 121),(R (R Z4806 u76 76) u91 91),Z6122⟩,⟨(R u65 Z856 65),(R (R Z2505 u111 111) u128 128),Z5042,(R Z6990 u116 116)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z2899 u54 54) u55 55) u64 64) u184 184),Z5400,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨Z268,Z1925,Z3854,Z5781⟩,⟨(R Z490 u76 76),Z2186,(R Z4861 u76 76),(R Z6382 u82 82)⟩,⟨(R (R u84 (R Z1022 u82 82) 84) u116 116),Z2576,(R Z5219 u91 91),(R (R u84 (R Z1022 u82 82) 84) u116 116)⟩,⟨(R u96 (R u95 Z1637 95) 96),(R u126 (R u121 Z2992 121) 126),(R Z5459 u91 91),(R u96 (R u95 Z1637 95) 96)⟩⟩⟩,⟨⟨⟨(R u1 Z14 1),(R u100 Z1741 100),Z3323,(R Z5496 u91 91)⟩,⟨(R u7 Z339 7),(R u7 Z1992 7),Z4654,Z5853⟩,⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R u100 Z2279 100),Z4935,(R Z6622 u116 116)⟩,⟨(R (R Z1128 u82 82) u94 94),(R (R (R (R Z2740 u54 54) u55 55) u61 61) u181 181),(R Z5321 u91 91),(R (R Z1128 u82 82) u94 94)⟩⟩,⟨⟨(R u1 Z45 1),(R u107 Z1808 107),Z3427,(R Z5582 u93 93)⟩,⟨Z386,(R u100 Z2068 100),(R Z4782 u76 76),Z6010⟩,⟨Z799,(R u126 Z2391 126),Z5005,Z6889⟩,⟨(R u84 Z1227 84),(R u126 Z2815 126),Z5376,(R u84 Z1227 84)⟩⟩,⟨⟨(R Z162 u20 20),Z1871,Z3645,Z5762⟩,⟨Z453,(R u121 (R u107 Z2125 107) 121),(R (R Z4810 u76 76) u91 91),Z6142⟩,⟨(R Z885 u20 20),(R u57 Z2512 57),Z5049,(R Z7090 u82 82)⟩,⟨(R (R Z1339 u82 82) u94 94),(R u57 Z2940 57),Z5406,(R (R Z1339 u82 82) u94 94)⟩⟩,⟨⟨Z289,(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z4041 u76 76),Z5817⟩,⟨(R (R (R Z540 u76 76) u79 79) u91 91),(R (R (R u107 Z2236 107) u111 111) u123 123),(R Z4865 u76 76),(R Z6442 u116 116)⟩,⟨Z1044,(R (R Z2608 u82 82) u116 116),Z5270,Z1044⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R u57 Z3020 57),(R Z5467 u91 91),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u100 Z1753 100),Z3352,(R Z5501 u91 91)⟩,⟨(R u7 Z343 7),(R u119 (R u71 Z2013 71) 119),(R (R Z4737 u76 76) u93 93),Z5858⟩,⟨(R Z702 u94 94),(R (R Z2342 u111 111) u125 125),Z4946,Z6654⟩,⟨Z1182,(R u119 Z2748 119),(R Z5325 u91 91),Z1182⟩⟩,⟨⟨(R u65 Z66 65),(R u100 Z1849 100),Z3498,Z5712⟩,⟨(R u65 Z418 65),(R u100 Z2074 100),(R Z4793 u76 76),(R Z6046 u82 82)⟩,⟨Z811,Z2454,Z5018,Z6894⟩,⟨(R u57 Z1242 57),(R u127 (R u119 Z2856 119) 127),Z5391,(R u57 Z1242 57)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z1888,Z3691,Z5771⟩,⟨Z473,Z2151,(R (R Z4820 u76 76) u93 93),(R Z6226 u116 116)⟩,⟨(R u84 Z947 84),(R u121 Z2538 121),Z5201,Z7120⟩,⟨(R (R (R Z1364 u28 28) u31 31) u155 155),(R u57 Z2947 57),Z5415,(R (R (R Z1364 u28 28) u31 31) u155 155)⟩⟩,⟨⟨(R Z297 u69 69),Z1957,Z4305,Z5826⟩,⟨Z553,(R (R (R u107 Z2241 107) u111 111) u123 123),(R Z4884 u76 76),(R Z6494 u28 28)⟩,⟨(R (R Z1072 u69 69) u87 87),Z2613,Z5275,(R (R Z1072 u69 69) u87 87)⟩,⟨(R u1 Z1674 1),Z3079,(R Z5471 u91 91),(R u1 Z1674 1)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1763,Z3359,(R Z5544 u93 93)⟩,⟨(R u71 Z363 71),Z2030,(R Z4746 u76 76),Z5866⟩,⟨(R u7 Z714 7),(R (R Z2347 u111 111) u125 125),Z4950,(R Z6694 u116 116)⟩,⟨(R (R Z1208 u20 20) u32 32),(R Z2770 u125 125),(R Z5336 u93 93),(R (R Z1208 u20 20) u32 32)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u100 Z1857 100),Z3545,Z5736⟩,⟨(R u65 Z427 65),(R u57 Z2089 57),(R Z4797 u76 76),Z6082⟩,⟨(R u65 Z849 65),(R (R (R Z2480 u46 46) u64 64) u176 176),Z5036,(R Z6898 u111 111)⟩,⟨(R u121 Z1271 121),(R u127 (R u119 Z2865 119) 127),Z5395,(R u121 Z1271 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z1920 u69 69),Z3793,Z5776⟩,⟨Z486,(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z4849 u76 76),(R Z6358 u82 82)⟩,⟨(R u84 Z1013 84),(R u121 Z2548 121),(R Z5212 u91 91),(R (R Z7510 u82 82) u116 116)⟩,⟨(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),(R u121 Z2961 121),(R (R Z5428 u91 91) u93 93),(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157)⟩⟩,⟨⟨(R u7 Z314 7),Z1974,(R Z4347 u91 91),Z5835⟩,⟨Z602,Z2258,(R Z4891 u76 76),Z6518⟩,⟨Z1079,(R (R Z2663 u116 116) u123 123),Z5301,Z1079⟩,⟨(R u65 Z1703 65),(R (R (R Z3118 u116 116) u123 123) u128 128),(R Z5485 u91 91),(R u65 Z1703 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z1735 u36 36),Z3317,(R Z5492 u91 91)⟩,⟨(R (R (R u71 (R Z333 u69 69) 71) u79 79) u87 87),(R u7 Z1984 7),Z4579,Z5845⟩,⟨Z652,(R u107 (R u100 Z2273 100) 107),(R Z4899 u76 76),(R Z6554 u28 28)⟩,⟨(R (R Z1124 u82 82) u94 94),(R (R Z2689 u20 20) u36 36),(R Z5316 u91 91),(R (R Z1124 u82 82) u94 94)⟩⟩,⟨⟨(R u1 Z41 1),(R u107 (R u100 Z1793 100) 107),Z3388,(R Z5570 u93 93)⟩,⟨(R u71 Z368 71),Z2058,(R Z4777 u76 76),Z5998⟩,⟨Z771,(R u126 Z2386 126),(R Z4963 u91 91),Z6886⟩,⟨(R u96 Z1223 96),(R u126 Z2809 126),Z5371,(R u96 Z1223 96)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R u100 Z1868 100) u116 116),Z3632,Z5745⟩,⟨Z444,(R u121 Z2119 121),(R (R Z4807 u76 76) u91 91),Z6126⟩,⟨Z869,(R Z2506 u128 128),Z5044,(R Z6996 u28 28)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R (R Z2902 u54 54) u55 55) u64 64) u184 184),Z5401,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z270,Z1937,Z3866,Z5783⟩,⟨(R Z492 u76 76),Z2187,(R Z4862 u76 76),(R Z6386 u82 82)⟩,⟨Z1023,(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z5220 u91 91),Z1023⟩,⟨(R u96 (R u95 Z1638 95) 96),(R u126 (R u121 Z2996 121) 126),(R Z5461 u91 91),(R u96 (R u95 Z1638 95) 96)⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R u100 Z1749 100),Z3326,(R Z5497 u91 91)⟩,⟨(R u7 Z340 7),(R u7 Z1995 7),Z4662,Z5854⟩,⟨Z689,Z2310,(R Z4937 u91 91),Z6634⟩,⟨(R u7 Z1132 7),(R (R (R (R Z2741 u54 54) u55 55) u61 61) u181 181),(R Z5322 u91 91),(R u7 Z1132 7)⟩⟩,⟨⟨(R u65 Z62 65),(R u100 Z1845 100),Z3430,(R Z5584 u93 93)⟩,⟨Z387,(R u100 Z2069 100),(R (R Z4784 u76 76) u91 91),Z6014⟩,⟨(R u96 Z800 96),(R u126 Z2393 126),Z5014,Z6890⟩,⟨(R u96 Z1228 96),(R u126 Z2816 126),Z5377,(R u96 Z1228 96)⟩⟩,⟨⟨(R Z163 u36 36),Z1874,Z3649,Z5766⟩,⟨Z455,(R u121 Z2126 121),(R (R Z4811 u76 76) u91 91),Z6154⟩,⟨(R Z887 u20 20),(R u57 Z2518 57),Z5052,Z7110⟩,⟨(R (R Z1340 u82 82) u94 94),(R u57 Z2941 57),Z5409,(R (R Z1340 u82 82) u94 94)⟩⟩,⟨⟨Z293,(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z4255 u91 91),Z5821⟩,⟨Z547,(R (R (R u107 Z2238 107) u111 111) u123 123),(R Z4866 u76 76),Z6450⟩,⟨Z1046,(R (R Z2610 u82 82) u116 116),Z5271,Z1046⟩,⟨(R u1 Z1663 1),(R u57 Z3022 57),(R Z5468 u91 91),(R u1 Z1663 1)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u100 Z1754 100),Z3353,(R Z5503 u91 91)⟩,⟨(R u7 Z344 7),(R u71 Z2016 71),(R Z4741 u76 76),Z5860⟩,⟨(R Z703 u94 94),(R (R Z2344 u111 111) u125 125),Z4947,(R Z6666 u116 116)⟩,⟨(R (R Z1203 u20 20) u32 32),(R u119 Z2757 119),(R Z5330 u93 93),(R (R Z1203 u20 20) u32 32)⟩⟩,⟨⟨(R u65 Z68 65),(R u100 Z1851 100),Z3505,Z5714⟩,⟨(R u65 Z421 65),(R u100 Z2075 100),(R Z4794 u76 76),Z6054⟩,⟨(R u1 Z814 1),Z2459,Z5019,Z6895⟩,⟨(R u57 Z1245 57),(R u127 (R u119 Z2859 119) 127),Z5392,(R u57 Z1245 57)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z1899,Z3703,Z5772⟩,⟨Z476,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R Z4821 u76 76) u93 93),Z6318⟩,⟨(R (R Z969 u87 87) u91 91),(R u121 Z2541 121),Z5202,Z7122⟩,⟨(R (R Z1365 u28 28) u155 155),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z5421 u91 91) u93 93),(R (R Z1365 u28 28) u155 155)⟩⟩,⟨⟨(R Z298 u69 69),Z1963,Z4307,Z5829⟩,⟨Z555,Z2242,(R Z4886 u76 76),Z6506⟩,⟨(R (R (R Z1075 u69 69) u87 87) u93 93),Z2623,Z5290,(R (R (R Z1075 u69 69) u87 87) u93 93)⟩,⟨(R u65 Z1692 65),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z5482 u91 91),(R u65 Z1692 65)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1787 u36 36) u43 43),Z3373,(R Z5548 u93 93)⟩,⟨(R u71 Z364 71),Z2044,(R Z4748 u76 76),Z5869⟩,⟨(R u7 Z716 7),(R u126 Z2377 126),(R Z4956 u91 91),(R (R Z6702 u111 111) u116 116)⟩,⟨(R u96 (R u84 Z1219 84) 96),(R u126 Z2800 126),(R Z5338 u93 93),(R u96 (R u84 Z1219 84) 96)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u100 Z1859 100),Z3546,Z5738⟩,⟨(R u65 Z428 65),(R Z2105 u43 43),(R (R (R Z4799 u76 76) u91 91) u93 93),(R Z6094 u116 116)⟩,⟨(R u65 Z851 65),(R (R Z2501 u111 111) u128 128),Z5037,(R Z6899 u116 116)⟩,⟨(R (R Z1282 u91 91) u93 93),(R u127 (R u119 Z2868 119) 127),Z5397,(R (R Z1282 u91 91) u93 93)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z1921 u69 69),Z3799,Z5777⟩,⟨(R Z487 u76 76),Z2177,(R Z4852 u76 76),(R (R Z6362 u28 28) u82 82)⟩,⟨(R (R u84 (R Z1018 u82 82) 84) u116 116),Z2556,(R Z5215 u91 91),(R (R Z7520 u82 82) u116 116)⟩,⟨(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),(R u121 Z2962 121),(R (R Z5429 u91 91) u93 93),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157)⟩⟩,⟨⟨(R u7 Z315 7),Z1975,(R Z4358 u91 91),Z5838⟩,⟨Z609,Z2261,(R Z4892 u76 76),(R Z6526 u116 116)⟩,⟨Z1082,Z2667,Z5304,Z1082⟩,⟨(R u65 Z1704 65),(R u126 Z3204 126),(R Z5486 u91 91),(R u65 Z1704 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z1736 u36 36),Z3318,(R Z5494 u91 91)⟩,⟨Z334,(R u7 Z1986 7),Z4650,Z5848⟩,⟨Z657,(R u107 Z2274 107),(R Z4901 u76 76),(R (R Z6562 u28 28) u116 116)⟩,⟨(R Z1126 u94 94),(R (R Z2691 u20 20) u36 36),(R Z5319 u91 91),(R Z1126 u94 94)⟩⟩,⟨⟨(R u1 Z43 1),(R u107 (R u100 Z1796 100) 107),Z3422,(R Z5575 u93 93)⟩,⟨(R u71 Z369 71),(R u100 Z2061 100),(R Z4779 u76 76),Z6002⟩,⟨(R Z779 u32 32),(R u126 Z2388 126),(R Z4969 u93 93),(R Z6887 u82 82)⟩,⟨(R u96 (R u84 Z1225 84) 96),(R u126 Z2812 126),Z5374,(R u96 (R u84 Z1225 84) 96)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R u100 Z1869 100) u116 116),Z3641,Z5748⟩,⟨Z446,(R u121 (R u107 Z2121 107) 121),(R (R Z4808 u76 76) u91 91),(R Z6130 u28 28)⟩,⟨Z882,Z2507,Z5045,(R Z7087 u82 82)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z2930 u116 116) u128 128),Z5403,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨Z287,(R (R (R Z1945 u46 46) u54 54) u166 166),Z3868,Z5784⟩,⟨Z493,Z2188,(R Z4863 u76 76),(R (R Z6394 u82 82) u116 116)⟩,⟨Z1032,(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z5233 u93 93),Z1032⟩,⟨(R u96 (R u95 Z1640 95) 96),(R u126 (R u121 Z2997 121) 126),(R Z5465 u91 91),(R u96 (R u95 Z1640 95) 96)⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),(R u100 Z1750 100),Z3327,(R Z5499 u91 91)⟩,⟨(R u7 Z341 7),(R u71 Z2007 71),Z4666,Z5855⟩,⟨Z696,(R (R (R Z2318 u46 46) u61 61) u173 173),Z4942,Z6638⟩,⟨(R u7 Z1135 7),(R (R (R (R Z2743 u54 54) u55 55) u61 61) u181 181),(R Z5323 u91 91),(R u7 Z1135 7)⟩⟩,⟨⟨(R u65 Z63 65),(R u100 Z1846 100),Z3472,Z5710⟩,⟨(R u1 Z398 1),Z2071,(R (R Z4785 u76 76) u93 93),(R Z6022 u116 116)⟩,⟨(R u96 Z804 96),(R u126 Z2394 126),Z5015,(R Z6891 u28 28)⟩,⟨Z1235,(R u126 Z2818 126),Z5379,Z1235⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z1877,Z3651,Z5768⟩,⟨Z456,(R u121 Z2128 121),(R (R Z4816 u76 76) u93 93),(R Z6162 u116 116)⟩,⟨Z917,(R u57 Z2525 57),Z5054,Z7112⟩,⟨(R (R (R Z1362 u28 28) u31 31) u155 155),(R u57 Z2945 57),Z5410,(R (R (R Z1362 u28 28) u31 31) u155 155)⟩⟩,⟨⟨(R Z295 u69 69),Z1951,(R Z4259 u93 93),Z5823⟩,⟨Z550,(R (R u107 Z2239 107) u123 123),(R Z4881 u76 76),Z6474⟩,⟨Z1056,(R Z2611 u82 82),Z5272,Z1056⟩,⟨(R u1 Z1666 1),(R u57 Z3033 57),(R Z5469 u91 91),(R u1 Z1666 1)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1755,Z3355,(R Z5506 u91 91)⟩,⟨(R u71 Z361 71),(R u119 (R u71 Z2019 71) 119),(R Z4744 u76 76),Z5863⟩,⟨(R Z704 u94 94),(R (R Z2345 u111 111) u125 125),Z4948,Z6674⟩,⟨(R Z1205 u20 20),(R u119 Z2758 119),(R Z5333 u93 93),(R Z1205 u20 20)⟩⟩,⟨⟨(R u65 Z70 65),(R u100 Z1853 100),Z3517,Z5715⟩,⟨(R u65 Z422 65),Z2080,(R Z4795 u76 76),Z6058⟩,⟨(R u1 Z817 1),Z2463,Z5029,Z6896⟩,⟨(R u57 Z1248 57),(R u127 (R u119 Z2862 119) 127),Z5393,(R u57 Z1248 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z1905,Z3754,Z5774⟩,⟨Z483,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R Z4823 u76 76) u93 93),(R Z6342 u116 116)⟩,⟨(R u84 Z1001 84),(R u121 Z2542 121),Z5205,Z7123⟩,⟨(R (R (R Z1366 u28 28) u31 31) u155 155),(R u121 Z2951 121),(R (R Z5424 u91 91) u93 93),(R (R (R Z1366 u28 28) u31 31) u155 155)⟩⟩,⟨⟨(R u7 Z305 7),Z1965,(R (R Z4315 u91 91) u93 93),Z5830⟩,⟨Z559,Z2254,(R Z4887 u76 76),Z6510⟩,⟨Z1076,(R u119 Z2652 119),Z5296,Z1076⟩,⟨(R u65 Z1694 65),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z5483 u91 91),(R u65 Z1694 65)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1788 u36 36),Z3382,(R Z5549 u93 93)⟩,⟨(R u71 Z365 71),(R Z2053 u36 36),(R Z4749 u76 76),Z5954⟩,⟨(R u7 Z720 7),(R u126 Z2380 126),(R Z4959 u91 91),Z6713⟩,⟨(R u84 Z1220 84),(R u126 Z2803 126),Z5363,(R u84 Z1220 84)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u100 Z1862 100),Z3547,Z5740⟩,⟨(R u65 Z430 65),(R u121 (R u107 Z2112 107) 121),(R (R Z4802 u76 76) u91 91),(R Z6114 u82 82)⟩,⟨(R u65 Z853 65),(R (R Z2503 u111 111) u128 128),Z5038,(R (R Z6957 u82 82) u116 116)⟩,⟨Z1288,(R u119 (R Z2874 u87 87) 119),Z5398,Z1288⟩⟩,⟨⟨Z247,(R Z1923 u69 69),Z3800,Z5779⟩,⟨(R Z488 u76 76),Z2183,(R Z4857 u76 76),(R Z6370 u82 82)⟩,⟨(R (R u84 (R Z1019 u82 82) 84) u116 116),Z2560,(R Z5216 u91 91),(R Z7641 u116 116)⟩,⟨(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),(R u121 Z2963 121),(R Z5454 u91 91),(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157)⟩⟩,⟨⟨(R u7 Z316 7),Z1976,(R Z4403 u93 93),Z5840⟩,⟨Z632,(R u107 Z2269 107),(R Z4895 u76 76),(R Z6538 u28 28)⟩,⟨Z1088,Z2668,Z5305,Z1088⟩,⟨Z1712,(R u126 Z3205 126),(R Z5488 u91 91),Z1712⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14043 ok14043)
