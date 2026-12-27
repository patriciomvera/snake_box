import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s38952 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277083) (lf 7305658340891777351716) (lf 57349)) (node (lf 10625756967207516225552) (lf 900805697582202908) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 105015911276715) (lf 8855337977568157040698) (lf 105015911276715) (lf 105015911276715)) (node (lf 1794139) (lf 747672307484491784) (lf 1794139) (lf 1794139))) (node (node (lf 10268844169) (lf 100064886702087) (lf 891809489148756016) (lf 10268844169)) (node (lf 1368103) (lf 1117004867975446604) (lf 1368103) (lf 1368103)) (node (lf 46734143692867) (lf 8855446071655795523656) (lf 46734143692867) (lf 46734143692867)) (node (lf 15906676933) (lf 936823495189987336) (lf 15906676933) (lf 15906676933))) (node (node (lf 5435957261) (lf 1008900880973791243) (lf 5435957261) (lf 5435957261)) (node (lf 130304007577741) (lf 9150404810258172526636) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912455598217) (lf 1103503963624030216) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449927727) (lf 76971720130572) (lf 7449927727) (lf 7449927727))) (node (node (lf 101165808427144) (lf 1008911876090232843) (lf 101165808427144) (lf 101165808427144)) (node (lf 12550840499) (lf 9150566944242804670516) (lf 12550840499) (lf 12550840499)) (node (lf 132505178595533) (lf 1103475378334548006) (lf 132505178595533) (lf 132505178595533)) (node (lf 8121139288) (lf 7674737329858134196246) (lf 8121139288) (lf 8121139288)))) (node (node (node (lf 1335429) (lf 3195179) (lf 999889283538681892) (lf 1335429)) (node (lf 123708011454617) (lf 864790094702706740) (lf 123708011454617) (lf 123708011454617)) (node (lf 4362592287) (lf 9150666026733141884986) (lf 4362592287) (lf 4362592287)) (node (lf 12913153249393756454942) (lf 7305604282303086018568) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 81000833945388945089052676) (lf 116558433779723) (lf 999906881764573252) (lf 81000833945388945089052676)) (node (lf 12416508069) (lf 1117018062114979940) (lf 12416508069) (lf 12416508069)) (node (lf 125907840311491) (lf 8412697198885266473044) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143526599) (lf 936825693675880460) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14027202705) (lf 1008905279020367883) (lf 14027202705) (lf 14027202705)) (node (lf 7449468967) (lf 8265096202707324796972) (lf 7449468967) (lf 7449468967)) (node (lf 43985633099788) (lf 134701180551188) (lf 43985633099788) (lf 43985633099788)) (node (lf 16175194349) (lf 765699900402040852) (lf 16175194349) (lf 16175194349))) (node (node (lf 6862900449933387776138) (lf 1117002667811340360) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 134152566751396) (lf 8043645207327418089526) (lf 134152566751396) (lf 134152566751396)) (node (lf 8855446076609906966672) (lf 1103503965905731626) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 17249018081) (lf 7305649328194964455450) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 2483101701) (lf 3162439) (lf 7305793449980110340134) (lf 2483101701)) (node (lf 12013838499) (lf 1035927980054724662) (lf 12013838499) (lf 12013838499)) (node (lf 1581121) (lf 8855392024062220468288) (lf 1581121) (lf 1581121)) (node (lf 53332622835744) (lf 747672310840082440) (lf 53332622835744) (lf 53332622835744))) (node (node (lf 139275) (lf 810733704162213916) (lf 8781532989073698357310) (lf 139275)) (node (lf 1515657) (lf 8265006121918684200988) (lf 1515657) (lf 1515657)) (node (lf 56630151028807) (lf 8855446081551400173658) (lf 56630151028807) (lf 56630151028807)) (node (lf 1974501) (lf 6051252709085342334988) (lf 1974501) (lf 1974501))) (node (node (lf 46731190509587) (lf 981884783653765174) (lf 46731190509587) (lf 46731190509587)) (node (lf 35737416605713) (lf 7379517383576880857140) (lf 35737416605713) (lf 35737416605713)) (node (lf 7449747535) (lf 1103469879971020826) (lf 7449747535) (lf 7449747535)) (node (lf 811059) (lf 104465953177620) (lf 811059) (lf 811059))) (node (node (lf 87971467575436) (lf 1117009264881107028) (lf 87971467575436) (lf 87971467575436)) (node (lf 7010591510958326464662) (lf 8043735279319965663286) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1744981) (lf 134706147819630) (lf 1744981) (lf 1744981)) (node (lf 3178761) (lf 7305793443383040573466) (lf 3178761) (lf 3178761)))) (node (node (node (lf 73735) (lf 3178841) (lf 7674737340853250474026) (lf 73735)) (node (lf 10773348923200854310916) (lf 1008911879848591424) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1153027620231119024) (lf 9150666030031676768320) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15504023779) (lf 7231979435594699227144) (lf 15504023779) (lf 15504023779))) (node (node (lf 1433745) (lf 1035913685531148316) (lf 999906875724726340) (lf 1433745)) (node (lf 12550791339) (lf 9150566931048665137180) (lf 12550791339) (lf 12550791339)) (node (lf 48933703852103) (lf 9150666050922397696102) (lf 48933703852103) (lf 48933703852103)) (node (lf 15973761194) (lf 882806691430170636) (lf 15973761194) (lf 15973761194))) (node (node (lf 100615582834835) (lf 1008908580441292858) (lf 100615582834835) (lf 100615582834835)) (node (lf 16174686381) (lf 7822320306140008218676) (lf 16174686381) (lf 16174686381)) (node (lf 53331750412361) (lf 1103496268653133856) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007253) (lf 6272586621870053474326) (lf 2007253) (lf 2007253))) (node (node (lf 12819112095) (lf 1117015861950873696) (lf 12819112095) (lf 12819112095)) (node (lf 12953526453) (lf 8855464076158700388406) (lf 12953526453) (lf 12953526453)) (node (lf 14966907031) (lf 1103512763877933126) (lf 14966907031) (lf 14966907031)) (node (lf 3293455) (lf 882806692772347936) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 548869) (lf 3244321) (lf 7305703376888051138596) (lf 548869)) (node (lf 123705863954589) (lf 1026906487148806172) (lf 123705863954589) (lf 123705863954589)) (node (lf 104466155454634) (lf 8412670162993851039802) (lf 104466155454634) (lf 104466155454634)) (node (lf 50033282596890) (lf 936823494652624904) (lf 50033282596890) (lf 50033282596890))) (node (node (lf 7379382255801213173892) (lf 94568201642028) (lf 1071953475720118320) (lf 7379382255801213173892)) (node (lf 10847144907794593103878) (lf 1080980469002928212) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 55531042021443) (lf 9150611991234194735176) (lf 55531042021443) (lf 55531042021443)) (node (lf 61029808365607) (lf 675616911396077580) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 3288604689) (lf 1080958476085461003) (lf 3288604689) (lf 3288604689)) (node (lf 1062946280693907596) (lf 8043645201829859950636) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 50032947060803) (lf 1103469879031496716) (lf 50032947060803) (lf 50032947060803)) (node (lf 16175194287) (lf 693636807732150292) (lf 16175194287) (lf 16175194287))) (node (node (lf 85231410240267290920763402) (lf 1080969472745799744) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12282388643) (lf 9150593965840568942644) (lf 12282388643) (lf 12282388643)) (node (lf 132505178579145) (lf 1103489671985922086) (lf 132505178579145) (lf 132505178579145)) (node (lf 17249018041) (lf 999881586957287446) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 1335431) (lf 3178801) (lf 792724799788285990) (lf 1335431)) (node (lf 8265006124671624773784) (lf 1008905282778824756) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 106115691405487) (lf 8412616123096857378880) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101321423) (lf 828750301493461000) (lf 15101321423) (lf 15101321423))) (node (node (lf 95118293082253) (lf 123155503964256) (lf 1071965575314260038) (lf 95118293082253)) (node (lf 11879637129) (lf 8486276978811053899804) (lf 11879637129) (lf 11879637129)) (node (lf 112713432342661) (lf 8412724220483030745172) (lf 112713432342661) (lf 112713432342661)) (node (lf 131407143297191) (lf 5682272791614206427148) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1812111379) (lf 1116991672695062580) (lf 1812111379) (lf 1812111379)) (node (lf 12819243183) (lf 9150539918246993887276) (lf 12819243183) (lf 12819243183)) (node (lf 114912724033677) (lf 134702925594644) (lf 114912724033677) (lf 114912724033677)) (node (lf 141303419363537) (lf 747687700647411732) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1286173) (lf 1035940071326973963) (lf 1286173) (lf 1286173)) (node (lf 65425170161703) (lf 9150449851752004452406) (lf 65425170161703) (lf 65425170161703)) (node (lf 6107603027) (lf 1103490772168654896) (lf 6107603027) (lf 6107603027)) (node (lf 17248821441) (lf 7305658335394219212826) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630618117) (lf 3293511) (lf 936839987864404006) (lf 4630618117)) (node (lf 15235080355) (lf 900822190256619578) (lf 15235080355) (lf 15235080355)) (node (lf 35738289045536) (lf 8486484164185122619456) (lf 35738289045536) (lf 35738289045536)) (node (lf 123710025113761) (lf 7231916385199915925512) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 90119) (lf 864776894657298443) (lf 104459510825022) (lf 90119)) (node (lf 32438613270563) (lf 8265042150715703230492) (lf 32438613270563) (lf 32438613270563)) (node (lf 12027736546106405347334) (lf 9150612001129799385178) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 2040049) (lf 7305631306099873546252) (lf 2040049) (lf 2040049))) (node (node (lf 46732801187861) (lf 1035927978913873974) (lf 46732801187861) (lf 46732801187861)) (node (lf 11215908654132681342992) (lf 9150404814656219037748) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6375989319) (lf 134700509773850) (lf 6375989319) (lf 6375989319)) (node (lf 2007267) (lf 114361557975060) (lf 2007267) (lf 2007267))) (node (node (lf 2214846491) (lf 1008926172627337306) (lf 2214846491) (lf 2214846491)) (node (lf 9076653869361651826838) (lf 8855392018564662329398) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48384216547396) (lf 1103496270666399806) (lf 48384216547396) (lf 48384216547396)) (node (lf 3293449) (lf 891797394520850458) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1122439) (lf 3162463) (lf 891813893100847152) (lf 1122439)) (node (lf 12148056227) (lf 1116998270905679936) (lf 12148056227) (lf 12148056227)) (node (lf 1597507) (lf 9150503904843137646664) (lf 1597507) (lf 1597507)) (node (lf 1892579) (lf 8191210127429340741640) (lf 1892579) (lf 1892579))) (node (node (lf 1695883) (lf 1116978478823964700) (lf 114355115524170) (lf 1695883)) (node (lf 26941055131685) (lf 8486529180390187106332) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535120437257) (lf 1103466580228128776) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941677) (lf 101164465717260) (lf 1941677) (lf 1941677))) (node (node (lf 12282175639) (lf 1116994970222805003) (lf 12282175639) (lf 12282175639)) (node (lf 12953460881) (lf 8855337974269622157364) (lf 12953460881) (lf 12953460881)) (node (lf 62127843418185) (lf 1103473179177041956) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121147495) (lf 738672808166719510) (lf 8121147495) (lf 8121147495))) (node (node (lf 14966579355) (lf 1080989262411497483) (lf 14966579355) (lf 14966579355)) (node (lf 136901614280857) (lf 9150666024534118629430) (lf 136901614280857) (lf 136901614280857)) (node (lf 122059885166742) (lf 134706147213386) (lf 122059885166742) (lf 122059885166742)) (node (lf 3227925) (lf 101165807894560) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 548875) (lf 3309861) (lf 936849888569327652) (lf 548875)) (node (lf 88521223381137) (lf 837764098891923500) (lf 88521223381137) (lf 88521223381137)) (node (lf 855786745484361882) (lf 8412697184591615311930) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14899962010) (lf 828744803935240200) (lf 14899962010) (lf 14899962010))) (node (node (lf 352267) (lf 98966248185908) (lf 936853188446388286) (lf 352267)) (node (lf 11745419427) (lf 1080983767537811546) (lf 11745419427) (lf 11745419427)) (node (lf 55531042086981) (lf 8043735291414593568844) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040911075) (lf 747674506507747340) (lf 16040911075) (lf 16040911075))) (node (node (lf 10805715085) (lf 819754097556504628) (lf 10805715085) (lf 10805715085)) (node (lf 3288719403) (lf 7822320301741961707564) (lf 3288719403) (lf 3288719403)) (node (lf 12175256454401242972170) (lf 1103490769752735756) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 1080995317645164718) (lf 738675003700232212) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 102815008792731) (lf 954873077803057159) (lf 102815008792731) (lf 102815008792731)) (node (lf 6863008549520194945170) (lf 9150666023434607001652) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 132505178579089) (lf 134701315194918) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007277) (lf 6493974574551758274586) (lf 2007277) (lf 2007277)))) (node (node (node (lf 1597579) (lf 3309873) (lf 101166210433062) (lf 1597579)) (node (lf 1335331) (lf 1116991673835913268) (lf 1335331) (lf 1335331)) (node (lf 105015911309487) (lf 7822338327135587500096) (lf 105015911309487) (lf 105015911309487)) (node (lf 1008928926708908190) (lf 720650713075810312) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 112710479093893) (lf 126454038577163) (lf 114361558040656) (lf 112710479093893)) (node (lf 12416589989) (lf 8486313007608072929308) (lf 12416589989) (lf 12416589989)) (node (lf 125907840311429) (lf 8486529211176512684116) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504023753) (lf 6051225687487578062860) (lf 15504023753) (lf 15504023753))) (node (node (lf 5570224147) (lf 837769595577647158) (lf 5570224147) (lf 5570224147)) (node (lf 16040452267) (lf 8855419034664868462636) (lf 16040452267) (lf 16040452267)) (node (lf 114362968211596) (lf 134704133701652) (lf 114362968211596) (lf 114362968211596)) (node (lf 17248952529) (lf 855774093314916372) (lf 17248952529) (lf 17248952529))) (node (node (lf 18143888187405) (lf 1117004867103031372) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015777091751) (lf 8486403093894271664182) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698586323) (lf 1103503966308384816) (lf 14698586323) (lf 14698586323)) (node (lf 3195139) (lf 7305703371390492999706) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9463472261) (lf 3244363) (lf 792726998811541546) (lf 9463472261)) (node (lf 1351717) (lf 1008908581313708090) (lf 1351717) (lf 1351717)) (node (lf 141300197744825) (lf 8486511185782886891584) (lf 141300197744825) (lf 141300197744825)) (node (lf 123709957996704) (lf 855785093397463048) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 385031) (lf 918820090991050763) (lf 999903577189843006) (lf 385031)) (node (lf 10994520702000933650442) (lf 9150503880653881835548) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 15503794375) (lf 8855464099248444571744) (lf 15503794375) (lf 15503794375)) (node (lf 16040960227) (lf 7305658327697637818380) (lf 16040960227) (lf 16040960227))) (node (node (lf 10182981059645083369476) (lf 1116992771199516683) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11216124835161333661712) (lf 9150422829054728552500) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14966989007) (lf 1103472079396962336) (lf 14966989007) (lf 14966989007)) (node (lf 2023635) (lf 891820483057057812) (lf 2023635) (lf 2023635))) (node (node (lf 2080595991) (lf 1117012562409111563) (lf 2080595991) (lf 2080595991)) (node (lf 101717107974297) (lf 8486484158687564480566) (lf 101717107974297) (lf 101717107974297)) (node (lf 134154714497220) (lf 1103496271069052996) (lf 134154714497220) (lf 134154714497220)) (node (lf 3244301) (lf 828753601639006240) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1122313) (lf 3285391) (lf 1071957878195994672) (lf 1122313)) (node (lf 11611185285) (lf 1026930676404617288) (lf 11611185285) (lf 11611185285)) (node (lf 5570617411) (lf 8855392028460266979400) (lf 5570617411) (lf 5570617411)) (node (lf 1859747) (lf 7674728314962298044424) (lf 1859747) (lf 1859747))) (node (node (lf 1433759) (lf 864785690750451723) (lf 1071971067906162768) (lf 1433759)) (node (lf 26391299309604) (lf 7379508371979579588652) (lf 26391299309604) (lf 26391299309604)) (node (lf 396360752573218824) (lf 1103478674856214536) (lf 396360752573218824) (lf 396360752573218824)) (node (lf 15906676941) (lf 855760900920426508) (lf 15906676941) (lf 15906676941))) (node (node (lf 88520954929289) (lf 918839882200645643) (lf 88520954929289) (lf 88520954929289)) (node (lf 8855301943827497320592) (lf 9150503893848021368884) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 53331750363153) (lf 1103486373316771876) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986798647) (lf 7305703369191469744150) (lf 7986798647) (lf 7986798647))) (node (node (lf 1318945) (lf 1080990361923141643) (lf 1318945) (lf 1318945)) (node (lf 16711622809) (lf 8265006138411358617658) (lf 16711622809) (lf 16711622809)) (node (lf 1108007568218308758) (lf 134705073340504) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3211543) (lf 855771896036704288) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260711) (lf 7674737337554715590692) (lf 77978150488493595035746308)) (node (lf 123705863938193) (lf 1008900884732313644) (lf 123705863938193) (lf 123705863938193)) (node (lf 35738356211759) (lf 8486511182484352008250) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332690034767) (lf 675614716802023432) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 1400971) (lf 105563317338119) (lf 891820490707484740) (lf 1400971)) (node (lf 15503646887) (lf 1080987066072694880) (lf 15503646887) (lf 15503646887)) (node (lf 97926681115943859833552900) (lf 9150593979034708475980) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911047) (lf 855760899175251980) (lf 16040911047) (lf 16040911047))) (node (node (lf 11879456905) (lf 918833285130780683) (lf 11879456905) (lf 11879456905)) (node (lf 3154468903) (lf 8855337969871575646252) (lf 3154468903) (lf 3154468903)) (node (lf 44535388921869) (lf 1103503963892465676) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584202800) (lf 855768595756695572) (lf 7584202800) (lf 7584202800))) (node (node (lf 120409073885339) (lf 1035937872303685643) (lf 120409073885339) (lf 120409073885339)) (node (lf 29140413874196) (lf 8412553067204515938358) (lf 29140413874196) (lf 29140413874196)) (node (lf 132506252353681) (lf 1103486373719425066) (lf 132506252353681) (lf 132506252353681)) (node (lf 7919747134) (lf 720660608680460314) (lf 7919747134) (lf 7919747134)))) (node (node (node (lf 7158066364012550996100) (lf 3227973) (lf 1071957877524906022) (lf 7158066364012550996100)) (node (lf 2886000675) (lf 954863186761908278) (lf 2886000675) (lf 2886000675)) (node (lf 864796144299327646) (lf 9150503900445091135552) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 53332689952801) (lf 828753600028393480) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 7526974222789667537028) (lf 136349643374603) (lf 130854232637528) (lf 7526974222789667537028)) (node (lf 1515685) (lf 9150404801462079504412) (lf 1515685) (lf 1515685)) (node (lf 8412634141899923931268) (lf 9150621005030519259220) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2040039) (lf 7010456379322219577356) (lf 2040039) (lf 2040039))) (node (node (lf 12013756563) (lf 900819990360948790) (lf 12013756563) (lf 12013756563)) (node (lf 8781505959783715651750) (lf 9150593961442522431532) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1695823) (lf 134702523662358) (lf 1695823) (lf 1695823)) (node (lf 974947) (lf 792726996127137812) (lf 974947) (lf 974947))) (node (node (lf 17594132365324) (lf 1035944469373550603) (lf 17594132365324) (lf 17594132365324)) (node (lf 105015642841239) (lf 8043699250522946633782) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728707) (lf 16443179082) (lf 1728707) (lf 1728707)) (node (lf 3293443) (lf 101165405126682) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221601413) (lf 3244369) (lf 101166478983210) (lf 13221601413)) (node (lf 55528894341157) (lf 1116994972370796602) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115288670369) (lf 8855464081656258527296) (lf 106115288670369) (lf 106115288670369)) (node (lf 1859683) (lf 936849886690279432) (lf 1859683) (lf 1859683))) (node (node (lf 81605370723245044590002182) (lf 1008892087766876188) (lf 107758045708356) (lf 81605370723245044590002182)) (node (lf 11611234467) (lf 9150539909450900865052) (lf 11611234467) (lf 11611234467)) (node (lf 1646665) (lf 9150666047623862812768) (lf 1646665) (lf 1646665)) (node (lf 15973843170) (lf 828759097855049740) (lf 15973843170) (lf 15973843170))) (node (node (lf 10256632915856606773254) (lf 918836583665713163) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16174686383) (lf 8265006135112823734324) (lf 16174686383) (lf 16174686383)) (node (lf 16040845519) (lf 1103486373048336416) (lf 16040845519) (lf 16040845519)) (node (lf 1728691) (lf 999907975236206612) (lf 1728691) (lf 1728691))) (node (node (lf 6375596055) (lf 1035951066443415563) (lf 6375596055) (lf 6375596055)) (node (lf 136902151184567) (lf 8486511180285328752694) (lf 136902151184567) (lf 136902151184567)) (node (lf 14967005383) (lf 134703462563910) (lf 14967005383) (lf 14967005383)) (node (lf 3162383) (lf 765699903489130528) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1188989884648439812) (lf 3187075) (lf 855780692129726512) (lf 1188989884648439812)) (node (lf 15369281669) (lf 954875281389813836) (lf 15369281669) (lf 15369281669)) (node (lf 14161600707) (lf 8855419050058031251528) (lf 14161600707) (lf 14161600707)) (node (lf 6778798116) (lf 7674737322161552801800) (lf 6778798116) (lf 6778798116))) (node (node (lf 1187857) (lf 954857684640038923) (lf 1187857) (lf 1187857)) (node (lf 97318390292645) (lf 6863008545114027376684) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027399367) (lf 1103490769484300296) (lf 14027399367) (lf 14027399367)) (node (lf 7584211047) (lf 7674737324360576057356) (lf 7584211047) (lf 7584211047))) (node (node (lf 87971199107208) (lf 981890277923356679) (lf 87971199107208) (lf 87971199107208)) (node (lf 3557187619) (lf 9150539922645040398388) (lf 3557187619) (lf 3557187619)) (node (lf 101553901350691461298487312) (lf 1103496268921569316) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023655) (lf 936849887629803542) (lf 2023655) (lf 2023655))) (node (node (lf 53330676293649) (lf 1117019160754192486) (lf 53330676293649) (lf 53330676293649)) (node (lf 34088820293674) (lf 7822320309438543102010) (lf 34088820293674) (lf 34088820293674)) (node (lf 66526963769417) (lf 7305541231908302716936) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326231) (lf 891800692116209696) (lf 3326231) (lf 3326231)))))) (node (node (node (node (node (lf 90117) (lf 3326235) (lf 7010528450110397169700) (lf 90117)) (node (lf 10625756967207516209168) (lf 954848893110747164) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 105015911276699) (lf 9150485882748046737466) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909840411) (lf 101164196724744) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 110511187435657) (lf 100064618266635) (lf 96762929430576) (lf 110511187435657)) (node (lf 30239724199971) (lf 981901277200597076) (lf 30239724199971) (lf 30239724199971)) (node (lf 55530236715075) (lf 9150593976835685220424) (lf 55530236715075) (lf 55530236715075)) (node (lf 15369543845) (lf 999873890375893000) (lf 15369543845) (lf 15369543845))) (node (node (lf 2214731785) (lf 1008900883859898412) (lf 2214731785) (lf 2214731785)) (node (lf 130303739076749) (lf 9150422824656682041388) (lf 130303739076749) (lf 130303739076749)) (node (lf 13490495625) (lf 1103512759717183496) (lf 13490495625) (lf 13490495625)) (node (lf 13503521126143398363182) (lf 999876089399033868) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1269787) (lf 1026926274868150283) (lf 1269787) (lf 1269787)) (node (lf 12148170915) (lf 8412724202890844700724) (lf 12148170915) (lf 12148170915)) (node (lf 123709085573321) (lf 1103478676869480486) (lf 123709085573321) (lf 123709085573321)) (node (lf 991350) (lf 891795195497594902) (lf 991350) (lf 991350)))) (node (node (node (lf 1597573) (lf 3244331) (lf 828755801064947750) (lf 1597573)) (node (lf 123708011454609) (lf 900818891721736244) (lf 123708011454609) (lf 123708011454609)) (node (lf 4228341815) (lf 7527172407557188288576) (lf 4228341815) (lf 4228341815)) (node (lf 15101321435) (lf 7674539163777948139528) (lf 15101321435) (lf 15101321435))) (node (node (lf 81000834017446539126980612) (lf 116558434230356) (lf 1071964475802632260) (lf 81000834017446539126980612)) (node (lf 11208532105) (lf 1117019161626607718) (lf 11208532105) (lf 11208532105)) (node (lf 125908377182403) (lf 8486484175180238897236) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143526567) (lf 76971719688204) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7674638256168252833928) (lf 1035926877187244043) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449600047) (lf 8412670155297269645356) (lf 7449600047) (lf 7449600047)) (node (lf 42336164282380) (lf 134701314785300) (lf 42336164282380) (lf 42336164282380)) (node (lf 17248952559) (lf 101165807435796) (lf 17248952559) (lf 17248952559))) (node (node (lf 8043492070650799079562) (lf 1117002668079775816) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 134152768102564) (lf 8265006136212335362102) (lf 134152768102564) (lf 134152768102564)) (node (lf 8855446076609906933904) (lf 1103512761998884906) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 17249018049) (lf 738675007189975066) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 4630585349) (lf 3211591) (lf 891803990651093030) (lf 4630585349)) (node (lf 15235063971) (lf 1080963976328511542) (lf 15235063971) (lf 15235063971)) (node (lf 35738356162593) (lf 9150539929242110165056) (lf 35738356162593) (lf 35738356162593)) (node (lf 436900846807679008) (lf 8191102041038283653128) (lf 436900846807679008) (lf 436900846807679008))) (node (node (lf 253969) (lf 819740903416971292) (lf 891817184790626366) (lf 253969)) (node (lf 828759099600830600) (lf 8855301932278463594524) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12027628456416746422278) (lf 9150593986731289870426) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 2040037) (lf 6272613637970259607564) (lf 2040037) (lf 2040037))) (node (node (lf 46732801122323) (lf 1008906381149601846) (lf 46732801122323) (lf 46732801122323)) (node (lf 62126769446957) (lf 7822239241346715402292) (lf 62126769446957) (lf 62126769446957)) (node (lf 5302214727) (lf 134702523695130) (lf 5302214727) (lf 5302214727)) (node (lf 679987) (lf 107764488110100) (lf 679987) (lf 679987))) (node (node (lf 10537353356) (lf 1117009263874179083) (lf 10537353356) (lf 10537353356)) (node (lf 9076653869361651925158) (lf 8265096208204882935862) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48933972369477) (lf 1103489673596534846) (lf 48933972369477) (lf 48933972369477)) (node (lf 3211529) (lf 882790195266093082) (lf 3211529) (lf 3211529)))) (node (node (node (lf 188423) (lf 3211609) (lf 891806190613872682) (lf 188423)) (node (lf 10773348927598900822020) (lf 1026926278358106176) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1153027620231119008) (lf 7822338331533634011208) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1876195) (lf 7305766411889671651336) (lf 1876195) (lf 1876195))) (node (node (lf 1695889) (lf 1080949679992307723) (lf 108857557336134) (lf 1695889)) (node (lf 12550758563) (lf 8486511165991677591580) (lf 12550758563) (lf 12550758563)) (node (lf 44535120453641) (lf 1103458883646619656) (lf 44535120453641) (lf 44535120453641)) (node (lf 1974509) (lf 891813890684928012) (lf 1974509) (lf 1974509))) (node (node (lf 10268893331) (lf 1035930177937129530) (lf 10268893331) (lf 10268893331)) (node (lf 106114751766673) (lf 8043681235024925491252) (lf 106114751766673) (lf 106114751766673)) (node (lf 62127843434569) (lf 134700912541728) (lf 62127843434569) (lf 62127843434569)) (node (lf 2007221) (lf 7305604289999667413014) (lf 2007221) (lf 2007221))) (node (node (lf 14966595743) (lf 1117015860944044043) (lf 14966595743) (lf 14966595743)) (node (lf 106115288703129) (lf 9150611981338590085174) (lf 106115288703129) (lf 106115288703129)) (node (lf 16577716375) (lf 134704133701706) (lf 16577716375) (lf 16577716375)) (node (lf 3326223) (lf 891813892027105312) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 155655) (lf 3277089) (lf 882806693040783396) (lf 155655)) (node (lf 106113677910169) (lf 1035913686403563548) (lf 106113677910169) (lf 106113677910169)) (node (lf 104466155454618) (lf 8486457139288823463994) (lf 104466155454618) (lf 104466155454618)) (node (lf 122610245066907) (lf 74772696432648) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 1138699) (lf 94568200896523) (lf 882809992917844030) (lf 1138699)) (node (lf 10847144912192639614982) (lf 1117009266021957716) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 46734412161093) (lf 8855473093253559795784) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029808136231) (lf 693631310173995020) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 5436088337) (lf 1116987273641295879) (lf 5436088337) (lf 5436088337)) (node (lf 1062944631225090188) (lf 8855301941074556616748) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 99739700883462732043010058) (lf 1103473177566429196) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507192058031) (lf 720658405899026452) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 85232590831888008332066826) (lf 1080969471201902603) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12282388627) (lf 9150611980239078457396) (lf 12282388627) (lf 12282388627)) (node (lf 114912724066449) (lf 1103490771497566246) (lf 114912724066449) (lf 114912724066449)) (node (lf 1153058410315284664) (lf 1071939182068957206) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 1597575) (lf 3211569) (lf 855785095410728998) (lf 1597575)) (node (lf 8265006124671624773776) (lf 1026919681288339508) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115691405471) (lf 8486403099391829803072) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101321375) (lf 7231844327605877866504) (lf 15101321375) (lf 15101321375))) (node (node (lf 112710479126669) (lf 125354527219812) (lf 114361557975114) (lf 112710479126669)) (node (lf 1450151) (lf 9150359765465805717532) (lf 1450151) (lf 1450151)) (node (lf 117111478853765) (lf 8486511196778003169364) (lf 117111478853765) (lf 117111478853765)) (node (lf 9076870067985174806694) (lf 7305586270103599759372) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3422724115) (lf 1116991671687872523) (lf 3422724115) (lf 3422724115)) (node (lf 16040468655) (lf 8265123224305089069100) (lf 16040468655) (lf 16040468655)) (node (lf 130306155323533) (lf 134703328296980) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507191877809) (lf 765702099425329172) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 18143888236565) (lf 1080976068271767563) (lf 18143888236565) (lf 18143888236565)) (node (lf 65424633159703) (lf 7822320307239519846454) (lf 65424633159703) (lf 65424633159703)) (node (lf 5704933443) (lf 134701986168880) (lf 5704933443) (lf 5704933443)) (node (lf 1157561459784024256) (lf 6494019610548032061466) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 2483200005) (lf 3342663) (lf 999890383050309670) (lf 2483200005)) (node (lf 12013887651) (lf 918836588766134330) (lf 12013887651) (lf 12013887651)) (node (lf 4362469408) (lf 8855419045659984740416) (lf 4362469408) (lf 4362469408)) (node (lf 141302345490593) (lf 7305703361494888349704) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 253963) (lf 864776899690758172) (lf 936853182003937342) (lf 253963)) (node (lf 90067113590792198824411146) (lf 8412616103305648078876) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12027736546106338197510) (lf 9150621008329054142554) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1974473) (lf 828752500785184780) (lf 1974473) (lf 1974473))) (node (node (lf 46732801122309) (lf 1080963975187660854) (lf 46732801122309) (lf 46732801122309)) (node (lf 11216124826914795126800) (lf 7379535397975390371892) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 7449731143) (lf 1103496268250480666) (lf 7449731143) (lf 7449731143)) (node (lf 2007251) (lf 12348751892) (lf 2007251) (lf 2007251))) (node (node (lf 2214846487) (lf 1026940571136852058) (lf 2214846487) (lf 2214846487)) (node (lf 9076653868811560468630) (lf 9150539923744552026166) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48384216547348) (lf 134702925807678) (lf 48384216547348) (lf 48384216547348)) (node (lf 3326217) (lf 84668301525018) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1237127) (lf 3211615) (lf 101166881521712) (lf 1237127)) (node (lf 15369281699) (lf 918844285347528776) (lf 15369281699) (lf 15369281699)) (node (lf 4765294659) (lf 8265096218100487585864) (lf 4765294659) (lf 4765294659)) (node (lf 15504007363) (lf 8781505937789120135176) (lf 15504007363) (lf 15504007363))) (node (node (lf 1302663) (lf 819749693805658123) (lf 122052099637322) (lf 1302663)) (node (lf 26941055131661) (lf 9150611967044938924060) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933166948361) (lf 1103469878763061256) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175177957) (lf 999900281742016524) (lf 16175177957) (lf 16175177957))) (node (node (lf 12282159251) (lf 1116994971498381370) (lf 12282159251) (lf 12282159251)) (node (lf 16174817457) (lf 9150485879449511854132) (lf 16174817457) (lf 16174817457)) (node (lf 62128917192781) (lf 1103475378200330276) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147447) (lf 828753600967917590) (lf 8121147447) (lf 8121147447))) (node (node (lf 12819095703) (lf 1117018060974129252) (lf 12819095703) (lf 12819095703)) (node (lf 12953526425) (lf 7379562422871689527354) (lf 12953526425) (lf 12953526425)) (node (lf 135254830104726) (lf 134704133767248) (lf 135254830104726) (lf 135254830104726)) (node (lf 3277077) (lf 1071957877122252832) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 286739) (lf 3162407) (lf 101166076330020) (lf 286739)) (node (lf 106113677893785) (lf 900814493675225132) (lf 106113677893785) (lf 106113677893785)) (node (lf 1564735) (lf 8855419042361449857082) (lf 1564735) (lf 1564735)) (node (lf 14698561690) (lf 7231799291609604079624) (lf 14698561690) (lf 14698561690))) (node (node (lf 614411) (lf 100065759780918) (lf 104465953390654) (lf 614411)) (node (lf 12282290339) (lf 1117012564556841050) (lf 12282290339) (lf 12282290339)) (node (lf 97926090784102505085681668) (lf 8855392030659290234956) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007367) (lf 765688905285664780) (lf 15504007367) (lf 15504007367))) (node (node (lf 11879456909) (lf 837768490630152203) (lf 11879456909) (lf 11879456909)) (node (lf 3288719399) (lf 8265042159511796252716) (lf 3288719399) (lf 3288719399)) (node (lf 12175256455500754599946) (lf 134699570249740) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1974385) (lf 765696601867108372) (lf 1974385) (lf 1974385))) (node (node (lf 120407194837147) (lf 1008916274136809479) (lf 120407194837147) (lf 120407194837147)) (node (lf 1482805) (lf 7379535399074901999670) (lf 1482805) (lf 1482805)) (node (lf 132506252353737) (lf 1103503965637296166) (lf 132506252353737) (lf 132506252353737)) (node (lf 17181868268) (lf 828750302701420570) (lf 17181868268) (lf 17181868268)))) (node (node (node (lf 1335443) (lf 3350935) (lf 936849888703545382) (lf 1335443)) (node (lf 2617548835) (lf 837769596450062390) (lf 2617548835) (lf 2617548835)) (node (lf 105015911309471) (lf 8043699256020504772672) (lf 105015911309471) (lf 105015911309471)) (node (lf 1843297) (lf 7305649318299359805448) (lf 1843297) (lf 1843297))) (node (node (lf 112711552835717) (lf 131951596986480) (lf 999913478834339920) (lf 112711552835717)) (node (lf 11879620745) (lf 9150395794262824747036) (lf 11879620745) (lf 11879620745)) (node (lf 125908377182341) (lf 8855464092651374805076) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892581) (lf 6272586616372495335436) (lf 1892581) (lf 1892581))) (node (node (lf 10403111059) (lf 864791188308672523) (lf 10403111059) (lf 10403111059)) (node (lf 12819226791) (lf 9150566939844758159404) (lf 12819226791) (lf 12819226791)) (node (lf 129756332400780) (lf 16442392596) (lf 129756332400780) (lf 129756332400780)) (node (lf 16174948529) (lf 891802890870751252) (lf 16174948529) (lf 16174948529))) (node (node (lf 17594132414484) (lf 981901276328181844) (lf 17594132414484) (lf 17594132414484)) (node (lf 105015777091735) (lf 8855337975369133785142) (lf 105015777091735) (lf 105015777091735)) (node (lf 14295916739) (lf 1103512762401538096) (lf 14295916739) (lf 14295916739)) (node (lf 3227907) (lf 792718202718519322) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11074084997) (lf 3342667) (lf 891813892698193962) (lf 11074084997)) (node (lf 29140078338083) (lf 1026922979823222842) (lf 29140078338083) (lf 29140078338083)) (node (lf 106115691323553) (lf 8855446067257749012544) (lf 106115691323553) (lf 106115691323553)) (node (lf 140752589668512) (lf 882806691161735176) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 385055) (lf 954848892238331932) (lf 1071961172301512766) (lf 385055)) (node (lf 102816082665643) (lf 8412670146501176623132) (lf 102816082665643) (lf 102816082665643)) (node (lf 15503777987) (lf 9150612004428334268512) (lf 15503777987) (lf 15503777987)) (node (lf 16040960171) (lf 747674508923813900) (lf 16040960171) (lf 16040960171))) (node (node (lf 83418980840616371454885892) (lf 1116992772475125814) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11879702701) (lf 7379562419573154644020) (lf 11879702701) (lf 11879702701)) (node (lf 16040730831) (lf 1103473178908606496) (lf 16040730831) (lf 16040730831)) (node (lf 2023603) (lf 107758045659156) (lf 2023603) (lf 2023603))) (node (node (lf 4228112411) (lf 1117012563684425818) (lf 4228112411) (lf 4228112411)) (node (lf 136901614297269) (lf 8855419040162426601526) (lf 136901614297269) (lf 136901614297269)) (node (lf 16376307922) (lf 134703328460868) (lf 16376307922) (lf 16376307922)) (node (lf 3260685) (lf 7305658338692754096160) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1188959098322862084) (lf 3309935) (lf 7231979457584931782704) (lf 1188959098322862084)) (node (lf 15369347237) (lf 1035937875659374664) (lf 15369347237) (lf 15369347237)) (node (lf 13356277955) (lf 9150539933640156676168) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 882780299661443080) (lf 1876069) (lf 1876069))) (node (node (lf 1695903) (lf 900814488306286599) (lf 1695903) (lf 1695903)) (node (lf 26391299309580) (lf 8043591158634331406380) (lf 26391299309580) (lf 26391299309580)) (node (lf 114912455614661) (lf 134702523547656) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676909) (lf 7305793435686459179020) (lf 15906676909) (lf 15906676909))) (node (node (lf 101715631349911) (lf 954868679756480519) (lf 101715631349911) (lf 101715631349911)) (node (lf 1466419) (lf 8265096207105371308084) (lf 1466419) (lf 1466419)) (node (lf 62127843385361) (lf 1103489671851704356) (lf 62127843385361) (lf 62127843385361)) (node (lf 16712130791) (lf 792716003695263766) (lf 16712130791) (lf 16712130791))) (node (node (lf 35736342749213) (lf 1117019159478976519) (lf 35736342749213) (lf 35736342749213)) (node (lf 9150449853405433594008) (lf 8412580091001303466042) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 53332287332425) (lf 134706147213400) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227927) (lf 8191210140623480274976) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1106053) (lf 3309863) (lf 891802892078989348) (lf 1106053)) (node (lf 123708011454621) (lf 1035922482496585772) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738356211743) (lf 9150593969139103825978) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510338139) (lf 8191029983444245594120) (lf 6510338139) (lf 6510338139))) (node (node (lf 1155085) (lf 109961364430920) (lf 107764488159300) (lf 1155085)) (node (lf 127005875298467) (lf 1117015863091724384) (lf 127005875298467) (lf 127005875298467)) (node (lf 112713432342723) (lf 9150611993433217990732) (lf 112713432342723) (lf 112713432342723)) (node (lf 16040911015) (lf 882782497342128140) (lf 16040911015) (lf 16040911015))) (node (node (lf 14026940553) (lf 954862086109429812) (lf 14026940553) (lf 14026940553)) (node (lf 4228243499) (lf 9150485875051465343020) (lf 4228243499) (lf 4228243499)) (node (lf 42336231399437) (lf 1103512759985618956) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129789599792) (lf 891797393312530452) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 120407194820755) (lf 1080973870792310856) (lf 120407194820755) (lf 120407194820755)) (node (lf 3557064724) (lf 9150422830154240180278) (lf 3557064724) (lf 3557064724)) (node (lf 8855446076609906966728) (lf 1103489672254357546) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 7919616062) (lf 6272631660065350516762) (lf 7919616062) (lf 7919616062)))) (node (node (node (lf 1089541) (lf 3260741) (lf 7231979452087373643814) (lf 1089541)) (node (lf 3422904355) (lf 981884784526180406) (lf 3422904355) (lf 3422904355)) (node (lf 864796144299262110) (lf 8265096213702441074752) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332287299617) (lf 7231871349203642138632) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 7527046280383705464964) (lf 136349643530360) (lf 7305793463174249873470) (lf 7527046280383705464964)) (node (lf 1351817) (lf 8043618171436002656284) (lf 1351817) (lf 1351817)) (node (lf 8412670170696942895236) (lf 9150666041026793046100) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892553) (lf 7305604284502109274124) (lf 1892553) (lf 1892553))) (node (node (lf 14161240211) (lf 918834388870463542) (lf 14161240211) (lf 14161240211)) (node (lf 1450033) (lf 9150611975841031946284) (lf 1450033) (lf 1450033)) (node (lf 5436465227) (lf 1103489670912180246) (lf 5436465227) (lf 5436465227)) (node (lf 974931) (lf 855777391849848852) (lf 974931) (lf 974931))) (node (node (lf 88521223397517) (lf 1080980466318344199) (lf 88521223397517) (lf 88521223397517)) (node (lf 100617327796375) (lf 8412634131997808754742) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728659) (lf 134704134553680) (lf 1728659) (lf 1728659)) (node (lf 3318163) (lf 936849887898239002) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221798021) (lf 3260753) (lf 855777392655319082) (lf 13221798021)) (node (lf 55528894275589) (lf 900825488791502912) (lf 55528894275589) (lf 55528894275589)) (node (lf 141300197695649) (lf 9150611986836148224064) (lf 141300197695649) (lf 141300197695649)) (node (lf 6913040483) (lf 101164197281800) (lf 6913040483) (lf 6913040483))) (node (node (lf 1187979) (lf 1026906483658555403) (lf 936856480538820676) (lf 1187979)) (node (lf 12550774955) (lf 8265123215508996046876) (lf 12550774955) (lf 12550774955)) (node (lf 44535120453701) (lf 8855473108646722584676) (lf 44535120453701) (lf 44535120453701)) (node (lf 130857723248810) (lf 7305703363693911605260) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1252017190627065862) (lf 954865381221548043) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 132504104607919) (lf 8855301945472603127860) (lf 132504104607919) (lf 132504104607919)) (node (lf 1071978771065200838) (lf 1103489671583268896) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 1108019663920054450) (lf 114354578604052) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 6375858207) (lf 1080987063388209159) (lf 6375858207) (lf 6375858207)) (node (lf 12416639129) (lf 8855446061760190873654) (lf 12416639129) (lf 12416639129)) (node (lf 14967005335) (lf 1103496271203270726) (lf 14967005335) (lf 14967005335)) (node (lf 3211535) (lf 828759099197227040) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1188989885118226438) (lf 3219847) (lf 7674728336952530599984) (lf 1188989885118226438)) (node (lf 125906229502117) (lf 1008918476918358092) (lf 125906229502117) (lf 125906229502117)) (node (lf 15235342531) (lf 9150566955237920948296) (lf 15235342531) (lf 15235342531)) (node (lf 55531914428452) (lf 891787498916200456) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 1140957193) (lf 954857688331354156) (lf 1140957193) (lf 1140957193)) (node (lf 97318390292621) (lf 7379517379178834346028) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912455614601) (lf 134699301814280) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129856897071) (lf 891789697939456012) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 101165808427158) (lf 981890277923356683) (lf 101165808427158) (lf 101165808427158)) (node (lf 3557187603) (lf 8412697181293080428596) (lf 3557187603) (lf 3557187603)) (node (lf 101553901350691461298454544) (lf 134701180977188) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16577781943) (lf 101165136805910) (lf 16577781943) (lf 16577781943))) (node (node (lf 10625612834976808796176) (lf 1117024658043895920) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 34088820293658) (lf 8265042167208377647162) (lf 34088820293658) (lf 34088820293658)) (node (lf 1549291054346960968) (lf 630578719588712456) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3162395) (lf 7674737335355692335136) (lf 3162395) (lf 3162395)))))) (node (node (node (node (node (lf 155653) (lf 3178785) (lf 7305676355290286866468) (lf 155653)) (node (lf 88521357631641) (lf 981870490875019292) (lf 88521357631641) (lf 88521357631641)) (node (lf 105015911211163) (lf 9150503897146556252218) (lf 105015911211163) (lf 105015911211163)) (node (lf 51683154083866) (lf 882780298318872584) (lf 51683154083866) (lf 51683154083866))) (node (node (lf 13490069641) (lf 85772108619804) (lf 936845485422542896) (lf 13490069641)) (node (lf 56628540203047) (lf 1008922874964869204) (lf 56628540203047) (lf 56628540203047)) (node (lf 46734412128323) (lf 8486529204579442917448) (lf 46734412128323) (lf 46734412128323)) (node (lf 9003074083391570215076) (lf 1071931485487562760) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 3288473609) (lf 1026915279751708683) (lf 3288473609) (lf 3288473609)) (node (lf 792728653582860428) (lf 7379562415175108132908) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027399305) (lf 134699569807372) (lf 14027399305) (lf 14027399305)) (node (lf 16175194343) (lf 1071933684510703628) (lf 16175194343) (lf 16175194343))) (node (node (lf 50031738724379) (lf 1035933476472012864) (lf 50031738724379) (lf 50031738724379)) (node (lf 12148170899) (lf 8486511179185817124916) (lf 12148170899) (lf 12148170899)) (node (lf 132506252353743) (lf 134702523793446) (lf 132506252353743) (lf 132506252353743)) (node (lf 8121139288) (lf 8191246163922941165590) (lf 8121139288) (lf 8121139288)))) (node (node (node (lf 1138823) (lf 3309867) (lf 828759099599880230) (lf 1138823)) (node (lf 7084274890716363292816) (lf 954862087250280500) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 4228309039) (lf 7822320312737077985344) (lf 4228309039) (lf 4228309039)) (node (lf 123710025195727) (lf 693629115311538184) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 95117487743109) (lf 119856969080922) (lf 936857586492899398) (lf 95117487743109)) (node (lf 1368229) (lf 1117024659184746608) (lf 1368229) (lf 1368229)) (node (lf 117111747322053) (lf 8855419056655101018196) (lf 117111747322053) (lf 117111747322053)) (node (lf 135805726941383) (lf 999876089398591500) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1204243) (lf 1080962874132037643) (lf 1204243) (lf 1204243)) (node (lf 11879702699) (lf 8486457131592242069548) (lf 11879702699) (lf 11879702699)) (node (lf 43985633050636) (lf 134701985955860) (lf 43985633050636) (lf 43985633050636)) (node (lf 16175194321) (lf 855771894291628052) (lf 16175194321) (lf 16175194321))) (node (node (lf 8043618172539944263818) (lf 1008918473160097803) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1499191) (lf 8412580088802280210486) (lf 1499191) (lf 1499191)) (node (lf 8855446076609772716176) (lf 134702523875376) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 17248952545) (lf 6272640667264605274138) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1409392645) (lf 3227975) (lf 7674737338654227218470) (lf 1409392645)) (node (lf 11476983971) (lf 1116992773347541046) (lf 11476983971) (lf 11476983971)) (node (lf 4362584112) (lf 8265123235300205346880) (lf 4362584112) (lf 4362584112)) (node (lf 53332220182560) (lf 7305676339897124077576) (lf 53332220182560) (lf 53332220182560))) (node (node (lf 385041) (lf 837755296490422283) (lf 7674737351848366751806) (lf 385041)) (node (lf 1400875) (lf 9150449837458353291292) (lf 1400875) (lf 1400875)) (node (lf 98531217785703672605851654) (lf 8486529214475047567450) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876169) (lf 828750301761896460) (lf 1876169) (lf 1876169))) (node (node (lf 29139004465157) (lf 1008906378532012043) (lf 29139004465157) (lf 29139004465157)) (node (lf 62125695672337) (lf 8043600170231632674868) (lf 62125695672337) (lf 62125695672337)) (node (lf 6375989323) (lf 1103489671180615706) (lf 6375989323) (lf 6375989323)) (node (lf 64877763379250) (lf 108863999754260) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 10738704524) (lf 1117009265149542484) (lf 10738704524) (lf 10738704524)) (node (lf 9076653869361651925142) (lf 8412670160794827784246) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 46734814781461) (lf 1103490773108179006) (lf 46734814781461) (lf 46734814781461)) (node (lf 3227913) (lf 891797393581326362) (lf 3227913) (lf 3227913)))) (node (node (node (lf 319495) (lf 3227993) (lf 936842186887659562) (lf 319495)) (node (lf 10773348927599370608644) (lf 1035933477612863552) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1153027620231053472) (lf 8486421118188385828936) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15369789635) (lf 7674701293364533772296) (lf 15369789635) (lf 15369789635))) (node (node (lf 1302667) (lf 1116978478555529244) (lf 936857580050448454) (lf 1302667)) (node (lf 6862972516324592599178) (lf 8855446047466539712540) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 48933166964745) (lf 134699301371912) (lf 48933166964745) (lf 48933166964745)) (node (lf 1941733) (lf 101164465602572) (lf 1941733) (lf 1941733))) (node (node (lf 100615985504407) (lf 1035930175722176523) (lf 100615985504407) (lf 100615985504407)) (node (lf 132504104607917) (lf 8265042163909842763828) (lf 132504104607917) (lf 132504104607917)) (node (lf 62128917192783) (lf 1103503965234642976) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023543) (lf 7305631311597431685142) (lf 2023543) (lf 2023543))) (node (node (lf 10671579287) (lf 1117015862219309152) (lf 10671579287) (lf 10671579287)) (node (lf 12416622745) (lf 8855473083357955145782) (lf 12416622745) (lf 12416622745)) (node (lf 16577519767) (lf 16442392650) (lf 16577519767) (lf 16577519767)) (node (lf 3178773) (lf 101165807779872) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 155659) (lf 3326241) (lf 891813892295540772) (lf 155659)) (node (lf 123705863954585) (lf 1080949682677350428) (lf 123705863954585) (lf 123705863954585)) (node (lf 104466155389082) (lf 8855392020763685584954) (lf 104466155389082) (lf 104466155389082)) (node (lf 14899962066) (lf 999873890375335944) (lf 14899962066) (lf 14899962066))) (node (node (lf 106507) (lf 94568201674796) (lf 891817192172601406) (lf 106507)) (node (lf 10847144912193109417990) (lf 1008926173499752538) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 55530505183301) (lf 9150620998433449492552) (lf 55530505183301) (lf 55530505183301)) (node (lf 531485236082262086) (lf 720652908340871180) (lf 531485236082262086) (lf 531485236082262086))) (node (node (lf 5436219409) (lf 1116987273641295883) (lf 5436219409) (lf 5436219409)) (node (lf 1062946280693858444) (lf 9150449846254446313516) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12175202411205714526218) (lf 134702523580428) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16040911055) (lf 765694402843820052) (lf 16040911055) (lf 16040911055))) (node (node (lf 85232590957988797898440714) (lf 1116998269764829248) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12550824099) (lf 8855473082258443518004) (lf 12550824099) (lf 12550824099)) (node (lf 132506252353741) (lf 134701315080230) (lf 132506252353741) (lf 132506252353741)) (node (lf 2105589) (lf 6051252716781923729434) (lf 2105589) (lf 2105589)))) (node (node (node (lf 1204363) (lf 3244337) (lf 882806693175001126) (lf 1204363)) (node (lf 8265006124671624741008) (lf 1035926880543096884) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115691372719) (lf 8855337980866691924032) (lf 106115691372719) (lf 106115691372719)) (node (lf 14967070927) (lf 7305631303900850290696) (lf 14967070927) (lf 14967070927))) (node (node (lf 112711552868493) (lf 125354527252580) (lf 12348751946) (lf 112711552868493)) (node (lf 1515687) (lf 7379508363183486566428) (lf 1515687) (lf 1515687)) (node (lf 125908377247941) (lf 8855446078252865290324) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175128805) (lf 675616914885754892) (lf 16175128805) (lf 16175128805))) (node (node (lf 5570207763) (lf 1116991672963498036) (lf 5570207763) (lf 5570207763)) (node (lf 11745452199) (lf 8412697176895033917484) (lf 11745452199) (lf 11745452199)) (node (lf 130305886822541) (lf 134703462531092) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175177937) (lf 792723697592205332) (lf 16175177937) (lf 16175177937))) (node (node (lf 18143888236557) (lf 1117004865827602439) (lf 18143888236557) (lf 18143888236557)) (node (lf 531458844581576742) (lf 8265042165009354391606) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 5704933395) (lf 1103496269726875696) (lf 5704933395) (lf 5704933395)) (node (lf 3162371) (lf 7010528444612839030810) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630683653) (lf 3162443) (lf 1071947978161979430) (lf 4630683653)) (node (lf 15235113123) (lf 954865385785163834) (lf 15235113123) (lf 15235113123)) (node (lf 106115691389105) (lf 9150566950839874437184) (lf 106115691389105) (lf 106115691389105)) (node (lf 141302345375905) (lf 7674638242969750470664) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 385035) (lf 900805692213133323) (lf 8191291221909447508030) (lf 385035)) (node (lf 10994466657705893576714) (lf 8486403079600620503068) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13490512067) (lf 9150666044325327929434) (lf 13490512067) (lf 13490512067)) (node (lf 2040009) (lf 7010501415318493364236) (lf 2040009) (lf 2040009))) (node (node (lf 10182836931262867980292) (lf 1080963973643681803) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 91882494649641645491191824) (lf 8043618184630142189620) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 7449862223) (lf 134700509888538) (lf 7449862223) (lf 7449862223)) (node (lf 2007219) (lf 130854232637460) (lf 2007219) (lf 2007219))) (node (node (lf 4228128799) (lf 1035947767908483083) (lf 4228128799) (lf 4228128799)) (node (lf 106115288719541) (lf 8265123229802647207990) (lf 106115288719541) (lf 106115288719541)) (node (lf 46734747664404) (lf 1103490773510832196) (lf 46734747664404) (lf 46734747664404)) (node (lf 3178765) (lf 936833390794637338) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1368199) (lf 3318163) (lf 936849889374634032) (lf 1368199)) (node (lf 125905692565667) (lf 954873082366558280) (lf 125905692565667) (lf 125905692565667)) (node (lf 5033730115) (lf 8412670170690432434248) (lf 5033730115) (lf 5033730115)) (node (lf 15504007331) (lf 7305793433487435923464) (lf 15504007331) (lf 15504007331))) (node (node (lf 1433735) (lf 819749699509993516) (lf 130849266401354) (lf 1433735)) (node (lf 24741897609229) (lf 9150620974244193681436) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933703852041) (lf 1103472077786349576) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175177933) (lf 7231979437793722482700) (lf 16175177933) (lf 16175177933))) (node (node (lf 12282224791) (lf 900825483422728199) (lf 12282224791) (lf 12282224791)) (node (lf 16174686353) (lf 8265060178308352278580) (lf 16174686353) (lf 16174686353)) (node (lf 53331750395921) (lf 1103478676735262756) (lf 53331750395921) (lf 53331750395921)) (node (lf 974951) (lf 7305658333195195957270) (lf 974951) (lf 974951))) (node (node (lf 14966579351) (lf 1117018059967332363) (lf 14966579351) (lf 14966579351)) (node (lf 16711688377) (lf 7822284280641524072506) (lf 16711688377) (lf 16711688377)) (node (lf 135254024700054) (lf 1103503968455868496) (lf 135254024700054) (lf 135254024700054)) (node (lf 3293461) (lf 7305766425083811184672) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 548883) (lf 3211559) (lf 7231979450987862016036) (lf 548883)) (node (lf 123705863938201) (lf 954857689203769388) (lf 123705863938201) (lf 123705863938201)) (node (lf 35738356244535) (lf 9150566947541339553850) (lf 35738356244535) (lf 35738356244535)) (node (lf 122060489244826) (lf 7305586267904576503816) (lf 122060489244826) (lf 122060489244826))) (node (node (lf 1155211) (lf 100065759813686) (lf 999903583229689918) (lf 1155211)) (node (lf 12282355879) (lf 1026943870544150624) (lf 12282355879) (lf 12282355879)) (node (lf 97926681079912863791333380) (lf 9150539935839179931724) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504007335) (lf 792710503452540940) (lf 15504007335) (lf 15504007335))) (node (node (lf 14026940557) (lf 837768496066019380) (lf 14026940557) (lf 14026940557)) (node (lf 4228259887) (lf 8412616112101741101100) (lf 4228259887) (lf 4228259887)) (node (lf 1679437) (lf 1103496267310956556) (lf 1679437) (lf 1679437)) (node (lf 62129856716849) (lf 792718200033984532) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 102814874558611) (lf 1026930675263766600) (lf 102814874558611) (lf 102814874558611)) (node (lf 3557179428) (lf 7822257256844736544822) (lf 3557179428) (lf 3557179428)) (node (lf 123709085524113) (lf 1103512761730449446) (lf 123709085524113) (lf 123709085524113)) (node (lf 7449862207) (lf 7010483408616565243930) (lf 7449862207) (lf 7449862207)))) (node (node (node (lf 1597587) (lf 3178821) (lf 101166210547750) (lf 1597587)) (node (lf 2885984291) (lf 864791194214334518) (lf 2885984291) (lf 2885984291)) (node (lf 7084410014100092207262) (lf 8412634137495366893632) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 53332690018385) (lf 7674584199774221926408) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 112711552966797) (lf 136349643374599) (lf 1071971072872398928) (lf 112711552966797)) (node (lf 1450149) (lf 7822239228152575868956) (lf 1450149) (lf 1450149)) (node (lf 8412670172896167502018) (lf 9150611997831264501844) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16175128777) (lf 6493947545257412608012) (lf 16175128777) (lf 16175128777))) (node (node (lf 12013723795) (lf 864791193341919286) (lf 12013723795) (lf 12013723795)) (node (lf 16040452263) (lf 8486511174787770613804) (lf 16040452263) (lf 16040452263)) (node (lf 129756131000460) (lf 134706147213332) (lf 129756131000460) (lf 129756131000460)) (node (lf 141303419117745) (lf 765703198936973332) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 17594132414476) (lf 1008922873824018516) (lf 17594132414476) (lf 17594132414476)) (node (lf 101717107859607) (lf 9150485880549023481910) (lf 101717107859607) (lf 101717107859607)) (node (lf 14295916691) (lf 134703329247300) (lf 14295916691) (lf 14295916691)) (node (lf 3252619) (lf 855785094605422618) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221568645) (lf 3178833) (lf 101166478868522) (lf 13221568645)) (node (lf 55528357404707) (lf 1035930179077980218) (lf 55528357404707) (lf 55528357404707)) (node (lf 141300197744817) (lf 9150593972437638709312) (lf 141300197744817) (lf 141300197744817)) (node (lf 1153045214564843680) (lf 891813890416492552) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 647199) (lf 981870486713761803) (lf 7674737355146901635140) (lf 647199)) (node (lf 11745468587) (lf 8486457122796149047324) (lf 11745468587) (lf 11745468587)) (node (lf 15503843527) (lf 8855473106447699329120) (lf 15503843527) (lf 15503843527)) (node (lf 15906660523) (lf 6494019602851450667020) (lf 15906660523) (lf 15906660523))) (node (node (lf 10182981059645553156100) (lf 864793387331960843) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 132503030849709) (lf 7822284277342989189172) (lf 132503030849709) (lf 132503030849709)) (node (lf 14966972615) (lf 1103478676466827296) (lf 14966972615) (lf 14966972615)) (node (lf 1859795) (lf 936857579513495572) (lf 1859795) (lf 1859795))) (node (node (lf 6375596059) (lf 1026943867054456843) (lf 6375596059) (lf 6375596059)) (node (lf 12953526455) (lf 9150566945342316298294) (lf 12953526455) (lf 12953526455)) (node (lf 134154714497220) (lf 1103503967650562116) (lf 134154714497220) (lf 134154714497220)) (node (lf 3293453) (lf 7674593220167616217120) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9740205138888510980100) (lf 3342703) (lf 7305766433879904206896) (lf 9740205138888510980100)) (node (lf 12148056197) (lf 1080973871933161544) (lf 12148056197) (lf 12148056197)) (node (lf 14161584323) (lf 8412697192288196706376) (lf 14161584323) (lf 14161584323)) (node (lf 55531981545509) (lf 8781532959386884407304) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1695919) (lf 918828887084204043) (lf 1695919) (lf 1695919)) (node (lf 24741830492172) (lf 8264952087519248678956) (lf 24741830492172) (lf 24741830492172)) (node (lf 13490512069) (lf 1103486371437723656) (lf 13490512069) (lf 13490512069)) (node (lf 15906480301) (lf 882782497745174540) (lf 15906480301) (lf 15906480301))) (node (node (lf 101715094462601) (lf 954868683179196480) (lf 101715094462601) (lf 101715094462601)) (node (lf 3691421747) (lf 8486457135990288580660) (lf 3691421747) (lf 3691421747)) (node (lf 101553310987325458780586000) (lf 1103490771363348516) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2040055) (lf 882806692101259286) (lf 2040055) (lf 2040055))) (node (node (lf 53330676293663) (lf 1117019160485757030) (lf 53330676293663) (lf 53330676293663)) (node (lf 1531963) (lf 8855301948771138011194) (lf 1531963) (lf 1531963)) (node (lf 66526963769429) (lf 630578715964833800) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277079) (lf 7305793446681575456800) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1138821) (lf 3326247) (lf 90165859663908) (lf 1138821)) (node (lf 106113677861009) (lf 1116987275789402156) (lf 106113677861009) (lf 106113677861009)) (node (lf 4362592311) (lf 9150611983537613340730) (lf 4362592311) (lf 4362592311)) (node (lf 6510338127) (lf 828747002958528520) (lf 6510338127) (lf 6510338127))) (node (node (lf 42334217805837) (lf 109961364463688) (lf 936856486981271620) (lf 42334217805837)) (node (lf 8486322024707295297670) (lf 1035953268822163556) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111478853827) (lf 9150621000632472748108) (lf 117111478853827) (lf 117111478853827)) (node (lf 16577781959) (lf 891789696731086860) (lf 16577781959) (lf 16577781959))) (node (node (lf 11879587985) (lf 954862082686615563) (lf 11879587985) (lf 11879587985)) (node (lf 7449468971) (lf 9150503889449974857772) (lf 7449468971) (lf 7449468971)) (node (lf 44535388872717) (lf 134700240912404) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129789599792) (lf 84668301131796) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 120409073901723) (lf 1080973871060746312) (lf 120409073901723) (lf 120409073901723)) (node (lf 1098979476296319140) (lf 7379562420672666271798) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8265082710607389065360) (lf 1103490771766001706) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7382745150) (lf 6493992588950267789338) (lf 7382745150) (lf 7382745150)))) (node (node (node (lf 872488965) (lf 3293509) (lf 7305766428382346068006) (lf 872488965)) (node (lf 11208532131) (lf 1008906382290452534) (lf 11208532131) (lf 11208532131)) (node (lf 864796144030826654) (lf 8412670166292385923136) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332622901328) (lf 7305658325498614562824) (lf 53332622901328) (lf 53332622901328))) (node (node (lf 7527046286980976582794) (lf 774704900767711243) (lf 7674728344649111994430) (lf 7527046286980976582794)) (node (lf 1515697) (lf 9150422815860589019164) (lf 1515697) (lf 1515697)) (node (lf 8412670172895966150788) (lf 8412724223781565628506) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16712081637) (lf 693631313395269644) (lf 16712081637) (lf 16712081637))) (node (node (lf 945853788618670227) (lf 954863185889493046) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 35737416622125) (lf 9150620983040286703660) (lf 35737416622125) (lf 35737416622125)) (node (lf 5436465223) (lf 1103490770423824406) (lf 5436465223) (lf 5436465223)) (node (lf 974899) (lf 101166881308692) (lf 974899) (lf 974899))) (node (node (lf 87971467575436) (lf 1080980467862077524) (lf 87971467575436) (lf 87971467575436)) (node (lf 105015642742935) (lf 8486421108292781178934) (lf 105015642742935) (lf 105015642742935)) (node (lf 14698569923) (lf 16443179096) (lf 14698569923) (lf 14698569923)) (node (lf 3326211) (lf 101165405241370) (lf 3326211) (lf 3326211)))) (node (node (node (lf 882795696314450053) (lf 3293521) (lf 855777393594843178) (lf 882795696314450053)) (node (lf 10773132750418740527108) (lf 954868684320047168) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 141300197630113) (lf 8855473088855513284672) (lf 141300197630113) (lf 141300197630113)) (node (lf 6778806339) (lf 999900281473581064) (lf 6778806339) (lf 6778806339))) (node (node (lf 1187975) (lf 1026906486276390940) (lf 8191291225207982391364) (lf 1187975)) (node (lf 102816082649251) (lf 8486484144393913319452) (lf 102816082649251) (lf 102816082649251)) (node (lf 48933166964805) (lf 9150621013826612281444) (lf 48933166964805) (lf 48933166964805)) (node (lf 15973843114) (lf 7674638245168773726220) (lf 15973843114) (lf 15973843114))) (node (node (lf 1252030384766599174) (lf 954865384912748602) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 12953460909) (lf 9150449850652492824628) (lf 12953460909) (lf 12953460909)) (node (lf 1712209) (lf 1103490771094913056) (lf 1712209) (lf 1712209)) (node (lf 2040053) (lf 114355115524116) (lf 2040053) (lf 2040053))) (node (node (lf 10805829787) (lf 1080987063388209163) (lf 10805829787) (lf 10805829787)) (node (lf 16711622839) (lf 9150593966940080570422) (lf 16711622839) (lf 16711622839)) (node (lf 14161600663) (lf 134703462678598) (lf 14161600663) (lf 14161600663)) (node (lf 3244303) (lf 7305703374689027883040) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10268778629) (lf 10201653259) (lf 882802289893998640) (lf 10268778629)) (node (lf 125905692565637) (lf 1026932875427872844) (lf 125905692565637) (lf 125905692565637)) (node (lf 1017928977795809475) (lf 8412724213885960978504) (lf 1017928977795809475) (lf 1017928977795809475)) (node (lf 6778552356) (lf 8191246156226359771144) (lf 6778552356) (lf 6778552356))) (node (node (lf 2214731789) (lf 981879282806915083) (lf 2214731789) (lf 2214731789)) (node (lf 95119232770189) (lf 7822239236948668891180) (lf 95119232770189) (lf 95119232770189)) (node (lf 13490512009) (lf 1103496267042521096) (lf 13490512009) (lf 13490512009)) (node (lf 7584210991) (lf 8191246158425383026700) (lf 7584210991) (lf 7584210991))) (node (node (lf 101165338640520) (lf 981890281211904064) (lf 101165338640520) (lf 101165338640520)) (node (lf 3959873587) (lf 8486484157588052852788) (lf 3959873587) (lf 3959873587)) (node (lf 114912858317001) (lf 1103503965503078436) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023607) (lf 882787996242837526) (lf 2023607) (lf 2023607))) (node (node (lf 10625756950164884652048) (lf 1117024657037197323) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 34088820228122) (lf 8412616119798322495546) (lf 34088820228122) (lf 34088820228122)) (node (lf 1549304248486494280) (lf 630578720528236552) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3195163) (lf 936836689329520672) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 286725) (lf 3211553) (lf 7010555471708161441828) (lf 286725)) (node (lf 106113677910173) (lf 1008892088639291420) (lf 106113677910173) (lf 106113677910173)) (node (lf 102816351084699) (lf 8265096210403906191418) (lf 102816351084699) (lf 102816351084699)) (node (lf 51683154018330) (lf 891787497707831304) (lf 51683154018330) (lf 51683154018330))) (node (node (lf 13490135177) (lf 85772108652572) (lf 999895880608448560) (lf 13490135177)) (node (lf 10846928735012479320070) (lf 1026937273474383956) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 55530505150531) (lf 8855464086054305038408) (lf 55530505150531) (lf 55530505150531)) (node (lf 1892455) (lf 8781650052977196253192) (lf 1892455) (lf 1892455))) (node (node (lf 5435957257) (lf 1035922479140667403) (lf 5435957257) (lf 5435957257)) (node (lf 1062946280693907620) (lf 7822284272944942678060) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 936859236700815496) (lf 1103466580496564236) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16175194319) (lf 999876089399148556) (lf 16175194319) (lf 16175194319))) (node (node (lf 50031738740763) (lf 1035933474257109003) (lf 50031738740763) (lf 50031738740763)) (node (lf 12550856883) (lf 8855446060660679245876) (lf 12550856883) (lf 12550856883)) (node (lf 123709085556937) (lf 1103486373450989606) (lf 123709085556937) (lf 123709085556937)) (node (lf 991320) (lf 936831191771381782) (lf 991320) (lf 991320)))) (node (node (node (lf 1204359) (lf 3326251) (lf 7305703377987562766374) (lf 1204359)) (node (lf 8264866511433774596240) (lf 981883685014552628) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 106115691405495) (lf 8265042170506912530496) (lf 106115691405495) (lf 106115691405495)) (node (lf 123710025195679) (lf 8191047997842755108872) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 112709673787525) (lf 119856969113690) (lf 108863999901766) (lf 112709673787525)) (node (lf 12416589991) (lf 8043555121041219354652) (lf 12416589991) (lf 12416589991)) (node (lf 125907840344261) (lf 9150566961834990714964) (lf 125907840344261) (lf 125907840344261)) (node (lf 135805726941351) (lf 1071933684510261260) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1543675923) (lf 1116991671687872519) (lf 1543675923) (lf 1543675923)) (node (lf 11879702695) (lf 8855392013067104190508) (lf 11879702695) (lf 11879702695)) (node (lf 130306155323589) (lf 16443179028) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175194289) (lf 891800691847462932) (lf 16175194289) (lf 16175194289))) (node (node (lf 8043618172539877081226) (lf 1026932871938015243) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 34638307581975) (lf 8855301946572114755638) (lf 34638307581975) (lf 34638307581975)) (node (lf 1728595) (lf 1103489672657010736) (lf 1728595) (lf 1728595)) (node (lf 17248952513) (lf 828753601236353050) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2483134469) (lf 3260743) (lf 891803991590617126) (lf 2483134469)) (node (lf 12013854883) (lf 864793393237590074) (lf 12013854883) (lf 12013854883)) (node (lf 4362584096) (lf 8412697187890150195264) (lf 4362584096) (lf 4362584096)) (node (lf 141302345490641) (lf 828759097586614280) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 647185) (lf 837755301926486044) (lf 891817185730150462) (lf 647185)) (node (lf 25841543503907) (lf 7822320292945868685340) (lf 25841543503907) (lf 25841543503907)) (node (lf 12027736542807803314182) (lf 8855464095949909688410) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16712081609) (lf 7010483400919983849484) (lf 16712081609) (lf 16712081609))) (node (node (lf 46731190509573) (lf 1008906381418037302) (lf 46731190509573) (lf 46731190509573)) (node (lf 62126769446929) (lf 8264961099116549947444) (lf 62126769446929) (lf 62126769446929)) (node (lf 7449731147) (lf 1103490770692259866) (lf 7449731147) (lf 7449731147)) (node (lf 2023669) (lf 12348637204) (lf 2023669) (lf 2023669))) (node (node (lf 1302559) (lf 1008926169741606923) (lf 1302559) (lf 1302559)) (node (lf 9076626847213796245654) (lf 8486457137089800208438) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48933972254741) (lf 134702925692990) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260681) (lf 7674737332057157451802) (lf 3260681) (lf 3260681)))) (node (node (node (lf 581639) (lf 3277145) (lf 882806693846089776) (lf 581639)) (node (lf 11611185315) (lf 1080969473886650432) (lf 11611185315) (lf 11611185315)) (node (lf 1153027619828400288) (lf 8855355999663247949896) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15369789603) (lf 855758701897170952) (lf 15369789603) (lf 15369789603))) (node (node (lf 1433739) (lf 1116978477548142603) (lf 999907975236354118) (lf 1433739)) (node (lf 1417261) (lf 9150593952646429409308) (lf 1417261) (lf 1417261)) (node (lf 48933703852101) (lf 1103464381204840456) (lf 48933703852101) (lf 48933703852101)) (node (lf 1941709) (lf 936849886958714892) (lf 1941709) (lf 1941709))) (node (node (lf 10671562903) (lf 1080966172666970123) (lf 10671562903) (lf 10671562903)) (node (lf 132503030833297) (lf 8486403092794760036404) (lf 132503030833297) (lf 132503030833297)) (node (lf 53331750395977) (lf 1103512761327796256) (lf 53331750395977) (lf 53331750395977)) (node (lf 991351) (lf 7305649325995941199894) (lf 991351) (lf 991351))) (node (node (lf 12819095707) (lf 1035953265466703883) (lf 12819095707) (lf 12819095707)) (node (lf 16711622837) (lf 9150620988537844842550) (lf 16711622837) (lf 16711622837)) (node (lf 135254830104774) (lf 134705073340490) (lf 135254830104774) (lf 135254830104774)) (node (lf 3195157) (lf 936849888300892192) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 286731) (lf 3195173) (lf 101166076215332) (lf 286731)) (node (lf 123708011454623) (lf 1116978479696379932) (lf 123708011454623) (lf 123708011454623)) (node (lf 102816283967642) (lf 9150539925943575281722) (lf 102816283967642) (lf 102816283967642)) (node (lf 122060489244826) (lf 1071931485487005704) (lf 122060489244826) (lf 122060489244826))) (node (node (lf 221195) (lf 98966248153140) (lf 104465953275966) (lf 221195)) (node (lf 88859811120685952352403462) (lf 1026940572009267290) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 55531042054213) (lf 9150666034429723279432) (lf 55531042054213) (lf 55531042054213)) (node (lf 531485236082262054) (lf 738667307118788620) (lf 531485236082262054) (lf 531485236082262054))) (node (node (lf 9731940489) (lf 1116987274916986924) (lf 9731940489) (lf 9731940489)) (node (lf 1433647) (lf 7527172396562072010796) (lf 1433647) (lf 1433647)) (node (lf 12175256455500821782538) (lf 1103489670241091596) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16040911023) (lf 855766396733407252) (lf 16040911023) (lf 16040911023))) (node (node (lf 85232590957989897410068490) (lf 1116998268757737483) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12550824083) (lf 9150620987438333214772) (lf 12550824083) (lf 12550824083)) (node (lf 123709085556881) (lf 1103496269055787046) (lf 123709085556881) (lf 123709085556881)) (node (lf 2105581) (lf 6272613645666841002010) (lf 2105581) (lf 2105581)))) (node (node (node (lf 1335435) (lf 3260721) (lf 891813892429758502) (lf 1335435)) (node (lf 8265006124671490523280) (lf 1080962876816883764) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 106115691372703) (lf 9150485886046581620800) (lf 106115691372703) (lf 106115691372703)) (node (lf 14967070879) (lf 7674566185375712411656) (lf 14967070879) (lf 14967070879))) (node (node (lf 95118293049477) (lf 126454038847590) (lf 122058139484234) (lf 95118293049477)) (node (lf 1368201) (lf 8043591149838238384156) (lf 1368201) (lf 1368201)) (node (lf 117111747289221) (lf 9150593983432754987092) (lf 117111747289221) (lf 117111747289221)) (node (lf 16711999717) (lf 675616915825278988) (lf 16711999717) (lf 16711999717))) (node (node (lf 1812127763) (lf 837769590141796363) (lf 1812127763) (lf 1812127763)) (node (lf 12819226795) (lf 8486484153190006341676) (lf 12819226795) (lf 12819226795)) (node (lf 129756332400836) (lf 16442277908) (lf 129756332400836) (lf 129756332400836)) (node (lf 132507057660081) (lf 101166075904020) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 15944730714125) (lf 1117004865827602443) (lf 15944730714125) (lf 15944730714125)) (node (lf 531458844581576726) (lf 8412616117599299239990) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 1745107) (lf 134701986283568) (lf 1745107) (lf 1745107)) (node (lf 3187075) (lf 765696604954247194) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630814725) (lf 3195211) (lf 7305703380186586021930) (lf 4630814725)) (node (lf 8338730055520019054755) (lf 981886983549435962) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115691389089) (lf 8412724209487914467392) (lf 106115691389089) (lf 106115691389089)) (node (lf 140752589668560) (lf 792708307113869320) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 647179) (lf 900805696709787676) (lf 8781587032269226901566) (lf 647179)) (node (lf 10994520702001000833034) (lf 9150485866255372320796) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 13893181639) (lf 8486529217773582450784) (lf 13893181639) (lf 13893181639)) (node (lf 1117024664420122824) (lf 828753600296828940) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 10182981046450943836164) (lf 1116992772206690358) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11216124835161333678096) (lf 8264979113515059462196) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14027448519) (lf 1103503964831989786) (lf 14027448519) (lf 14027448519)) (node (lf 2023651) (lf 104459510726676) (lf 2023651) (lf 2023651))) (node (node (lf 6375612447) (lf 1080983764853276683) (lf 6375612447) (lf 6375612447)) (node (lf 12416639157) (lf 8412697182392592056374) (lf 12416639157) (lf 12416639157)) (node (lf 48384216432660) (lf 134703328346180) (lf 48384216432660) (lf 48384216432660)) (node (lf 3195149) (lf 7305649331493499338784) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1630343) (lf 3342687) (lf 101166881636400) (lf 1630343)) (node (lf 12148121765) (lf 1008916277895102536) (lf 12148121765) (lf 12148121765)) (node (lf 5033746499) (lf 8486457146985404858440) (lf 5033746499) (lf 5033746499)) (node (lf 1859779) (lf 882780298721918984) (lf 1859779) (lf 1859779))) (node (node (lf 1695879) (lf 837764092583575563) (lf 999913472794493008) (lf 1695879)) (node (lf 26941055082509) (lf 9150666010240467468316) (lf 26941055082509) (lf 26941055082509)) (node (lf 396360752573235268) (lf 1103473177297993736) (lf 396360752573235268) (lf 396360752573235268)) (node (lf 16175177901) (lf 855760899980902412) (lf 16175177901) (lf 16175177901))) (node (node (lf 6715326495144419672198) (lf 900825487650652224) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 132504104607889) (lf 8855355988668131672116) (lf 132504104607889) (lf 132504104607889)) (node (lf 62128917192777) (lf 134702523777060) (lf 62128917192777) (lf 62128917192777)) (node (lf 974903) (lf 747680007421476886) (lf 974903) (lf 974903))) (node (node (lf 14966841503) (lf 1117018061242564708) (lf 14966841503) (lf 14966841503)) (node (lf 136902151184537) (lf 8043645209526441345082) (lf 136902151184537) (lf 136902151184537)) (node (lf 135254830006422) (lf 1103512764549021776) (lf 135254830006422) (lf 135254830006422)) (node (lf 3162391) (lf 7674701306558673305632) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 548899) (lf 3227943) (lf 7305766427282834440228) (lf 548899)) (node (lf 106113677893777) (lf 981879286968041516) (lf 106113677893777) (lf 106113677893777)) (node (lf 4362592315) (lf 8412724206189379584058) (lf 4362592315) (lf 4362592315)) (node (lf 1826911) (lf 7674521149379438624776) (lf 1826911) (lf 1826911))) (node (node (lf 1269899) (lf 102264783069242) (lf 1071961177267748926) (lf 1269899)) (node (lf 15503581351) (lf 1035951069798908000) (lf 15503581351) (lf 15503581351)) (node (lf 97926681115941660810297348) (lf 9150566957436944203852) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577847527) (lf 101164465160204) (lf 16577847527) (lf 16577847527))) (node (node (lf 10805715081) (lf 864790088797028363) (lf 10805715081) (lf 10805715081)) (node (lf 7449485359) (lf 8486403088396713525292) (lf 7449485359) (lf 7449485359)) (node (lf 44535388921925) (lf 134699570364428) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584202832) (lf 101165404733460) (lf 7584202832) (lf 7584202832))) (node (node (lf 120407060603027) (lf 1035937874518523976) (lf 120407060603027) (lf 120407060603027)) (node (lf 3557179412) (lf 8264979114614571089974) (lf 3557179412) (lf 3557179412)) (node (lf 132505178546321) (lf 134702523826218) (lf 132505178546321) (lf 132505178546321)) (node (lf 7919747166) (lf 7305631313796454940698) (lf 7919747166) (lf 7919747166)))) (node (node (node (lf 1597603) (lf 3195205) (lf 999900283486847014) (lf 1597603)) (node (lf 3422855203) (lf 900819991233364022) (lf 3422855203) (lf 3422855203)) (node (lf 864796144299327662) (lf 8855355995265201438784) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 53332690018337) (lf 738665111585325064) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 6346382602072256233604) (lf 136349643497592) (lf 122058139484248) (lf 6346382602072256233604)) (node (lf 12416491657) (lf 8043600157037493141532) (lf 12416491657) (lf 12416491657)) (node (lf 7822338331541218279556) (lf 8855473099850629562452) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1974503) (lf 828747003226963980) (lf 1974503) (lf 1974503))) (node (node (lf 14161207443) (lf 900819990092513334) (lf 14161207443) (lf 14161207443)) (node (lf 16040583343) (lf 8855446056262632734764) (lf 16040583343) (lf 16040583343)) (node (lf 1062963875027648652) (lf 1103473178237517846) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 9445818464107209818288) (lf 101166210138132) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 15944663597068) (lf 1026937272601968724) (lf 15944663597068) (lf 15944663597068)) (node (lf 105015642841255) (lf 7822338321638029361206) (lf 105015642841255) (lf 105015642841255)) (node (lf 1794259) (lf 134703463465030) (lf 1794259) (lf 1794259)) (node (lf 3260675) (lf 891813891624452122) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074117765) (lf 3211601) (lf 936849888971980842) (lf 11074117765)) (node (lf 55528894275619) (lf 1080966175351767098) (lf 55528894275619) (lf 55528894275619)) (node (lf 141300197744801) (lf 8486529200181396406336) (lf 141300197744801) (lf 141300197744801)) (node (lf 140752589553824) (lf 101164197167112) (lf 140752589553824) (lf 140752589553824))) (node (node (lf 647215) (lf 981870490002604060) (lf 891820484265033796) (lf 647215)) (node (lf 102815948431523) (lf 8855392004271011168284) (lf 102815948431523) (lf 102815948431523)) (node (lf 8486430125394151096454) (lf 9150621011627589025888) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040878251) (lf 765688907433328652) (lf 16040878251) (lf 16040878251))) (node (node (lf 1237015) (lf 864793392365174842) (lf 1237015) (lf 1237015)) (node (lf 12953460911) (lf 8043645206227906461748) (lf 12953460911) (lf 12953460911)) (node (lf 16040714439) (lf 134702523744288) (lf 16040714439) (lf 16040714439)) (node (lf 1859763) (lf 108857557303316) (lf 1859763) (lf 1859763))) (node (node (lf 4228112407) (lf 1035951068658057312) (lf 4228112407) (lf 4228112407)) (node (lf 106115288719513) (lf 8412724203990356328502) (lf 106115288719513) (lf 106115288719513)) (node (lf 16376307908) (lf 1103512763743715396) (lf 16376307908) (lf 16376307908)) (node (lf 3326221) (lf 7305676353091263610912) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9740205138888510980100) (lf 3252619) (lf 855780691190202416) (lf 9740205138888510980100)) (node (lf 15369412773) (lf 1117002668952191048) (lf 15369412773) (lf 15369412773)) (node (lf 15235326147) (lf 8486484168583169130568) (lf 15235326147) (lf 15235326147)) (node (lf 6778798148) (lf 891787497976676360) (lf 6778798148) (lf 6778798148))) (node (node (lf 7600842271574581133446) (lf 954857684640038919) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 26391299260428) (lf 9150395803058917769260) (lf 26391299260428) (lf 26391299260428)) (node (lf 110514274869385) (lf 1103489669972656136) (lf 110514274869385) (lf 110514274869385)) (node (lf 1957999) (lf 891789696999931916) (lf 1957999) (lf 1957999))) (node (node (lf 828750302635278472) (lf 954868679756480523) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3959857203) (lf 8855392017465150701620) (lf 3959857203) (lf 3959857203)) (node (lf 101553901283135817486237712) (lf 134701180862500) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16712130743) (lf 891813891356016662) (lf 16712130743) (lf 16712130743))) (node (node (lf 53330676293661) (lf 1117019159478976523) (lf 53330676293661) (lf 53330676293661)) (node (lf 34638576050203) (lf 9150449853951027707962) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426865737) (lf 828739306377019400) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293463) (lf 7674728328156437577760) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1204357) (lf 3162411) (lf 936838888352776228) (lf 1204357)) (node (lf 123705863905425) (lf 819754098428919860) (lf 123705863905425) (lf 123705863905425)) (node (lf 4362592303) (lf 9150620990736868098106) (lf 4362592303) (lf 4362592303)) (node (lf 6376087631) (lf 7231817306008113594376) (lf 6376087631) (lf 6376087631))) (node (node (lf 80999653353768227677749252) (lf 116558434197588) (lf 107764488273988) (lf 80999653353768227677749252)) (node (lf 11879637157) (lf 1080989265095950436) (lf 11879637157) (lf 11879637157)) (node (lf 117111747289283) (lf 9150666036628746534988) (lf 117111747289283) (lf 117111747289283)) (node (lf 15503777959) (lf 76970780164108) (lf 15503777959) (lf 15503777959))) (node (node (lf 14027071633) (lf 981883680853491723) (lf 14027071633) (lf 14027071633)) (node (lf 4228243495) (lf 8043735273822407524396) (lf 4228243495) (lf 4228243495)) (node (lf 43985633099844) (lf 134700912082964) (lf 43985633099844) (lf 43985633099844)) (node (lf 7583957040) (lf 738678302235164692) (lf 7583957040) (lf 7583957040))) (node (node (lf 120409073868947) (lf 1117002666804314119) (lf 120409073868947) (lf 120409073868947)) (node (lf 134152768102578) (lf 7822284278442500816950) (lf 134152768102578) (lf 134152768102578)) (node (lf 8855378520966094717072) (lf 1103496269324222506) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 17249018097) (lf 7231862351899992031258) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1409359877) (lf 3342661) (lf 855775194571587622) (lf 1409359877)) (node (lf 11476967587) (lf 1026920780799967286) (lf 11476967587) (lf 11476967587)) (node (lf 860289795624386718) (lf 8486457142587358347328) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 53332622901280) (lf 7674593206973476683784) (lf 53332622901280) (lf 53332622901280))) (node (node (lf 7527046286980775231620) (lf 774704907143184412) (lf 882809986475393086) (lf 7527046286980775231620)) (node (lf 1450121) (lf 8043645193033766928412) (lf 1450121) (lf 1450121)) (node (lf 8412670172896167501956) (lf 8486511200076538052698) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16175112393) (lf 693631314334793740) (lf 16175112393) (lf 16175112393))) (node (node (lf 29139004465171) (lf 981884780365135883) (lf 29139004465171) (lf 29139004465171)) (node (lf 62126769446959) (lf 9150666019036560490540) (lf 62126769446959) (lf 62126769446959)) (node (lf 6376005711) (lf 134700241453078) (lf 6376005711) (lf 6376005711)) (node (lf 811091) (lf 855780690384781332) (lf 811091) (lf 811091))) (node (node (lf 10738704538) (lf 1117009263874179079) (lf 10738704538) (lf 10738704538)) (node (lf 135802505322647) (lf 9150503894947532996662) (lf 135802505322647) (lf 135802505322647)) (node (lf 14698569875) (lf 134705074077790) (lf 14698569875) (lf 14698569875)) (node (lf 3350935) (lf 855768597501820954) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3342673) (lf 891806189674348586) (lf 1105927)) (node (lf 10773348927599370608674) (lf 981890282084319296) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 869299194036617376) (lf 9150620994035402981440) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 6778806307) (lf 1071957875511640072) (lf 6778806307) (lf 6778806307))) (node (node (lf 1302673) (lf 1035913683047514123) (lf 8781587035567761784900) (lf 1302673)) (node (lf 11745452195) (lf 8855419025868775440412) (lf 11745452195) (lf 11745452195)) (node (lf 40136939708425) (lf 9150666049822886068324) (lf 40136939708425) (lf 40136939708425)) (node (lf 15839543466) (lf 855785093665898508) (lf 15839543466) (lf 15839543466))) (node (node (lf 1252030385236402182) (lf 981886979388424203) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 11879686289) (lf 7527172400960118521908) (lf 11879686289) (lf 11879686289)) (node (lf 53331750412365) (lf 134700912427040) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007269) (lf 122052099637268) (lf 2007269) (lf 2007269))) (node (node (lf 10805829783) (lf 1117015860944044039) (lf 10805829783) (lf 10805829783)) (node (lf 136901614297241) (lf 8486529194683838267446) (lf 136901614297241) (lf 136901614297241)) (node (lf 16577716423) (lf 1103503967784779846) (lf 16577716423) (lf 16577716423)) (node (lf 3260687) (lf 855785095008075808) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13490004101) (lf 85771235328007) (lf 7674737344151785357360) (lf 13490004101)) (node (lf 8412526040113556504708) (lf 1080976070956417100) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 8486511190180933402696) (lf 1613893) (lf 1613893)) (node (lf 15369789637) (lf 74772696875016) (lf 15369789637) (lf 15369789637))) (node (node (lf 3288473613) (lf 981879286095626284) (lf 3288473613) (lf 3288473613)) (node (lf 97318390243469) (lf 8043600165833586163756) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027399365) (lf 134699301928968) (lf 14027399365) (lf 14027399365)) (node (lf 7449927759) (lf 936825693676322828) (lf 7449927759) (lf 7449927759))) (node (node (lf 828750302635278472) (lf 1008911876090232839) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12282405043) (lf 8855419039062914973748) (lf 12282405043) (lf 12282405043)) (node (lf 123709085573325) (lf 1103512761596231716) (lf 123709085573325) (lf 123709085573325)) (node (lf 2039929) (lf 891795194558070806) (lf 2039929) (lf 2039929))) (node (node (lf 10625756967207516225564) (lf 1117024658312331376) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 32438948806682) (lf 8486403096093294919738) (lf 32438948806682) (lf 32438948806682)) (node (lf 1549304248956297288) (lf 738665108095533064) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3244315) (lf 828753601907441700) (lf 3244315) (lf 3244315)))))))
set_option maxRecDepth 524288 in
private def p38952 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49be04781290356062203dc63b09da01ea936c66f007149ae294859ea38304148e052698a561932932c22724ca0892933c6f5060d467e18a810908860d22410d19f104149963d49108a4c71bd429751fb83a601941d391faa4c318c492fc5b70c2549763748308a4b7047c2cf48539066214a92cc5890a5d1fee43c87faa3d7023407f82ef008e027a40dc01923d6206a92bc12702b1495601a84bca4a7025c0f49242a4a301b40ef83b502dd493e0ef80f6a49b13442f651cda39a0b42887c055221d45b63b7874481b3036438a916ca4970bbc07f916ea49346b4144c065051146a603491a88fbf1f7c06c524783be17aa922c1210a9e03da921c1212483154407b51b5a36a028a91fc35701ed1fae43887eaa47b110c0fd523b8122471a91cc8410f8148de1ed83c2a3ef47dc100523588de144a919c5590be146768ce80d8a2e30c648b8523182421f62914c843109f21ec42747d981320c9407b407780c203643ec88790f8201dc003917286cf0d9c07b4845823a089a3eec0d90fb21f7443c88770f82211491484c2a45f01b419380f6a45b13a42ba407b80f648ae8e48200a453002403b5227874e45fa912c03d0145488e3e28822a43f14ec030846f243d4886030921f89c6131290ec8550aed1f8e3f180d8a43703643ec88790f8201da90cc06102b5446e31c911aa42f1f1442c52158fb203628b6d16d069d45ce8b98288a3e347c440d520d80c24832909c7c510594846081920f80c201ea906c04100e5482e081831322fd48260309194a40f110c1a751a58c7215ea8bfc061234a21b440d82870026001c8bf51a580c21f243fb91a4a33b4674146520580c2057a8c1c0d923060802901c7f30ffd462600c80d923121ec2412c86d104920e643b8838909720cc42551b5a36a03623edc7db01b1462e1fb80d92316062288dc0d90af6446c3ec5201a39207ea8ffc06101f6027c03a91fd8f8a1f428fdc12f02b10b2e04882caa3f3105c22251f78fe620228fac85f10661f5a8f9c82523e321b43ea51bf812a044c17f91bea3df084c0df51ed8442195a3ddc7bb10bd47ae43687b8a3d313e42cf47e18fc203628f3c377072d44f615c830c903f207c89e8348a3cb086c23251e383ce10fa8f0c37d23bf108c1fd47e78fce21ec3e151dd86ee0fea8edc5a90e89476621f81e108cd475e2a980f6a3ab15643184ab1821e2ac28e9c06b03d60ecc0b751d186ee0e528e7c2cd239b03648c48820a39721e440f481790ee205a8e4c8090f8b21dc3e251c180ca47028e3c0632335471615c8306a38720848cf834aa38300fc03947cf90f61f3a8dfc057016d46ae0488065047246ac1668815237b21ec410519da33a205a8ddc21b08cd46e603291aaa36f07240d680d9014246d63ec88790f99466607f82ef06952ac604a8051016d2aa65548ab104b22ba2409c05103851efe42587bb81b21efc3f147af9026206c3d787bb0f8221248cc51b38fba03628ccd19900ed46c606c84c50fba46be43b8844a35b206c4368848a35708e414451a98a0a02228d3c46f09954696039800502b1468e04f834923431f3c8cfc87b1055466e8cd80d88fe721dc3f9519d90ee1f728cdc7df226e0562418c7bb1061466600484c48fdf21e43f7518180c646028cbc0630082040c8cac07322d703648b587c0900321c4400519389e612e28bdd17b102546460e88158a31f21e440947fd90f61ff2420c8791081463606c918b8ffa462643d87daa30f114c21d5185900a07f28c1d16b1009069604b81a4a30304bc3dac0d90fba1ed43f9815a8feb1fd44388818a2ff0564039917d8fde45ee43c87c0a2f3201c8bbc87b0fcd45d63dd881aa2e7206c06c87bb0fc1069e04b81a6a2e308e414341a78266069a8b7c34901b245b6414916b90f21f628b4c0df01c210fa8b3c76d0f3145962ae852e8873025c0d34437887203c421b45d18ec212942e84249848e09243ad51638e8618128b0c169078d457e0558536a2bb1da43c0515b8ece1e6a1bfc76306fd456619d844486ff0dfc1cf51578eee1d743d183d90f1545563b6879aa29b1d748a651538b5218128a8c76f0f35453e3b0914d8b5e174a8a5c1f7088d45263d1875d07da1e2a1b7c21b0cad0d6e1b7835b01ed1c863908792a28f085c05581c0a28b0cbc17245a58dce14ba2cdc59b01c616928a1c76f083a0eb28a0c5e10bb204f289fc76307c20e7289ec879105144ee06f80e30c6144e6037877909ad00060048005000214f427084c302b6211c89bc8710fe944d626b91338d261a743ad513183c618c2121c0e901de00e2120c24104861d6a897c55901ed44b63a787550bd544ae29d8578a253186c3205127822e077c0b8822690d321e4434422f81ba03ac1154229845e037c11451258c92448e2a885a2a24303c4115511f823a0dc288ec5751082446e43c88548bdf0cac38845e98bde1d442f4464d8c9a1e4a88cc6470f25445e3d48792a22b153c03784f308e6135a886c54f2219444e0f1864922231544318510f80d2046c2808088a21b13ec2d1510b848a0b92884c6f50f25441e3ac875107b60a641e35105816208640e245838b06165407b51038ece1e0a880c13b03451e163b58784a1ff16cc2da8038a1fb1cf41ca50fb86861c7a87cc37d082a0fe287bc245065a0a7287ac34305e143ce2b4856f1931) (ReplayFast.packedGroup 6 0x4e5e13b83a2a72b1ea432753938f4a1e4a9c8c08703014e3e3d285930cad4e3630b8796a7170dd420e83aea71312b434253878efa05a41e2538585b6103a9c1c6630db14e0610d8462a6ff104c205537d8efa05a42f5537b8c36181a9b4c08f0126169c2d89368a6f3023c049934ca6ef1e9c1b58466a6eb0cbc21d53738f4e1e4a9b8c7390ced4dbe333866500714db62d8860ca6d706641b3c5b70c1d0d561aa8366a6d318244e653678432082407b53658a4226a29b1c34305e54d860a481b6a6bf0b6c36d535d8ec21e4a9adc2db08110ffe1bb83fea6b3024c0469354a6af0d7423053558ad614829a9c08f011a4d460fb81b4a69f15442cc80f6a69b16a430451e3865e10148f1534b80ca21248d791752366003c14453498126151c4375347812a044407b5147a28e03dc04a81c0a68b016405c5301823e4c029a1c7cf10853b7608380fb020a3b729a0d33b098949060f1811f24814cfe0d8809ea67b19a436c533ba47201d299ccf050d163bda99bc05101714cd631693338b6e1832998c1e502660682997c6f50a694cb63059100a657038c33492b8a5c7027c97181fca653110c0e69200a64f075c1d38158a64b16dc311860ca64706040b752dd8dca4b720d2c1a1034a04ec30651c385d208d48e1532183c208b298fc0b5038149b602080748d4b19c493646a18d421a943ad531d88f611e43ad518b81220c6c8c551cd81220c6c1fb91cca63746f416851fb874e47ec3fa8286a6330e9c093924522e1117622e8792a547153c26b430186024a8a98bc2bf1cad4c56119920d22f60a1a989c4f509ad4c4629f886ea61f01d4986d1fd01414c2e0f6816ea61305cc11252b18dce1b7a8c2c7ef2309493e18c8239012201948d987e1102e2094958473580d6493a397c7350e5e1e4a983c65b0cf54c1607d803d00e54c0e18e91b2a603192411552ff88764bf621e92fb870e103a97cc42b01ed4bde19481ef24854bd60f7912ea5e71c44978c6690dbd4bbe2d785d0a5db18ec2ba52eb88d6130a974c70701ed49d60f5806b24e94b9e34384d6a5cb07f405092e38f9e201a970d27b09754b7e2ac92b8a25f0cdc89752dd8cc61b7a96dc7e90fa14b6637186dea5af483c90b8574a5ab47240fe50eda1da153487551f3821206c402291f2a5a7147405051f385d647ca968c4b709761bc429952cf8c7607f2966c15b259744dc3db5235a58e48d2964c54f0b3948d60889234a58f1cc43968792a58b0ddc1fc52c3806e12e2960c4ed241d4afe1be83faa57b21bc8c2521d90de487295dc5c7029d4ae619b8710a56f056c901818aa4af495c3f252b585ce02ea959c239231e472c958c28705a20e941fa8434a4d349a4907418987ea0622957c7c500e94ab62ab92ab88e6135a954c7630eba0fca953d1d102994a9623584c4a54714ac05d52a18dd20c1a94fc1d1025e056a8e1c31123860b3294ec33708754a6e23984f509754a6689b815aa52f1b9c3c9529583a2056a949c033026a0e7c13f52918826111a947c68309754a361fa844108694a2e3e28072a513045429480baa50f11cc25d528580e64a0e3e087ef10f547ce04f91f305994a063f9815a903f02441748235103d49fe08f8226a4fb488c03a527b88ee11d43ad430380ae0c0c29680baa4f307544375277866e10f2934c7c124af1fbc0ad51a381fe011c17791a2a4a3122c2e4524b8fe60562922c819226e056291ac5a324d2167a1e4c77d07850f061e08753079148b61738515017548968d684c480f7018403d481f8622207a8d1c08d23454886046924aa36b02348da517380ca45ca8cec065233946de07e91b6a26b01bc89a47af80ce1eba8cbc1cb232d4866083922ca34b14fc8d25207862a481a90ac0932469469e2a291a6a3ff02348ff520b8396495a8d5c06f248921ee0e5921890f3072c90548778a7a488243ac08d244921ce18c91aa80e70184039407980c201e203ac06100e906260478188850f019414340a3811a028a166c0910599062e047818a831f023c0c744c780ce131a262c0670989027e046809e8a1b024c28644c380ce130a265c0670995132603384c885170194145428f80ca0a3a146c0650519056e031815a82bb018c0ae415f80c6057a0acc06302b1142e049850a8a1f024c287451181261442050c08d01410b4604882d08a27024c28942cf81220b3a0c6c08f031921c60b992508f6721dc3d9486590ee21923f4c8770fd121be43c92148f5b21e43d6484d90f22132419c83310e921b6419886e90bf20cc42f483f906620fa433c86d10e520464368810906f21c4433480b90e2202a3d8c87b0f61203e43d88368f7b21ec40740198f7a00623dcc7b900311ede3db80188f671ecc00c47b18f6200623d6c7ad003148060818061240145c60329170a32304bc0319190a4df0724937514581324512886c11b2219449608f9124817f025405f40bb812a02ea1d0c76307410a76036829c85cb0264172510b8132442a2e9c7610ba5135e03784d682df01ac0b7408980d2022205cc095017102de04a80b6817b025405e46858ebe1a122ebc7610bad17563b085d4873f1d8c1cf43a38ec60e8a1cec76307391e2e3ae878aa203025c88041a3812e068a0d0c097034143de03690f6a4eb0cdc8eb481f903e0b32939c7710e8949c603581df02e605ba900d20100e5)) (q (ReplayFast.packedGroup 6 0x3b1c11089b31e9e06bc7784ec7a86e3c940d78ec692bb025404b8fbf1e323ae44d981b104423e52469c8c712821dac1be8157289e25f2465c0e5005a50cc46380e7012a025c46984351196230c49a8185082e3c6475c81b11f2a49c47da48cb8846055ca29876b06fa232a469c0e5005a453ca1988c702de234c3d482210ca6185ca1f895c9e3b50e47ca495d918624f40c2915291a700b48a79433118e055c04a809712ba49c44698f1d288650c278ec02d02ae453c93888d311b30df40c291de91a7230c46c88d30bea51542098fbc92bb453ca1988c71e3a50f44ae4f9981d2039ca1d4f1d9186510c0c28f1c92bb0394016816f02ae0fac4ae4f1d812a025c7cc8f1c92bb2574a2ac37d0ed60ebaa29c37d28a53e667cc81b11d7d514e0c283faa8a3168c29948cb9196513e20a83aea89b186c302544b812e497aa24c03d00ea47f443a5447842607024d9c9b30bea2722a22c7630f25510e49e85f5128d510630b943f8846456a7dec099012e3ef482c83f72125245604a80970381231e48a88c72867025404b81c292bb104c2314915922a50cc4ae943d81d2039c04c878f0f4e50ee97986dc92bb0394073843f12b950d619d871c92c3157438f495d922a50cc23180e5005a05bc48a943312ae25ac04a809704422584a1885f5229e25724abc7750f461e2a48ac915286a25aa48ad43b122a24c41ba802d01ca05bc0ab876b07d6255c1d7543b805a03941f2816ea8733c640d88eb8a86f06ac0d68e9892af255c20e8930a86b00b407283f102dd50ce4ab893101ca039c21a8095012e10747a0cfb51dbe06bc7a054319e963ef40d78ee8a85f016405d542d849609343ad542b81220c443f0542988ea16bc25e86b1096d509e03282330f594c4e2399312a84b151c237868b0995508e34584c8a843024c2a2886ea83f171c28b8c90a83b08cc12e541b87c60e8aa0cc11305f602eaa0bc1e7080a0682a0ac11d2827078407b5411823a078c07b540fa13e13a4858540d9e9213a47a142f9864a0be4a05c23f05c9502637c8c8ea7fb01ac9fe540780b64b829ffd3e701ee025c20753f78a32145c74d43f3a7ee0fcc9ff82b9074150161a184448e370d0c38d53ff870210da9fbc1e127fe4fdc3ab92770dc14fde9ff8775086e078411687a1044a1e2c207819524e210f407a833727ee17b4a01c7550dc15006237854309ca4cec26153f78eea08b43d0878b24e2500432785d927ed500611687750c9213e42f585b90d72135a9ffc1e112c94ff603785e8a7f7047c0888ea0a7f314f4271933b09914fde3ba875d0eb617b423d86cd22694fd617482caa7e700f428c80a0a7e3180c28553ef8d520a729f6c1e127b14fae94587d0a7d347f404f52bb809a4aea9f3c099065e03da9f2c6e70db54f8e0828072a7c3171c2fd47e789d6171c3f38074a7bf100c21b53dd83c210f29edc127025e3a2a9ecc32908791f9e3f3814ea7af04e421c53d58f621f0a3dac0630f69488e91182caa7a30bac9e5c23905954f2602d803890430c441a4882105954f1e188823505d20b329d9d1a106954da638a834ea6cb079c202832f086927de202914493e3104c162840893cf044c05d49d9884e27361c38408937302d40e249239246119a4d4c5590bdd261e11093c692474bdc32b49078cb619e246fc26f073922c61f1839e897f1e8c3c943e9a20627dc25f87a107d2276225fc90711be023c049808d036a07c425f83e913b2195c2ae858726c90fa6047809307d24dec4dc93b713990fa648388df220627dc047808d036e05249e4892311621d4c1f4839e920f12fc48389cd011e024c046934d13724da42e885d5276626a24b2c32f0879241e88189f70eba241c9e889f0920f440c4fb875d011e02444f387930f46241c4c381c303324eb44b249e78126023437286e713ce26a42918491276e26e2483d10313ee1e844ec93d5120e02d49e553d5a20627dc3d193ab130d4f4e3ae93d18f3e4f3e3718792a79b156438853cb812602349aa89a8a793440c4fb9353130e22c43d183ef0f154f1e32b865308ce4bdc23153c58de61e4a9e0c75d277f1e843c953bb8f3e1e4a9cdc7750f1543a62f985cea03b0234048899984b20bd225fd14f2776276480e93bf13324e6c37a84b5896a008c25f4999a77e26648a789b9277627642f9910313ee1d7404993c70f2626a43cf85670b3643a29dfc999229e26e488189f72782123c9df53c19332453c4dc93bb13b217cc04990d8a03b26648a789b9277627642f980932782279c24790d9278226648a789b9277627642f98093011a40749e2805b097e14b4780501da782279c4cc914f13724eec4ec89070be6440c4fb901d04b2248c1f383a2a03b024c80e53c59332453c4dc93bb13b217cc02d93c5278f440c4fb875d0126023478087930a521e7c874856f13e14f164cc914f13724eec4ec85f3012602344d485671e0243a49e1c11501754f0688186c313ed4efe36189e6a77b0dd41ca53bba20627dc3d0875d0f2626648a789b90126023437389a90916148a9dcc61b0c7d4ede2d885d2a76b124429153b388fe148a9d8c381081d4ebe2d885d4a75b105c1fe53ab811a02449b153a984f60e829d3c38107414e960cc81c2a7471bdc3cb53a1895a17529cfc77d0be14e763be83c4a7371bc437589a926b227c29ccc5f50f01) (q (ReplayFast.packedGroup 6 0x10744c25447883a4542a21c199037d510609387b4a87f0e1c1e5543d8d8612ea448c0ef01ba2242a1cc4c3001201d28bed17d02bd50de18991728f5f1ebc14454318eaa1d6412752cb870e102a95bc46b09ba130a957c23324ab0c84144524d898a035c14451df8aea401e9578858a007014408780889f7f43fc2ea4fbd8486135a7d9c55709ad3ebe33486e09f5b04a40d7818a8c17182c21c4fab8c06063a7d2c111037602da7d1c319051d3e760eb81589f37074409781ab256d3e4632793fd0b053d8605a86f50a653d061ea8462945702a40e04a09945628240a48a869e7f01ac034822102f13cee442889f0292223a79cc5af1e6b1df43ad4f258eee0f743c54f218efa17aa1e8c3d106fd3c6624686769e2f19e439c87829e2b07849f345c58e7e171433d4f0f8cb619da786c09d0a493c2e3be85e69de31e3c2994eed8dea02d41844ebf803e4952754c41d088d279602c80be9363026497849318df2425a446c4610a130cec38c44a59c7240b426f902e8593050404a809906ba09bc182414784de0e8a0a0c141028e25ac78e89308283223425287a92736129476382c90282223448788e90a123c2404a809925ba1b9c29986df0b0e19a43674509812a026404b89b1013a4b7428489e513a514264f789b101ce039404a8031003a234c4e284bd087e12442118eec894b05040a3888d0a12129446989d3121e025404b8ea9038623a2754c9b1012a025c04e89e5830a3ada252c0e901b602543738535094a14ca4a3c25905e114260a0814705920df44e28509128e026437386df0cb219a43a2877113f1251e04b85a70b52184c4e945098282051c44680e901b614244a386cb0b41251e4468141028e14244f289470d9627fa4a3c9b1138a00c400e80990ad64b744f784bd09224272284c9b1138a279407480db0062007428489a29283124433e493d8ad21c5a49dc65b0e8924e604b8610918715bc38b48918e4a168a440c56b0c79174639685a28a13167425b856709164272164c14112a6051e3d1888d2735050644688c711221744a198f1d1186251c49c8141264a25020a0c93d110202540458099012e06149a688fb127602742848eb31d5206dc0da82c9028e0504965920a92731ea43b088d31282061449c49b384b20e6249cc095012e3adc04e92971275244611084669207021c0bf48fb81324b7404a8031003a1b9c7784895892219da3c2c6eb0f25174604a80970ba21e14a2385d11e491e16a1988868c2b025404b94468ba3224444688c7112e185449e88d3128206142d785d1112a1d8404a8099012e3afc7d7809d05d60bb449d8fb31f461b9c22e82b302fd17462fc88951272174449d809d036a07c40bd46158c6623ec3c2861511b226ca30ac0970b6e510430a48fb91a618cc46380e901ce039404c85af0c6217ac896877911db1b7c37086e30e21232e37b8798912f17d43c3489191da224447d8897119622fa47fcf231e2e06b474b48cb8ed623ec9cc91e1030a3c6244bc76b1d8e4e64481489191da025404b8891038622fa448c8d311b223fa446c3ed1196224444b891107d62232784c6ed1e153bc629a85330b0e12ea252c761094a1e4c3d385a292230d7404a8099060a09441f087830ed647444884ed5812a02641b28f8e9d9b0dd41cb48919122225a763c095012e3c22761c77924993ad60a48d20912f0fac44b4891a8660f841f582e7118e007404c802f112211642278ec31d9a3b5475a8ec725ba09fa76ac095030a0fdc7868e9905d63cfa766c44f08b2225404a8099012e3b340c28ed51e1a3a4c1778ef09e1b228c46988a69de33bc479d8f2b074e0a8479a4ecd9d663d847d58fad074e0bbc7d282a11f353b0e461809908464b7446082e7012a007404c802f04fe237412c8ecd200522461f080991122230496e88dd115b09648e8489187d600741f082e7012a026401780971d863c547868f0f11224b7413f88ad04b23ac278ac3eb289606144534f139e3e06b47474f0f85d60bb40d88f9105623e32786c095012e3a2c17582ed1e2a0ac47884ed5812a026476a81af1e713ad604a809705da0ba475a4ecd9d9a0bac8034f0b812a16342994ec381323c4c76181ad035e3c82761cf13012a026474981ab1d853c2610d81c091a7025c4694ef19de23c242278f0e9147221c448814911453c267848e89035a3c2a778cf0d07ee3c22763c0950132025c7588f9b05d63e7249ac25123a1234e2d8861291970fac45d48c7918e039c0729433119624d421f802d01ca05bc46989571de223a2469c3ef1d8e23a2463c935119650cc463802d01ca05bc073843511a63d0476383f111d11a46348875a9e833d04474837d07f606144e980970b6e18547dac61722a13d0607480e701324e6c3c7879f2875234e01680e502de036c46189531d8e4e6c3d0944b0456234c4a04ec782e63b1a49ac8c71e8224d27a7c3f127353d0646588c71e821e8c7a74f41918e0394016816f11963d047a74f958aba1c5a7c7c6ef06113d3e21189529e830fbc9cd4f13812a026404b8eb31f1e06c478949358846105c49a4f2591863c763b587829e3323fc99289029de3025404b8f409d8f025404b895d9d8e3c72469c097118624d44a3818503ee3e52465c0e5289650cc46380e71196235c469843f01ca00b4a258941229e05bc211809512ba) (ReplayFast.packedGroup 6 0x171c73690e70bee17cc0358e15024e37e40e2806900de33e43c9949700de01a473e864b1c5b516c4f04df989b200ac00d84b700da01bc0348e3d00d6385429480b51cee39e4049853b057a392c189810d0f6a072c0e88e2d1f4a3882181c06900de01ac0758027296a39146fc83031c42068c0dd9256860701a403794b51c8a37e467c80dd00360c0c05c80b71c661bd4117c06f00d617a43c9845b0c9608ba719c06900de01ac716817903562212181c06900de01ac70a812703a2056c3f891770ffa39146fc81a9029e062c026804b1cda38cc73b86031cfa0c0c92bc179229e227a181c0dd060601a40378cf901de03ac3c9864b0c613916034806f00d638540938e451c42074492b94b29c8b0114034806f00d63854093806d1c7a03ac01381a3087206a40a787e50fd21fbc3e8932702b6398c0618405013e52b472254b580de01ac9db85e90c46516c4dac9b50bf22702a59c045035e053aa58c7e90ffd4b960d892e49d77011407e8ebaa95f1d542ea54ad85d60bb472582b11c653d5e3c780ef01ba14ac7ab859ea9571c9438854a9874e21e296ad2d500e5529e17780a287e7113c1f947bb8f7615e2a52c7e3294721b431054a184660a1aa4fc6f90d19527637c841d22cd526ea4c8e5509d64262a4cc4e509ba394a4ebc9d7292f185c9fe5495820a0c4ca49c86f0f6a1f0400280729ebf01bc7af948da91a1394a48c4e321615236853948b89da4292a40cddd09d63732a3cd3eb0f2551b611c9172a8d709641cd4f519e4e374a340d4790d023d4487351b9863246e2a1fc6f921513a0e741859ea7d703bc06e852728f2167a4dec9bd0bee1b0c4fd49bd92ea0d0c4de49fb93f60d0c4c6515d820a01bc03690011da2010417793eb10e9421e27184e5208e191ca4190b0a08f42dc15e90869ffb1ea407680eb00d6192c3238ffd1f0e21e41d283a7087a432a80dc3a508793d7e03780691caa396c2708e589eb3037426c80ef0b3e00ac00d8e829eaf006c9e18f558dde1e4a7a9d11927f93d46a31946d0d9d3c9e015801b0ec21d7c25d4f1b83324b2a734cff509c63fda707d2d5241938362fb87869c131df4a1f4e07a8b6440c4f04e0580de01b4823946b2089380680d84ed2031275e700806f00d2381c4eb8f5509da3d5a4ebc06900de38047038f5909b2275c7ab84eb1ea201a4037806b0c9205e47938d2d0056006c8a78623096e38342948f1b037a381474e49d79cd2136407780dd28b627842d186b713ae38242fb914f13693826a2d915d13c1380670084df09b23824707948128ad383e27284e31eb9382626c8e0109be13942718e089c1b03bc07580dd004e068c0e292c724d5382e35984ba9c133d7c8a78f5d2902191ca478f529c0b06b44424e019cd201a47068e051c121364700948a9c1301ac034948d02f13806034806d1c0201bc03588911c1e1a2c4eb87790d561d542f64e0580d2382c27084dd1c123814454806919ca13648a78647291d382e0348e0aa91f439c3c9548d8c92522e70584e11c1139a63198e68a9131d543a785ec8e431c8c39051b7811e46daa43c84f1029521618f9226a9070af4842546585120e94a3254638ef2518a734c3cb28b639a431e54818056006c3b0875f097634aaa3ec5d10f254b6e74681cb1d114a3e01e9194a263137c84e45718056006c94743cb80de01a41e585711caa13b48534f97a7d6028275dc1b125b53a1e7438f97035e3b22743c1b103563aea741c6c1097115c672184e909da0f2c2b3857109b201bc015801b1d0e3a0ca3e84bb21ad3a0e077806b00d23a0c0bc93b7226151f6a3e84e909da01bc86b547d89da19cc341806f00da01ac034801b1f06411c7ab8179203600fc0938233241a1f043e187ef0f9e1ef40ad932704c2074486382e71f92113c7d2822f1df606a40504e8789da516c74353a18b5e4e82a1bc7670f2d3a1e3c388b69c87516c7218e698bf217cc8a789c09c870f2c034806f1cf5389e37a80b50a6d1efe3df84ca879715bc1e584e128b61e1c4fd4561846650da1e5c5710ace158427084e328fa1e9c391856f0f1e0f2c713806d00d23902713c60100d23a1473f8e1b88de5094914850a879703bc075806d00d601a402f86311c86386c74383210d160f2c713808f03a21f8c4198702879703bc075863100d201b47218e870d1601bc03594811cd20f2c2f8877d0ef225221e5c06f00da01ac3a887550eb21aac1e58948a903009c075843901da01bc0358405087a1df42f887550db551f6a3e806909b6138c2708e72a8ff11bc285518183a24602a3ec02b00361364a3e86c1097551f626c947926b951ee12c867ca8f300ac00d86ed0d0212e296dc0a125b6053aa3bd4711ca94d0600b8007268151d640787c2a8e70d94233547189c613a484c546f8f8221042615343a6860282873c02b00361a0425d4e8380de01a474184e321cd0a1690687c1050a21baa36c77528c551ae037806d00d213842768e3ca8d301bc0348e850d1639eaa33d21306955196075806f00d63e1c87283a70d16432c93b90f0a8b303bc075806f00d65164318546380de01ac2d785eca8c3203c249545ba8b64ff2a2fc76d28bb1be43cb545b81de03ac037806b0c621dd4a2cc5b70bd94916922828e8ba303bc06e85d0a8af03740779455a58e168a734c06b00d2386c1d38e68a89f)))) (q (q (ReplayFast.packedGroup 6 0x27ee26c80ef01ba275c6fc859d0a2a168c03680691c82049c14180eb045606a44fd8dfd008a34f43f887f70f9e45d405080ff1c9e1cac742946905624abc71b4d3d80d201b472080ed01d64c9c0ae901b1ccd27ee0348cff09b239a2340c68100d233fc70a879285073d7c0348283045e27eca4c8e5a93f701a41418cf309b203bc06e94551eb214544eb806905061364679845b1bee01140358e11024e37e471481cb06064a043e8445ba7d603bc06e85290b3a0eae9c9859e85070a0c081810501f608bc27184df09b20eac83690671db239dc7ed43ab850603ec11784df09ca136407780dd1ebe1ccc2cf8ee90a52427a141c9d7007e01cc7af83ab0506136479384d908b50a0e3e087ef0f86275c01f822f09ca01b4035806900be05dc43e8fe91ef640d490581cb024e42b42a1846f050526f60e58481824e056a141c2830f610f2e0ec815a85070a0c43743ab845e137c272909e845f08bc03783ab1b6e0f2c26c948d08b737e4a2b43ab879608bc4eb84d901de0374037802b00360af424083ab210213b483f8e8300de39dc76d80fb007e145422d87c300e5116e07d806f00d63dc40369027007e009c3e780a101460ae40d481af20123ec41768e45209e4c54a0b83a720e90eae26c84811e4e0f2c4eb822f007e01bc015801b020a39f40938d3d1cee381418991c10f821f0c3e4918f22ee1ef441882b91c0208cc98a828907561a1c710852d1d0e12ec33982610f26116c3c486c1137a1e044fd4e879c4203ac06e801b0b8212b40a781a9016e0b9c1a4834b08821c4c11283f10d9d388606e802b003602e425b81a91c4134f673e8105007e13640378e871c0a47043e087c30fde1f3c3de82b91c0234f477c84ed1df534f6119802b003634f4177851504c219cc25c4e8781de0374015801b1d0614540828f27007e01cc3e087c30fde1f3c15c915d062634f474392c7224934f603780290142028c0d794a705ce0bac69e8fa113ee4012743c06f00be3bf477b81d9284139f6082803f00de13640358f8309da3e0403987c30f921f3c4188e771d5639f428a80a305de0ae47b34e7d80d601bc0368f6d062603bc06e802b0036167c25c87130d060d2c1778f669cef3c9c734c0ef2469392e177809e9c7b07640ac4d3d80de01ac7b39017024e4c9a240c22f00de0f2c69e84809c670d0c2254d3d9a7a37e632493fc9a7b01bca408e3c8903120427684eb21a9120686b84e921c90f2e03783cb1fc6120415e8fdc910b075ca42448193ae01bc03583cb1eca049c0368fd31fc608bc075802723820c4c3e091cb0fde4c9c7f68481035222147648e87282e06847eb83f527a122164eb822f079601bc7f18481035201ac7b2812700da3f4c8e087c10fde4c9c3e488310626041406e801b016e0b9c2238348890301bc0358f65024e01b47e991c10f821fbc9938fed0f861ef48bb87cf020a00fc26c814f0b8222147fd8d3d1fea120415c8fcf284e024c7fc4d3d80de00ac00d84b70a2a14a40508ec8910b01b40378fd3020a136406e802b003600a42ae84e91cd215c425b84bb1f9e145433982330142098476482e705d202dc7eb89f7037d0f2e117806f00d622146fc8d3d0796072c7c084ed1f050f2e11789d700de01b403583cb208a3e0483f81271c950f2e11789d7020600fc1e592d49c4317040a74d3d9bf208bc08189d7007e01bc0358e2107960af469e8f76879718cc1e54e21910a08bc4eb806b00de3e040938103007e4a126fcc885045e275c08180eb01ba01bc036806b004e006c0d481b1035637e48228f811df23f1c0e580b703420b9c1fa8e21237e0bec80c9061241a08cc18c92229c43009c07581a107ea01ac0378f8100da411483f8e452382489c3e090c52396505c9e590609bf3275c0d881a9045e040c03780dd00da01ac02f801b1c4237e47bb8f6d1d5602dc17382bd1efe3dc472280930a7647043e087c910de20c40f9c1f3069137e601381a901d6275c11784e91c4206840d8806f01ba01b400d8e33205e3b4482080b9016e0af429690272086024c29d8e771bf21014800903d062a465a73bc2bd238938ce4eb81a9045e38cc7104e4ba5064702719c885045e275c71982bd1ebd38ce72280eb004e072c0d084ed020601bc7258e330a76438a725c0910126417c202922721853916037802706260c7c18c9075282e413a719c1cb020600fc02f91949c4306ac081806f00da01ac02f8fa91f6e3d8c0e58fc5057a024c29d8fb123820c4c8b54d3d83964b52442ce33039601ac03781cf1f0a34f403484d91c8a446471081791eae07144424e4580d601bc69e8e3d89b2515a719c22f1c6638f407780dd09b2168c037806b00be4b1c69e8dd901261ccc3928da91bc2151ca4a4e3d81de037426c85a300de01b46c592c69c6708bc4eb8103007e38cc94588089c6718cc117810303fa388603789d7045e38840d884d91c664fac77984eb1df538ce0378d111ea538860d581a901d60374013801b017214a47109325034538860378fc109d63f22117c06f00d2275c72a822f1cf50f2e31c83ca860706c41814df981ba006c17e80b6860703f4050422f80d201bc26c83030b8217cc2e38e6d1bf208bc034806f00d603ac01381791c6622a471085e90c46068a117d0e700d201bc67c822e9c2b192c9fe4df989b20c0c2e0806f00d2) (q (ReplayFast.packedGroup 6 0x3f1e0ee80f69f8b0d9470c4fc182920e5a503c149140d3ede0a4839a9f6317cc2fa8c889f5709cc1864fa983ee3e962b786449f4707dc630435f86be0c327c3cf870c6a18ec6b24fa18d861eaa7c5c5cb1f131d0c1cb4f879ac618e46f84f858be617d45b54f838bea28c27c0c10723bd3dfe07e92e29efb07b49914f7183a6462a7b7c1d3239901ee083807a90fb042443e445b81fa116a7b6c76d293d3da62db937c9ecf12347874f65821a4da27b1c10303f93d7e08393f89eb3075c98c4f57862247ca715c0951c55275e37489d69eab011ca534f5383aa3eaa79cc7611e713d4610a86529e7f0104a0e4f278a96508a783c10125a53bf619494149df3011499f4ef38216469276dc109240d3b462a385129d93019c8d34eaf807a47fa454c11311510c0e02283029d571e9ca394e87866a4fba742c1ef24ed3a0e0f193009cfb0f849cb4301822a0c0243ac0fb10e939d637293828c1707a430549198f424e6a1f7c3ef12ad0dbe196910a85eb1b8c1b786e513d22464374890904b20bd2504c05704fd0bd6046809105ea242248fc6b70d96135a482c68b0f5d23f60cc860f0eb2103a47cc08f01220ffa450c5590c0f0cc407b436f92323a0c303891f0f1e024c04693590a4239d42ae836f0f1e246448f8e830c0e1b9404680930a464d6473a85210aba23e48f686e90a2a195c11180bd1cfa282424888a091f3024c046891f0a4623c623f85d68c0f1ba44788617123e023c049808d27562414291860708fe124447e93af11f123c637486e511e13a0e741891891e3023404888f11332260a741ce831cea247c3c78093011a14842ae864e9d074d6448f4e7d8126023474f49058dd21b944824e75811a024437486e5120226644ea49a7811e024c2d385b10c12271a490c21b0ca9247e372891f0dce269a48fd01d0dd21b9c47a491d870e0f0a48cce750126023429086e3124a1b9c48c856b1242157448e878f0c46193a48ec91f26f2247404780930c1239de2d385d29ceb1b9c48c428ba6820a2a737d17b00e539a63ac83c69c9700fc9944e4588d6131a721c11501793906174919e8f5f4d043d7434d90b21c5418b91b30af615dc0fa8515256a0d3271fc55903de18c271dc2391f4538de0a48a230bee28c271aca03140217dc5074e318efa17841e34e2d9972124464e4e11807a3842305c13b0c1538ae034810f225d38963fa815e9c4708cc18f82869c43043c99b4e1f8b62183a336c66d007138663d387369c2f103c21f4e158d323eca709c11b2351384607d93e900e538161d991e29c031b9c33786d89a7b1e947aa49fb807e4f8a4f0c1eb087908f611e829c93af0b6c18349b5a406063a4a1c7bd102922a617d88a580b202da448c08f025e07448c44883a35e130a340c0550a060222141c7690f0508be1ba874480571a2c92a401b81de0374036806b09b2275c117828300361a04272803f09be138c7b78f7d1f0e00ac15e8eaf1ee603ec441859d112214547c5868b05723da4a5391f1255d220e035801b045e1a0427284d909c63e1c26f8f7d27d634fca4b91191f111a06035806909b2386427084dd1c2e384c9f5868127fa01ac0348ce7223121f60d88e4a8ff306ec05c46438376068a22dc04525c911660e5845880bf0e949b2402b9e4e116a00dc02b045e006c27184e500be01b482489d70506525c87786430cae520c0369049024e04148e083130f821fbc8c782b9264e407c86593150466113ca324643845e138c2728ffd210d017e01589d7003608bc26f84e5024e01ac034864302f2525c02f914f0c46227c45286478b52172202fc4d9045e139426f8f5121c2116c02f46439bf200aa02fc22f13ae00fc272828300da412c78390eb208e023423791c10f82509c15c90208057525c117802b1c5a006c27284e300d601a4a2d88b702f207c4321402b803608bc27287868037017c340822f00be137427080690c8e39c426c87f910fa00ac00d914f287921f60348cfd00de01ac45b81790bd2453c325948e8ff31364117805f09ba138403486471ce201b471f80eb00de01ac01385f7296a17a48a78617113e15c40bc8f3f042a38d48ad8975034608cc20f91fb1c45191e4eb805f045e191c6fc8681a29e516c4da85f30bee2782323c4dd024e1364037806b00d205e42f488830c8e22a471581cb02b61fe43f9884b10121a0443e48a99e4e51e2441c8a928b617e445b487d89ba03bc076806d00d238ec43e88af0d1652ac73a487d80d21a1c265846f1cdd1a06035806f0bd2137426c80eb00d200ac00d80c7098222bca318779113e17b42f985f703fa22dc0d481ab0d5e4cb425d8e1e80bf08bc034805f0a8639fa02fc06913ae01ac02f817910fa38c414181cb00da01a47208127057a393c189845982121ed202fc4d900d208bc4fd8e8109b639cc34080eb00d2275c1418127045e27ec740853d1c0a399c22c80ed20360a0c11789fb00d23a044eb81270a7a116470080eb01ba08ac441822d1a7a017c8cd81d91c860f6c4a14d3d80da01a472083131a7938060348e009c0b01a407580dd08b208ac441806d1c82017c18f83a703ae466c700c10d1a7b0af47274883811a023c6fe81bb1c49116603680691c82017c22c844f1c9e399c189810d074e075c8cd887d07ae220a4fdc06919fe136407780dd1bf2168c4fd87a728f9) (ReplayFast.packedGroup 6 0x56de60f841718bd52560329494ab235644a6d55b597ee108c5d455b3a12218ec7ef55b182de17a2ad7c1970c2556b62f18178ab57159c29255a98efa16ec1c5875aab4f43fc2e955a58efa4582ad1c16907815686785877d0eb20f0aa79d4f317953e162fa8b94984f309c6178c430be63152613cf850bee17d4613559f8eda2f9aaced09320de110c7f44bed97da108c5cf559b883a105c5cd55998326184aacbc41707f1565607180f3045908161088204ab27078421d559183c606faac7c1350bd93dbe11c8f6eab1b105c7e7558b8ad21c7aac2c5672b0956269b380f72b0f02a40e24b6f96de159c5b45585891617cc86d55838dd20b6c36f558185b6198c37486dea5f310a497c557f8dd2445aabec3ed1231240e0b483db120555ee50a85f7142555e623995778bda4c2c2f355758332184aab9c0e101be10f2ab8cb3d04b22e3aab7c293078d55b628b8f809e831ea410d84271e814dde1f09376aabf1244aaf556b8c464daaab4cb3f04b22e42ab3c3dd123155961b58736aac7094433d5561883a5012aafc48f18d155762c7857f01ed556e04d81c4aab3084caa2466d8ef21d6c335c66b0cd9555e0cc840aaaab16bca3155538306458aaa8c85f1019553e1ea933f8f4e4cfaaa6c2592a970e543a09462aa9309a413a8038aa8f1adc66f554587d64ddaaa1c4d50d5554063be9500aa8316e43359468aa7f186c54951f5a3ea15d23e6c84d0f9954f6376879298cf12442478c66aa771ae465f553981620712a9bc6170f3554d60c181beaa670fb44ab55318e761812a97c639089554b62099404aa571b34612552988fe19eaa93c6ed203154961ef878aaa4702c40e155218d722c5aa8fc2592a3b0e543a08678aa3715bc31e551984b20e52a8bc5f3091e191aa70c19929c154562f585ed0aaa18c2290c6390a41544e08f822d01e61682a88c5b90eb5543e0c19008aa1b01640e14965881e2594205550b86820cf43ef55098f1e119aa83c5f50c7d54162ae86170c79540e2b590faaa030f6c8b054ff87ae4e1aa7ec3eb030149462f99250a9f706fc0e181110175534621394d0a9f3008401b84b6a9ef17d42fb8a6ea9eb1dac3b48bc6a9e72f742f98bb49f0b53cc61d4b6196c22dac5c485f316f12d86a7a8f850bf22d82a7acb650bee2dcaa79c5f9184953c65e185f7175953be54d8a770be62a2aa76c5510a5d514604a80db01d25142a75c01b1135009604b802521990b76a6f8408805300a412782dd01ed53a608f915ea9cf199c1358684a9cb15ac2b78b5ea9c71dbc3cb54e1a9b6102c868c1e1037d4336205840d0132537a7f9c0970132103248ac0db01ca08b448a4fef9fde433431d8ff29fdf18dc31a8fee9fe33fc4865863921a1537e1c6838f00715376333824ea9b706fc0e181110459536629a81150b45535e20486d70eb545e60a7917903f953563618ccca9a742bc850851b1dd553463be891ca99f1abc65f54cda7f20e52a65c78f08c5532637c8716a98f440c66154c5a20632baa61c7410729530639c8798a97f196433c54bd86864d02a5dc7950e3952e620992caa96f1be438c54b58ad61c7aa59c6f70e3152b637c94ab86861c62a53c2ef0735527e30d945ea933186c3cd548f9d9a2f72a46c0b1095e14daa41c76129031bb49b9547d8eae1022a3cc3871e7151ce2b3851ea8c7518c33d54698ef21d6aa32c3db25a9518e23f85d4a8af0e1c2188408a8ab16c402d85d4a6ff060c9bf544d883a11127e2c6ef1f8950f621e8408a84f0e1c208542386764c62a0ec213038950562f9848f0b91503e02d84baa81b122c2f98646a5ab0a6496a53f986e610229f7c5891c4d4fae1b08eeca7d312442e453e38bea2f5a8f9c1a323e610329e8c5930ca14f2e0a484911f114eee3bb83d907854e0e8818ad8a683112c9a082f6a6d3104c8ac534183620e6a99fc36b08c14cde0788224a65b09647db532786d63862991c58917694c660f8844aa6031de426885e6a2db0dd48b652fd8442194a972c2592779250612c8940a5c70e1c213840aa5ab1dec48e52d3813a148a95ac01b126d4a1602b80b8a5070a64355528183ee3aa2905d20b0731495e1b08306a4ab0cec183522383ee103c204818308264d44224809b06760c22905c7430b99481e0c18366a40716fc0cf860ea3ff026c18651fb82923e267c485cca09f1d2c82751f383464bf28f8c41d22b547b63b3876d19b9477e20481e703454736047808d26c11dce3b986aaa38b03cc21e51c1895e17528dfc3d5078146a600d89a092df006c4b751a7865e46960f3843aa337060c1ff518b86ea0e628b3c7a50c9d45763b7912f883a1e62102c20501ed442e3bc86aaa1df1e947e950eb8292479a873c5bb0071438e3bc85e6a18705a42f450878eaa1d3c2f3507f878a41d60f290618266068a82fc11f0b45413e3a385e6a097104c3cc504983ee06e2823c5a90b993eae1ae8faaa08b10cc1e250438eea1d6a701d40d1c0541065a9841d168140f601c838f204f16ec3ad502182923b3280fc61b22a14076086921ca037503c72d50198eba4eea80bc7a50ca940262d4944ca00b0d8c18644bf8eba12fa800c0f104593ff620b8c1c9ff70d741864ff9894e1a127fac05b0a6d3fb625485369fbb05242e54fdb896209f43424fd795de052465d4fd38b1a193a7e7c6f922cd))) (q (ReplayFast.packedGroup 6 0x87c32b56c9809a47c206cc10d01b15b1e3b784230f315b1637496c38cd21b6a422c1dd10895b061f69356a4ab105487c8445058a4952b5fc2d7081d4b0e01092c2ad7b0414906507d89d241f2b0cd619007158a62ac9628abd707a4af54e2f820a04240868e2ead77018408283110fbd5ae622191a3862a468ab48d69124195ade2d796b58efa05a42f65179824e072c8bc561780a2585ab55c5af26f957c6211837d07f13e4e33495f09d6f5aac7c98eb6ad670bbc00b8009102a1f3c3de8f5504c219742438676ad63163429756af8e0a4cf2b56c099066258aab55c1b11d6d24162a58904ad5303ec03a56a7839a042c3f156a58c3654c43cb56a38c9e047c3294d07ad4635040d88d06ad4706bc0d58d08ad430afc23352258a9611ac26e92249d6f3b140d58eb6ad3f08e42a592249f2706bc7c9569d93de243c12c892cad37202c4175699807a027ab4bd42d05c95a560f3840503495a4e30081a2ad23484c1a4568f862a460ab46c80b04015a2e30b915a90cb202443285faad1320dc2fd568788de150c262568583d20682b41c091011e3acab40c7fd100d036618b80d8904308d41748820a3ef072c8fb8158acff08cc144567d907e1f5ab3dc6e9278159e63669002acef045c0ef822ca59f1e8432b511183da44427f8c10b259d3fbe7f78ff0a9b7536c0ef81beaceb045c1165673a6961314b38c0112cdf005c8b952ed89c24bb2b36c54d0a8218f24bac6e512e959ae80182c2acd31bbc18356678fe61202b32c3eb267d598e0b4817ea8cf0414a338074acc314ec2bb565f80b609fab2ec7590ea617aa50cca190bea2852b2dc62103161ff443556598dce12fab2ac2c525892b96217845e95832b94560565386ba275a212c1db084a45ba572d65315ca440c57386b915c61be42849654aca71b24b29488d88262232b2bc5bb0bd95956b2986b907da1e8c571846108263f3c3648ae4aca7440c573565187ae084c22f43cd879a0dfa8b7c10d0a7e45bab27c6ef26e559365d693bd16c1592e920854f0bcd461e0f09186a437018490d56498d3e4c4ab23c1d9090159162a492b6ac87026419680f6ac7f150c23784c2aa0f04a40e4818aa61f13ac28d930e849b0b9412686d8a8b718dc0e78f628fcf00fc3f351f188d61374869c5c7092525d633186da925315ac320491ba06a0e9c84948e5820a01d244bc7c700e903b6334935e81d71dd407588971c0e03b42fa88e5229e25d2472c0ed0efa1de49fe861723e20a0c4a440ed912e246c9fe86170efa511c4a740eb912e239448d945b01de03b4075806f00da1df43bc91a9129e27d421e841d218e40fc34590d30d961c4248dc775131923963b287808b97152c1199224826304c409385ca912f225c3a885d2912f1dd470388e51252225c48d48e59c0e23949fe8617088201ac03496432c8a05fc44f95070bea006c7a58e5b1ef60524b1f564587d6225c44f5643a7fa185c035806903e2541cb21817caa0f541c44f564383e2185ca8383eb113d23963ba89c1116e1dd43be894f06ea01ac034817904263f04472564187d605fab1fc103039607ec40487c50fe601d4002815aac7b05242e7563b8eae1d3c1e353d5a7aa01d2b1cc37d082a0eb2b1bd35f05b651f29afc6e926bd206e119881b1c4521f6022887c9ecb0c5c7b255f18dc657c2997c0b5265d24863d489209fb71bd47ed53898de24e22715c1ef1c553d5607f8f54ac6b1b9c29a56338f423d4277cc0fd1df154963bb87a12a490d36416834c850b019414249878f52261a959c3192565383e0818e0ea44b1a2c912802aac6313a40218074ac5f20643e38073000e0a228c0c08f2301529ea53844aac5b0e141cf562b823e475ab14c32b2821589e043962582d205f2802c0a92009588e02c81bcac43025429a561f812e184ab0ec16b2c3717b4aeb85eaac3356fcae452ff8ea21d4c09e4025812e026407280e725fe0092afed4df007206542dd95fcac2f043c05d5615918e05fab09d33501ed584620b8b4aac1f1d5c3a783c48ccf199c135960d8526093ab05c7fd0f851a9e353875aac13086c0e24a33882e28caa79c60d0c264cd40f480f6975b2eb4a795607a6ea07840f381c0a0030384800560583ba10e2b01c38b0871580601c8195219957fe2dc847cabfb058c09e55fb870e5692a88c77d2a21578638495e10e6d57e638486daabef188c1b355f5858a060c1fe55f385d21112af8c7050db5409e3bc9026abdf025c04c840ea1473b9c31c8ec4a143422c8508795214557b610881c4abd707bc2054af9883a105c57c55e9882e0feaaf3d5bf1e69579630b83669e6b16dc79a55e3a4c21842af0c32506561b6aaefc32505c93c1e0248f06abbb0e041cf54f183ca04cc0b74bf997f22fec2fb8c0697f317d45fc4bada9e217e45d6559f8f364544acf55db88264e72a2cd45927f957660dd8180abaf155426b538b8ede4e2aaeac417088d2eb65d58bad0bea2ed2ae9d5c3073d56d63bd95bf0eb5566eacd95b49727105c5c955d1807e01d2ae7c12703961ed2375c6eb2b8e39d25fcc5f917f157361e381370eb5572e07080df087557263be9026ab8f1b7c38482e4ab8b2c4c2fa8b10ab870e0c1c28038ab7f0e24adf528980b24a22ae0cb1b167217cc59455bf871600e2adec5510b3956ee53685f514dd56e63cb879d0eda) (q (ReplayFast.packedGroup 6 0x171c08a846b0bfa14542498d47106a01e4420963f19f517f62fe807919d633bc6768cf1046648940848d0324ea154c67a85a1039a110c319886503f517f63e087c7108220dc95b85fb0a7218cc2d043a9810e20bc0c08aa9057a0ae415683db02f25b4426c8d41283e045427f8ce91aba356c6aa8d5319d635442e3804d020a0c4c1199225262a01e46b387c724ea20dc6ac85fd07521e0a674c11503525b4403584d90e921d343a581ab2c2614542be847d19d207949988133005200e401d8d4700f233dc67d8cf91a8a58fc42088349a8f1f043e18841101e5c046a2c5c723e2124c2368dd899d335146748d47009a51d68f8947500f1584e08a96d10f22390c05c82e7060e00ecb09970300f233a2b81c7c10f92210441897032c7e3522b09c11500d60794998906105a6584aa0fc359010e20bc0c083db15521aec15c82bd1a8206a415684d90ebe1d843c8850700b2353c0d58e2f268a279425e80e101c60b9c1838469283e00fc03c87c10f92210441896892e0736a46a3919f26ca3712a0fccef19da33e42e587111a0538be6a785151aca33c467e8cfb19f238bc31d911d8a7a4474b1f4d65807e01e43e088411aca58fc6ed863b0a763e026b2cdd91bc618ec29e8f809a9f3574675803f00f21f0442097089a8305e426c879109ea13e42f0852f03521d2c30690751a8206ac6f68ce91a92352c6a78d45007e14fcab64d418e9618343b08d651ab6357c6a08d610c06507a6f6c6370c7637b2a7ac52926892aa626c8087105e06041ed8aa9007e01e43e388370f861f3c3e08841038a05e43a586bb05720af4b818d0703ca418430685e129ea5c1c0d8970b9aba5c26b1f8d5ea9eb13643b085c729e95c0e01f84d92e065c162e391030bf95c0eb81970701f65c12b83c4d91a1e344c27a963f1a215c1605091eb2e095c0e26c8d771ae658fc27a9702ae0b13646d38dab09fe13d4b1f85191bb52aa60e2875f0eba1e443b18ceb19c61aec15c82bd036233b41868cf115520bbc1418aaaae0734446ba91eb1b5120be04384d90e8e1d2c41785ed02e636dc679803f252b01e494a87c0a6870404b1f851926855c066e6963f1b9d004642097012c7e130c6f18de91b8e352400881070646074c90d570180c2376c6ec8de11b8a351c083832303a64d22b7fc75f0eba1d8c5c5814915d55a26b1f8469098614f46f15295908258fc6dc482fad125b6c04385e102fa20bc2e396fd09b200fc03c87c10fde472c27a82b9057a34ec6b98da7024e4a54b7d8d451b864d949e38d9aadfb13d467b482f905e00fc3b084d12db6136441780790f8e20dca7ac5fd29ea1e0ab7dc1d7090120be04396890bc205f4b6d835909b2339c27c82ad05720af40938cfd19de33b4678882f226e20dc0ae8f1d0bf920be086823306261d7c3b08763103220bc14383a719ea3a14681871519662ddc12c834aad13021c26c87470e96179c2f581732df633cc6df84f9007e01e46dd87c70c6a5a22b7dc5c72ddb13d46da533f823a0c3291bc1072c613f4e27c85e68e1714647c04359a46e0db4365835886db0884aa24359a46e0db43af87470f1a1d843a596d5267e5bb4adc820d01ee0d6438585eb0ca63f4c2f3816302e605c410a84b50342247c01180b91a1a350c6dc8db519e6369402281af020a4c3a106c78d041a18ac32955b98f1a18a42c2864e8e17185c99f96fb0dee1c2ca1b875d2b7157e63a487912bf15bee3c683590f221cdc91b86230c924cfc315964d034e06fc2f087610ebe163425a96ef22065be63ae87610ec631cc5b593ff82922b3a99fd6d5267e48dc1b6874d2bde10249ff862b0c520b8407b53ff8e9a57bc3c686530c9e0b84b65533fa46e0db499f83db2de21d1c3a6874b2daa4df48b0862906664ffc21d533fa46e4cfcb78c78d041a07bc329568b88265a2ab77d6ef1b9a36d427282c119ed5bbe26e84eb1b6e0b0467c5565a7ce1b6a99fc7490e9a1e4421b843d12ca1014923c3370db548de1b687470e961b2cb6a86b72dda55942f585ed2bae155401a84732c9a491c07b92470aaa498491b83eb04264cfc21481a0a46f0d643b0875d248e1d1c3a6878d0f2208ac0dd853525921cdc37b8335066e48dcb788bacac9b05e4160817aaacb1d843ae87470f1a1e443b1874b02d25be488195650bce153c2ab873706c25bccb2655658f1a1e4430b85590aa25594b7756f982ce5bb4b6a836d01ee1c24b7bc7910e921b62b77c7610eba5bbc5d656f595ce052465756ef8eba1d84a238c26addb1d1c3a5803101d2247c2f681692da15b2e92396d50e8e1d2cb2580f686db5b2c365836cad971e342cc96ca86db5bb41b680810f1a1d743b087912c4a2eb4b77811f0e6e1bdcb7856f38ec61d743b08b610ebe570412c8fb1996a3ec466956f18eba1d848ae8c26addf1d8c3ae876116c20204b128bad2dda309c0bc815727155ba62fb96e8addb0874aa2562587b65892b75cc7d1f6231b2b74c5f919515b9e3af8761250d491e3a3874b03c6491a7c8c6291f215b96518825915415b8e3ae876115155b863b087632866228ab6fc5f515315b7610994fcadb70f6cb1356d98bc2194ab6bc7470e96059c2f581e302f12e0e3af87630bea05245c156d18e9a5b42b6ac7470e9601ac03785ecada714cc25e56d1abde231ab67c75d15455b3608981c4ad97) (ReplayFast.packedGroup 6 0x282a0d1ce370ec61d7451886bb00530a0c516401180520fac10680872dba060410e83a903460044417878d0f221aec15582a521ee118418383330bfa0a72417c1a3002200a41f5820d010e05f43c683bd06b30aac23041a380520fac106808702fa589cb684011841a00a41f580872dba06041d486bb044211041ac87470f1a1d8c3a5801106ae1184161841304a2179c30b81a30b8e20bc2fa8ac1170605244838b84905f19f4b7f41a38eba1d848ad8cbb1f9e32e2008c02907d600443c68461041a021c1d4802907d6060410e96d50e921d1c3c8874b0bce4bd436c401180520fac106808703020874b6e83a906ba114cb65817d03025b540ef80f70bfa136428380110952126c0b1824280235b540ef80f70a721d7c3a387610e963afc2f396290c5a068c679803f00f200443e045fd8ebe1d843c88021006e02dcb6596d30a0d0ea610684f900520fac043817d09b25bb46798dbb0b8e013403c87c7106e17ec31a85e11b7d083601483eb06b21d7c3a4878d0eba1e44106806f075202043678699057e13542338461041655921d4c3eb02fa06040ef821d2c4a5b443ae806f0ebe1d243c687910d9e1a6426a80f706ae5594230420d80520fac1ac875f0e8e1d743a58db70d9e1a1c10685fd030233cc7af8dbb224a179a106c3eb0f1a5a843a3874b02e217b2014c82f075201f401496e70ec21d7c25d82c108d20d643ae86cf05760abc15f86871ade36146d28db71b7208cc1898543051246b42654029905e0b043ae83a906b220bc040807d10c61d7c36782bb055e0afc6b7804b0d0e01a43a4874d0f2236d426e84e71b6e36ec6c28da509aa134c886859f00ca08cc189820d2c420a248ba8db9264a024c23687b9024a049c09480391a72350c01481a690c720bc43182c11b69218e41783a90e9a1d743b085c718e60b0415795a5175520be4178359075217f4554886313f633a403c87c1231e21041ed875f0eba1d8436782ad05720af43438ac71a12171c6398bab9e3a2eaa684c6871b9a36246b986991a1a59fa674c4eb09da37424fdc3a9105e2aa443183590ebe1d746848ce909d61b3c34f869905720af43438d891bae35cc6d392af22f627ea674c82f06b20ea42fe80790f8e20dc3e0918f1a12153c55488630ebe1d743b087910d9e1a7c34c82b9057a1a1c6a38d891b06171c6388c250bf60d0c3198ce89a8f1d743b08d0d05120a341198d730b8e3c746394d0d86420c4c6d94d09875220bc554886306b217f43af875d2dde01e43e08841231e1b3c15682b9057a1a1c5638d8b1aea36a4673c23315930c4c1444ac79c8a13242638d8901ae005c144486386b217f43a3874b19ce218c0b991250bd5218e3b0875f096a14a428a847f158e139456488631aba34443e18d078f9e0c0a564c7610ebe12d429481c502f214543c6874b0a9e1784b6b86530c1a168c83080f91a0e01cc3e187c70f9e202c0508d0928b63462563c7610ebe12d429481c502f214543c6875d0ec61d2c03c96f90f821f0c42087cf1a1a1784b6b86530c1a2d848308ac91a0e17d45634d0d9a1a0c0cb854d0d9a2258fc6894ce78ec21d7c25a851519ce34342768d471aca353a6a3c7470e9605cc2f64d0d86b217f423f8ce710c61f043b0875f096a376c27282bd1a1a38ba673c7610ebe12d43c896e700b214ca564cc6b02922b22554c82f06b20ea42fe8aa919cd218e3af876100f201cc27684e501f6376c6e688631a2134368c788410ebe1d7436786871ebe58fc26484c701ae15242a58017051234346f7869b1b1d34368928de699cf1d7c3ae8db50d9e339c6db84e52529339e34396e70d321a7c02c805b1b8236146868d6f255e03ec7374aa9905e0ea43ae87610b8e13ac6a2482f875221944178cf319ee171c67683590ebe1d7436786870bfa1d843c882ad057a33bc6788065062608cc1448815103a1f3c4258aa91a8e139c67e8ce719c60c341778f55091a2c8a673c54f0f1a04542d18cfb012611b43d8812719ce05ccb6c4d478eba1d846a2d10318e533a658885a30b3602b41864aa999ee33e4b778e44905f2194676835907521d7c3ae86cf0d0e1d8425a851519e60ab415e8cef19e20c4c1198289102a20743e7884b1eaa338c02c882f253633e2432c2b919e520be3af8761105e13742708cf719fa218e29484b4905f1d7c3b08e45098e33dc23484ba8bfb1d7c3ae87610076001c01f8045009a012c67b8ce319da1b3c25a929b054a0ad4343852919f233ec6778cf119fa150c18984e1249213221d4c087105e060415c83a9007e012c67643a9810e0d64417817903020f6cb688aa9055a0ae415e83a90bfa33a443285070ebe1d8402c84d91c5e12f46a788630c76376c67e96891a8348e403c4863810e0d64417817903020f6cb688aa9055a0ae415e83a90bfa1aec67488650a0e1d7c3b0805909b238bc25e84690eba1e3432b8763220632bc4f189df0bfe2e246698cd710c6050c3d88257120d219627a85e12dfa356c6b98dd510ca073c7074ce98eba1e3432b81790ec211fc2e385070bc25314432cf871bda35822fec4d9022a13e427f8865009a17f2432ccf71ab636246d38dcd02060c4c4828e4b1bae49d46e145fd8b8e17f467c8d5d1b5235d46c5807902060c4c11993150f821f0c3f3918f101e0054096812b0512125c32d92728bfb))))) (q (q (q (ReplayFast.packedGroup 6 0x3a2c3018f531006214c289523186423a9c0f0855324615d5e06981db10460ecc74c511b839e446abaac5471d3d5d4e2a083232365475e19591d6aea3040c03a4009903a463c42587c1098a002403c42cd863a0b32ba7d1751c755d36083973eae934c4c74d573b89b64baa0f0d73f2e763a640f081eb03ce3a3474493db2e9244dc43d5749ae763a640f78ea503ce078474681032e863a2c047932b1d2201940e387c7241a3a3c3ef932b1d220c4cba4573bae565cec74481df1d1a040c0f68ea5038e110cba682010c6e3a8aba6d73b1d12077c746810303ca3a2c04781ed1d4a4cac748831f00ca071c402974310dd5d2e38b8edaae774cac74883a7063e5d34b9d8e8d020652a498a974aae9b1fdc8ba932b1d220e9c0e394851c460414ba5ce8f2e930ad474a57478e56168aba2d4851d315d0e2a28e9eae830414b9f573b83be0774b9d8e88ae175c2c74c573fab7637d2b9ec2ad1d215cee8c88e8aae730a9c74b5737820e486ab9ac11d0e695cce29d973188da1432b97c2ab1d295cb6154845eae573a54b94c2bd1d2d5bfe75387150a820434343830f29de3a2403181d7248a3a441968e932dfe50aa922c1d700c60e9c92291b3238e205c009828ea48b00340079244a03b1c5480e517ba2f601d2b93cd050a7a14fc74e96e71d495c962268e84a51b0c441749691251a0b2aae4c3331a0a00cc09c97250eb657243bc829cae4b00cc19986a32e160a7288dc53f22355c8e26c80f91d42046cb90d20f1be95c7e74b82a11d1d0ade15b8e8e8e4f211c424913722ea056c00982888517138c14586870e4e1c42b8ec069023203dab8dc1cd062a21bab8cc091063646ca146d17b051948c618983191d2a48c47495717850e45ec90753c9a4f64f22b8ac7c110825c4eb1f8e9ea9ef53dc345884922ea4abab88c10700e95c3e2708ea2ae1b0ed474b570b87623a5aa36c09128d95c2674993651d155c1e345854b235e205c262801700555c0e086832109c62412b80c2e910e55bfe4338702856f0adc74b56fd9d1217847525227a44e3a22b7cc2a11d2d5a7e74a8317021a138c48294399d224cae1568e969c2707ac995816f003e3a8c27084e51d42384c6fa532b9d2e05d60ba8f279bea38162728ea29047208c746927102e604cc74581d31d32113cab983f29047071c0e481cf039a3a2c7528e9929e205d42f08df51d463a742728823235e1f14a1c48239c0a3a4ca788823105a3c9c748833305420a9c1f58e8f1d2a10d411a82e907ea0b2a793c5e11c0a3a4c74e94f102ea37d475184e50bb6178c04b806b1a0a3c9c753833725ea3a1421f8441089a100c74a875b069e1c4c9954f27ad3e3c9c004933aaddb00ac74e55bb85823a5aa7bc68b08d6152c26554ef8bc248b63ca8ea48d2f04342a087150af248b41a546918d2e1a427fec4f51c2939ce7fe8e7309c6436a7fec4db09be3a0275bd4ef2b7653dc2fc8a849b7f1bbc1b08dbe91ff3adc47f4fd988863f625f9cffd18b52e9661e841718112e665cc8ba508462fca5ccc41d082e2e62b73c5d90bbe09227c2d59b2dce105c5cb841d1f095b9e5f685f52dc72e8c2118bf0adc3040c0fd56d998862b140a48b5c9433286450e566182ce05f2790c16d1e413d6eb308f5b0a363a82b30c51d0a2e3a7a803c107200e5982b6bcd7b00223482b6ac1cb02bd5b4e09391c6a52b024494a544981f65122b68c5172cc2215cb50c84f0a19598628b9660a5f74bec185529983a24a62b44c10709da401c2bd568580223392b3fc0592dcd28d620781e7081128ce5198a349c2f1d5c36b8e16ac531d6c20086deac4f0d84b09c25113ad1dce3348772972f105c20e8b96abc718c495b80f6abc304e40d055b98b8e13745364b93883a2e4aab2c021006e12eaa34c5af28d152be04c92d8a83f02740a481b89f571bcc7d553b1813257bc3ab8f9311d94bee00e802f25f54e2604a809924b94bee1b0827ea56f03a407280972bc54a5618d91c6a4e70bb41758f2c859347c41644f8f81323eba7c6c25106093c7e04a80991f1d3c4e7898f109d833b047c681af1e3d49260fb844aa473026404b92fa91db03a4073809911d948960d681fca3fb11bc2a184caa3e3026404b93b0a35b4a8c29950cd806e00d41c850618dde4062737c4ad295e4e2271bc0350b7a38d630996850c1938be17d8329081e079c07b4e0f9bde0b5c16e4def8072067c8664ded8c4a18326f3c09925b9374616d89d70616044c05c4dbf84de0c1a6b2c37b027e0e5a6acc1cf2401353e3c686569a8f2a6c2b58a809a7347f443a4b799a722de26a1c6170c1934e62488b709a1b113c7424d09820e04146d64ac7824e0572560cd790e6635b21d4c84110c1068e0cc92e280230ea400896e10346171c881875f0eba1d845508ac70c662b04a774bab80f248e4b1f4ac78eba22dc3a4878d0f222a6c56395b90d962eac68486572bc24d9a684c75f0ec2163425a87251bad2eae37b96f6958f1d7454d87490f222a945638b838dee1b62563c75d0ebe2a843c687170aba193c30b93710f2d2b0635d8f0f15452aa67878b8e9417440c5bc49fb8c821e5438b486384b2241a1d4c011075120be8818a8a8bfb086c329420d85b627620d1c0110ec21d8c3ae820d0bfa068c51245fd802208340a483a9a2065b8a106c7610eba283c71a86bb0506) (q (ReplayFast.packedGroup 6 0x3a840ec80932e9a1ed20aec1371d1204f4092815d0a7215542a78ea51d3e3a840ec80932e9a471a0aed73f051e3a54ba080350a26135c343813d02ba1fd689b962f08231a7c748428f851e3a8401a851309ae009c01681e10242475c3ec8fae851f00d428984d70d0e04f4ba68ea32b7637d43fa815d09da3a543fb9137082245d43e38e9100ea001c14747f59d46057489b84ed0f8e1a9a289c4d902ba44dc3e395bb1bea144c74884111d2a1a9eba0920e882300b40f08411064e46ac1828ea08a2756ec6fa815d226e1f1c3fb917509b204f435385131d2a031c208451389b204f428980748d4f2394289c007050d057609b8e89024a0572208c1371d12018c09e8125006a10441938329064a3a4474c8e9303ae024492591b32e9a3a8427c84d70d0e3e743fa8e3a882304dc744813d024a00d4013802d03c2341407b971d01f204746fa8e8d039605648e39137011e000c3e38e8b00ea04e409d86a086b75ce474843058a763a7a15bc5551d4a180c74f4297853a0e948c841d3874e0a1a09bc35b026e3a9c19a8e9103a60cc4749832b1d2a0cdc74c91711d2e0e940998e8b07ee5d0409a841105723a3c18282e915f220820e9c35b026e3a9c19a8e9102663a2c19b8e9906623a4c1fb8239027a3dba09bc35b026e3a5419283271d263a4414b881503a61a1c8dc41d3852e20541ad81371d2a0c9c74883251d2608e4b76835b026e3a541938e9100ca074c0998e8b011e04f414b86a70fb65d3475080f5006a13e426b429782663a2c1ad81371d2a0ca474c83251d260fdc1938e91047204f498d4137856e3a7409b8e912b7637d403081331d160d6cba081d301ea023c09e8035052e1a9c26b91b309b20efe3e2920e856f04dc74895bb1bea01840998e8b06b60ccc74c832d1d260fdcba080e1024a07842a58f7103520adc22084431d1a4c2474b42b7ae822084b8f4137ae82074c1ad80f502663a2c04780350a263a942a681371bea0efc74e82b70d0e1ebe27e84d6856f5d0415b43bfae821a2c15bc561056d04de0e9806502663a2c047813d236646bc3f09175026e3a7434583bf005504de0e981331d16023c09e835b01ea04dc09a80351a0a01dc350c4d9226901de03b921b0d0e010cba445138d4e5d04b9f81d300ca04cc745808f027a46cc2f08e9d1c0a5c1a0e9c35b01c204cc745813d004e00b406181d503a63a9474c92f52b760ccc7538df51d22178474e8e0512090d6e1ad8e9e877f005c265438bae1e24146fa435b86b63a9c2a3802d004e078428980f701f2200c74c838b1d2201940998e8b011e04d409e8125077e3a740b59141087e3a941fa81d5231a3d4a1dfc35b1d4e0e2c748868b0f5d0d6e0f088031d3204cc09b81351a0a0d6c3ad816b1c2d0d6e28986a10e221c4c0f0813310063a6474f802d004e03dc07c8e8b027a04941df843f087a0fd4220835b1d2a0d3c41587fd1ea6178c75246a19a0a04d409b8e9f0d0e1a8474e87af805a009c0f0851301ee03e44018e9907163a440998e8b027a150c41181c91d1a56ec9fd970f0f5e37d2411c08f233a59cc1d28e128fc746bcb1f45138a2656ec6fa81052e55144e29c88031d3204f42898e970766208a289c1331d16023c09e853907163a4403287e310a6485474f8ea70a72023c09e80650fc6214c8d987c5235e1f844338e750a26180c75285550aa23a74750868b08de1c0c26285690a19144e29c8035003e144c287846f08da145474e8e9b0972136427b9720a42b14e42ab85591d3a3a9474f860324293dbe98d88149007200c91691f702663a2c1c58e91026a04dc91880651a0a178c3ad86d71edd48b640191f702663a2c047813d03a60e2c7488065026a04dc91887e310a648b440081251a0a3a9474f86031ea60fdc74986d70eb6144c23785e51d393dbe7b78e92a46348c4ba18ea4a4631784a77522d900647dc0998e8b03a60e2c7488065011e04dc09a813d006a009c01681e10f8e1f7c29c80f724623a94916853d0bc23a72916c035026a04dc40187c702663a2c0e9808f027a0e2c748806523ee1f7c016802703c214e407b922d29df3a74a51c5431d3d48b6682922ca463341429f85491d3a48b635097231f6547de013802d03c203e4ba680f70aa63a82401c027005a0784753880301f25d3407b8ea10aa248b2401cea702663a2c0e9838b1d220194047813d0d4e46cc8d794ef1d3a1a2cb3784ca8d4f04d4099854d0a963a948a08e9c87175c341c5469585565a7a1c5c137026a00cc14e8d050ef21a543ad413d861e0e2c7538033027a1a9c34d829c8d4f04f4b9c8e95062a5c2a1c5c38b02791a8e2028e8a87170c5cb9743638d461a9a09ece9106323a4c18f8e9906c6101401a802d004e007ca6f83211d4e00cc68286d707163a942dd903d0bc604f21c5ce9106323a4c74f831f1d320d8c2028e8b07ea0c4c74a802d0716009c77e8e8d24623a8406b80d3024a18e43018f532946200a1b1ce9106263a540f0802d061e0e2c18f8e99004e03dc18c8e9306423a9c0198d05228a1b5c1b195a908690e2e0138e9124623a8418c8e9306263a5418f8e9906423a9c062830f024a078468285591d4a5d6421f918708760e941c58e8d0882113436b86392b9a0efc8fb8e88aeb30c847538e9f0aae3a7423785591d4a0c64749831f1d32035c09283f5080a) (ReplayFast.packedGroup 6 0x1de208832d1d3a56ec6fa972b2e82056434391151d36010c03b928b10a101de182832d1d3a153c0ac868709ae11a474f8077027a341428685150b3e4b2439681871d4a073c3268e8c830f178432492da82b33a7c753832d1d3a153c0f0806f060a01dc40893e71d264cac7488239027a5cac18980272372205440e91bd109e20cc168870307ea1c4c2cf85150a1e18040c3815880ef3a7c04988212e564cac74883132e823a7c04995bb1bea04f41968e9d0a9e01dc34385df1d45208609e972b26563a4418995bb1bea5d040309173000e4652408ce991007075c0ed96fc860b0cb427c8e9c827b0c14750813d2eaa3a9a09ed7431d4a5cac9958e9106265d04add8df524621a5474c832d1d3a01bc09e92f48fef1a2c3fb432dab7637d4702832d1d425cac9958e91062656ec6fa9741120a1fde2088ea68fbb01843ee47af9d2e5d5c0ec8e888e4f138cb8846a784660104b88826110221f22289c04122f50ec618b91b2866b14f426d92a4865b5d3474f970f2b7637d4289963e852f5ce475184ed0aaa01b403081e11a0a3a542f096e71d121a9c3e087c50fde0cb414b8e8b012e0ec407b432dae9a0ccc19683351d323a4c75381d701225d4a1d8c7271d2a3a5c11ec2a11d1e1f2441887c12396009c1d88e990f5e3a241da8871047a073474647af8f82472c1d88e9905423a3c3e488310fde075c11e83a502bd08f607c80e1047a0a7487b97271d264fec7208e8c876303841508e8f01f207841d8829d21ee08c49468e928e4f5c7c02080f900e90efeba083be8d4311ccba0857b0e2a3ff4753469d9d36010c2768821200e3a7a34ace8903ae489a2efc4e509d63a7488a8e9a8b2f198c34244cb8d324c4c70a86cf08f61b9434244119d2e5cf4b948e951d2e104474697410e4a1bdc2ae806506260b0415c8df51d1e08cc90687c10f92463c41882892e961a1c74c92df1d4a055c74f4451a82e3a2a208cea3023e5d042a984510b2e3a4c3e091cb099610447484597ab7637d42a9920f09d6139474d8e9d0d324c4a265c02703c2463c8b883a524e23a241d38e99066e113c9594451ab7637d40f096ad00de006c74e9715241d10460f0806d2c860a9474993c71d1d0e2e2398ffc847b018487b823d1d263a3c048831b00824652193c6e9061905e623784ca82b310e47454157839e508209bc12123ad031e09b813d03c2031c1959242827b009c017801d00623a7c2a18e9d0d3213e47de413780de53ba063ce8d1bea3a5409b853903c203dc0638e91027a4d3c34d8710827b3a346fa813702ae14e40f086311d3e150c74e86a90e223a8c0bc93b70b2e1b2475b40c7826e031c06a80d703c221e4a548e97074a3a64742843f088211441fa813d27b63a2c0ac8633269e080496f815d90161a1cb17415981aa38fc30089b510f504f668284031d3e150c74e85d90bbe1d6c3688792826f0cd419b8e9129523a62013c15d1d3a528c2088e8b026e3a2409e8125004e00b40f087271d4a05641938ea70fea156407b838b1d424fec9298e8d08b23a521c5c1590e4e3a943d7815d1d3a56ecb878df50716144e42587cb241d0e2e0ae8e9d06c75c3cb89432782b21c9c752802708223a2c1b18e9524a63a840ae8e9d064e3a443d7813d2b760e2a1b1c15d1d3a0c9c748868b0e4e3a940ac87af026e3a2409e8027005a1a740e58e8d2b7649046fa97031d4105661938e9102ba3a7409b8e89027a05641b18ea70d16491474c832f1d2646e440e884b284a3a7a0acc0f5064e3a443938ea502ba3a7409b8e89024a030cba697411d423a54289832b064a05647538e930fee1a2cba74363864e3a4409b8e89027a049419b83311d323a4c0eb83a724750c9e1b183271d2a5d0409b8e8906663a640eb832d1d26024409e86a086c71c9c75284111d1604ec09c81371d1204f409280331a0a1ebc34a8ea706c61fd414e83a5238e075cae48e988d2b200c1578df502ba1a5474e48038e4e3a943d781371d12009c0168ea124823a340e581371d1204f409288028f5f009c01681e101f25d3407b85511d411c9ea1c815d1d3a1ebc753868b026e3a240ec813d1d3e1c9c76447af8f5e3a5409b8e8903b204f4092832b23ee200e3fa87b48f5f5d043d787f581263a7a3d7c1371d1204f40ec86a1824a1ed234ed34b2ce2132a208c13703064bfc0ae9656851f1a6c753415d851e1044add8df5051e1a1c0ae83a5026e3a2401a8d05074e1a7474c8e97018607640e581d11d4a3a347458555089e04e409d93651d2646e48c787c10d42483a34ec13d0f5e0a3c34381371d1205741d38e990fea0a3c34e869302ba0e9401a801f004e00b401981e11a0a40f421f47f586520cbc74a8e932e8251b23d7d73f018e03541478687026e3a2409e81250fea056a289c1371d12009c01681e125ee048474c922f074e3a42147c035051e135c28984f91d41144e01a828f09ae136409b8e89004e00b42ae974d0a263a943d78df5100603540e581d71d1a3a6477e8e9509ea3a6cb1887cb10be20847ad857690431c4c38a92df1d4d200e01a828f026e1ebc6fa974d09ae1364744812524d11ebe01a828f0f5d144eba68035051e135c09b8e8903b214fc28984fd1be9144e01a828f09ae136409b8e89027a04940ad87b5226e000c44b428f826e3a2409e81250a7215542a78ea51d3e))) (q (ReplayFast.packedGroup 6 0x12346494e8b86d2119a744d103235138ee0e581fc8517198c95886f10b2e58d402b82fd0515388e2a397309c2f038499b4e13822202f2702c05925c10ea62a4863709860ea42fd443583d60ccc21a4df589f24b22686c5450c6e1882682c1290fcd2be626f8896948f15149f84a338e4e14f4a3749b580ae070a44bd33b2c7d21e60308313232921c606d80e5045520ce14995a4904b12442e64823ae5a46fa410c3db052a10b4ad148118c5219442a785e890071ba425f47f78dde4d721e9c3d306fd1fd63d293ce8f5f1d8cae1875a88a31de414c91612b4605a4afd87590e9a1d5c2f585ed2b9615540f784d301ee56d4194807d08a20b0a395c6e70db11a8e01b82e506623802350c67125611a761f283a28d2b1ba416d830a8bbf15ac38b416582ca0e1c822450f8e0a03b2263c70925d11146029817c889f1bd4186444d967e2ce42b58b1c88231e3c23043bf8b0e14da1d8c3872c050d8e3d4938086b741d49ce435983b645ba196c36508c10c1673984e91cf50b4633486630d9d0ade3d1835927750a8637786f50b3d0a5e1c293a8851f1bcc342428b816e04542d24285823e14ca124c115016d08f605884af0a6907863ab874f078503ae0759458831f14fc0ed886e830f0cdca09417582120ec20aeca33083a108c523415983625ae209ec127074e206a06cc32b0e560dc2063c10b2621017e04a805e80ef3adc7a5405f81625802013c6e72679003ea1c8e97001e0c4c15e8e94801f003c03b80f92b7637d401380d900be4fec29f8541018e3a947538e910d2a3a5c6868e9880bf009cadd813d00ee048c74f800f1d1256ec2a3854500bd04f606c802701aa003c744807701f256ec6fa81212eaa3a84753853f018e3a947488e972e4a5d1206cc027074a036474880d5001e3a2403b80f92b7645fc6fa40d9874a03540078e8900ee03e4add8df52df23a3c8be920c818f528c74e95bb1bea14fc2a08ea51d4e1aa414b405f9d4e031c7524027a87203640078e8900ee03e407095bb1bea009c0f081591d1e08cc0ae87c10f8e472c8c7880b050e0e9474b813d1d2a4a34749805f0882113c74681cb2dc2465c0d4808f08a1017eadd8df503c20564747823300ee03e407080d902ba1f048c78287074a472c09e8e95251a3a4c144800f1d12017c9b2828503a23a2a0aec1591d1e56ec6fa804100ee03e4039415985723a5a02fc00f1d1201dc07c95bb1bea024404780cb1d263a2c02f917e827b03640078e8900ee03e4add8df5023a3a340e5917f1d2e0e94226813d0122023cb84413d801e3a2403b811d1d1a072c07c95bb1bea0184a4940d9a872003c7448e9903ae01dc07c95bb290a37d2007d231027a463c03b80d902423a8407c80e301c256ec6fa8d0502b20e943be815d1d220da48b881751d260e1c00783211d4e1b5c3ad828b0bba3a72007c15d1d2204f48c78159074a45c4749807701b20da40ba877d2462047474680f92b7637d40309315050e3a3c00782b110de24740e486a282eb0574748813d231e05641d291711d2601dc06c82f91d1e388cae58e9882bb5c340acc0d906b60784013816f00ee036408e8e8d02423a8407c80e12b7637d40ac8e9d0bc23a8c0c08ea5039e0fac158843d00f63a3c74c841f083a4c520acc13d108201dc06c812106c63a8209ec7c100ee03640908ea101f256ec0c78df481b33a8c74a80d91d220c4cadd8df500ee03e409e84ed1d4205640ae85de827b04f474e85e11d4a3a8cadd8df51d2a01dc07c83bf101221640ac8ea10a7e18d42ba86a127ee3a7a0acc13d1d3a17847528ea31d2a01dc07c811f1d1a073c31b82011d2e11042218e99076655ca09ece9501b23a44189813d0f8221048c7815902ea1fdc1448017098d05d609e87c11082056474a80d91d220c4cadd8077231e009c75081230a7a130c00b8287074a49c474b4159ab763c9a09ed5bb1bea01dc07c8ea309ca483a06cc02703c20364b86816e81b301dc0708d0502d2036474e85dd0bca092434f829c81b301dc07c95bb1bea03643e0920d2e3d036674a807701f256ec6fa88411d2e05d41508e8f241a08f434384c90a960a3a03bd72b2e820cb474e813d01b201dc2aa87af1d4901de03b8ea1065a3a7403795bb1bea5cac9958e912e8207840ac8e9927ce3a4c0c386872372463c3e0818fa5823a8a0c3c1591d32036403b8ea1065a3a74add8df52e56061c74481d91d4a3a8c989869c830f01dc750813d065a3a74b9597412b7637d42f08ea31d4a13b431a83bf1d3e21642ba86a127ed056606c832d10063a7206cc0771d4204f4b95932b1d220c4cadd8df52e82036474d804309d21fd490d40d9827a0cb474e972b26563a4418995bb1bea5d04030847301b21fd48d940d981b23a4c04c80771d420cb474e806f2e5607840ac818709ae4f9c07b8e9906625bfa0c3c8172b7637d4030972b2e8204f49958e9106260cb474e8e9f01261f6c3fe85551d4a508441480771d42155c7538715069e110407a80d91d2607840c38e99087a4dd41d283f5080a0a1c7458013056e063a0c3c32d1d3a155475285570f2a3a9a06cc0771d4204f41968e9d2e564cac74883132b7637d4ba0806103c2024411c946d285646cc34388250f8a48dc74d847302b23ecc26b8ea701ea03641688441082e493c74c4159ab7637d4b9584d9077d) (q (ReplayFast.packedGroup 6 0xf6c3b9801b112624dc1f889a0926f006c4498f1d126d253e05a844e9127224c4b7806f00d617a430b94469297030c03a4893a92e1dcc449806f00d65224885894928be1b2c4a5489387e2253a3b9c77312de01b4035960d116e4ff430b915b082610741e08892915f4ff430b806f00d652249a5806f00da3d1479b910b115e1a2ca1b491b92363dea4cac759256526362ea8759073d1dce4b7877300d601b400d83c1082601a436186cd0d7226544cb890704a2456416147738d922634366896f0036266c8ae806f00da1bdc37c8773132d263636692b493131bbca2249858e561d54306496f931225bc037806b27fa522430b89850d9a26324c2d10b28be2612885c06f00da4584885498993121b2c4b74a2b842e28aab1cc2e3081d58c616d9385081a1d5c1c381ef24ee4d7ab17c75b080e5a5ab0cc3eb2c193a7e1f58e9eac1b01a4035817c916322c4b05c7590ba5498e36c86df06625a5a789c5810b22578a43ac51910e93ac67588f129f8f38849318ab09d83025c7e34eb19d8206c40d58eb09db3582c773810d1db1582e07f810120d9580e664861b19a53af604680931d790ec61d884090871573607291f108750d362a0834ca52b049c94a55c98efa17b4a4487592b75571e248852497eb108c5fa55bbaa2258628d8c0670a9646c2ad9c5c7009a125aa83c5bf2a0d439e76185b921cd567e10a81beaa0f16f401c43bf8dea0efaa82c5410e2a15ea94ac1d725294c263d085b712321dd431193090bd553d632b81e30c9d53ce33193371eb50a3e331828ea9df087c09154a9a44a582ca10525d8dd219c416c86da9c4b0b6c92e41d383ae0e9c71281d2914302644505279811e49e2a51c1e7080657828cac10500c20c5c2a59194a92703ec482548581be03cc2d1547f8b4a5414306533ba67644b2a3bc5f70bea2c4aa36d3bd175951a62db85eaa8b33f3c59e54398cde1b82506ca0d029228ba80ec541203949ce939800ea80703a4308861325ea500aa15c6250c2150960f5816ea84300fc0818072a8270aec1d153fb81220c448d953f78242168a19ad0b9202642c48538335206948a693892292c7d4fc63ac85b30b6a55241d048a58a662294297428f84e60a3a9edc2d90ce258329e2c76d29314eee209914aa70316bc2ea96b727025aaa7c6c09b1f194ece0439662a75305a41ed939ca3433d548d09198a70311ccaeb5375ab7e00e43388f389e4318a4329462b8c563c829b8c2c52d894d3e16a86dca69701a40be533babae5222984c65302e6077c98453378e1e4cf2995c05b0d064a6a98dc26704e200e298ac10906925a6c100531181ce10ea513ca830292289a984d6a3044a194a97fca8b141e052451852fd882e1e6c39e95e8a5d3105495f52db83ee575296cd15123c2185c903431b863e0c6c81152c19532299c0fb8a0c9f4733647d18aeea5671d4c2f652a583565752949c41723b94a3e2119150a1ab072486a4faf823e3eba0e9c31f03a548160e59204a51b1d84a34528b81225aea938c54328fd49a628b97329acb04846b2524f8f524bf22fec7a90bf9492e3d387f6a48714f4b9d44358dea51121dec3bd0869036609080d8a4770f940a352318dda5ac2917c3652cd148b601e96a8a44f05c4b3b51878652461a912c1ab2a0d487e0369642804b00c401252158dc65aba906c08d2d05069e0f281a6a3ef0454a7a434d82120d328ebc5b729e5473e8ad959ea38f1b8cae3489180c622428b9c01f2525009600e80248c0f1b6436f85570c0d435e08893448ff304443fc50d581fa489243bc3f112311a5e17596988993018c0eb87e0866b08cc015881d10961a2c2a586971dd20cd426c84c88d2f08cc015918f0f82011c3938e5b04ba0afc8374335a15a08cc015881d10961a2c19a909f00b2435c40b882d10be2054190854b00ce11bc90f88771cb641bc0879003021a3d9434b90d522e607d47f450d7812642b286ac1711e963dec02581270f6121de34592af103a212c43b8e79857e396a739c1e727cd115622a87929cdb03fc9d9809e9cd31d447344305860a39cc27284e109ba39c2182c3051cda13ac2738e789cdb43542768e6c860b0c1486b51aba8ee42928c9c473232546768b2863c8df70cfc37d8718a3230cec4b0518d8d8612d28bfc5c90e7e19da8bec369042e119a8bdc61b0c791e163af8784a2e31e9c9ae51618dee50da491c7a912460d8a8a0c3c520ea102a872c1850c0941162d495350c09401e14c91be9ffb085432a4fbd8ebe4f127d7c553030d21ceb1c887321f13e763b09392860b0c14872432d8f4e0cb27b8c08d00c203ec9474d658aa65d1a12ec23300ca0bbc023808d102a5acc3e787bd0f6247ac6b2825c9edf027417b4f5b8dbe1b647a9c3310e213c9e04891ce9dfb56cc849424f85c6093a764c6f90d1d3a9e1618ea386660a7244ac65b11293a862138387270d3a7e10e8e8a8b2f1b942cb4b119d3e2c4475186330bea570435d8ea116793a9623f8f0e9d471ae475086cd162d3a8637c87170c6a517a588ce9f16221b3459486bb164a1be4a648635286d3a7e31984d90be617e42b795c10d7253245924e9da6e21e6a74dd15b0f0e18dc2234e998092124cb3e80a09d2f196439c88cb0db53a569588e938eaa184a748c5b12a953a3e35292d89d1b104c37b8c718c2e1e72633cc6718e2) (ReplayFast.packedGroup 6 0x57946418c2f18062ed4211876f29321e6c63d8617132e0d9aaf2d10301ba1e946178c03176a108c3b794528ba308842e854698c4651a2a29c44703e2514aae9c7a50b1a195a9f8d43327e1514ea9b8652a2a331ec70fc42322a2185c70f92be81bb453c06e52b5a932320a70fc1831c3d48fe1ae966b1ff547963d491e491130f840a340dd81ba440c6448c8f176a300c5b5837d256a2224b6386f70df20e64af88c8d26e248fa95acbb5084631cc95a92d9a5b231ea95ac42306fa1dbc2d487450f36196453b86170c361e6464195f10dee085416286530f1e1b6a488c7a91221037606e9103176a300c5fcc42325b10fe68f083e3830657943cd40dd81ba440c5da8c030846514a06ed5d301ba31cc6448bb5180631ec3b7837d084616a43cd87450c3619643cc83f919061bdc162821b0f521b6c37392b481bb574c3c38bf907c63adc2fe8617146e03748ad55e38cd24f925fcc9231d6e084caf3492384363b1c49185fc81bb104c2118bf901ba2922a29cbb5180631eca298aceaba7578c0a395d2abe70854af3c1bf034e05eaae9cb932ba5578e1f28beaaba7440c8b84beba20629da5cec70d0e1e03da5c9cb93173a2e4c2118beaab93474460155c387d64d5aadfc5af0cd944860709120ab77038c0798224a13701149a14ee1ab76426c28c85171dc1426e84d851d1dc956ee77390ab0a364272034c0690385464633494789c4f464471355b5a3a248fe91f8b6aa9b753c4a6d523f84b22c6a868c1e721a122861b4923e817b044c05e401b80362282760c01b1d81569e00d95c8aa0f006ca835589803656ea873c01b21cd4dd600d9374a7e3006c9f8531b80364c6aa01c01b2805181e00d86069f5f006c7d74e73803639ca491c01b12453a3e00d8e8e8cd7006c335466d803619b2228c01b08a11ebe00d87ae898f006c263405f8036017a9e4c01b279104de00d8136830f006c0c34e2f803638ba707c01b1c1d557600d95b49bdf006c6f7536f80364dbaaa4c01b2bc540f600d903ca47f006c91f4fbf80363efa16ec01b05b954d600d962aa9d7006cb2554df8036574aa4bc01b2c01524e00d95fc840b006c10251d78036475aa44c01b2bcd4be600d92f8a8fb006cad3544f8036570aa1bc01b2ab9508e00d95bea823006cac453ff803655229fec01b29bd3c5600d8f148fb3006c3ec53e7803650429bbc01b27cd261e00d898686ab006c1aa534780364d1a9b3c01b26cd451e00d9146a483006c92052f580364bd297bc01b25ed494e00d925281ef006c07b45838036160a01cc01b007143fe00d90fea6970ad439b52b598d2071432b809b0aba571a959c6b914e549262488a6aa4634ef48d4c251233b253ca1189b89e5b323c63488ab1e5a320a8b8cc8f185e44fea028b1a9e771d8c9e74f33868649220d2c1a50c213cb62b590da9e53191c23f919c9e270b1436d4ea5aa6a4772185c6f5016a0c2a744c09b0379381e1f78a709bff04542cf4df98cc61d7c3958723252d27d600d8613033a183437192310b4a164478984c705c21b724f2c01b0c26067c30686e3080a3a3c36e92f50b222706053853293430b6ca3e9582817f02fc4f280570b2d25260898370916722cc2028612916f156493048b38dce4ac436e866925bd22be306936b0eaa4ac4b4a8610915731ccaaf8c88913f006ca83860c91372ab412c8aca8d4b006c352488f8f8a2142444d3ff18e51dce19d85d187d6117a077c2c505e501ae374879280d358140e2401b8ee6006c1f6877312ae006e035806908fe1dcc00d835d01de222444785d128f622aa2e8c6c51d1101be1f085d080d7006c15a806a80d303bc744801b0ee60dac19d806f00d2141c2ae871f1165174615a83a28b970f841d145718642524a075c46b0b9501ae3b9806f00d6265489f40dd87c601b63d4822108c5006e00d80dd00da03ac3b987a9043617f4b4584648037006c036c8b70ee60fac95a91a880371dcc036806900360944161889b07aa25243c1401ba29e006a077d6190ee5006e06e85710aba1dcc037806d00d203bc44d83eb0572006c3658f3b1bfe3cb47948f33020a0c4c4828717116503be035934b1e7622ba06ec5710ee60f8406e87a91bf2119a06ec57101de037444f85d10d964bbc2d045d18ee603bc06e85a30ba245c244fce070ee615c42ae80ef01ba227c95989c10b4626842f9937703e2191244fce070aba227ca4b863c913f381c3b9806b00d217d49fe889f0c2e59040f8864092931dac3b486bb129115c6881857093d7429c81a868b217115c62b8806f00d250dc28389eb0d763a944fa54378d8a15c295ac06d00d20b0c36286bb04a227ac48389f4a5671b1435d89eb13ea1dcc1f0806d00d20b0c12889068ae3453c2b851bb8dda4d722b8c57111371dcc1f594ea8ae301ac034817d00de01b4034889b058615c418251618f5246ea822c6170bf915b62b691888407186c82241ff8dd21b6a061c203018607fa885c75f1c131b943c9499b8f4a1e124cbc18325d125be8c787c111c9258e29e84c2926f0ae49d3477380361dcc4b78997126e258a4b7c7730d9a1aec49b89f492c71ae435d89a0926f1dcc49b806f00d64ff4a448617221524de4b7806d00d64ff430b915b0826513c20b89491c12258a3b9c283126e1dcc45b49378d9a1dcca754893882a57cc87c47738ee6)))) (q (q (ReplayFast.packedGroup 6 0x1b8c26393268b97172c13785cb04161ea41f0973100de2444233820f1c9a0e7c3ac8753070a17b41f0891904ee4ffc73dc4d30d9d38fe4d895b484170f3410548b18dce5144352488995d6332460e88d917c505068f88f1f0281082e164820b07c2172c13a839f0eae513cafe826f0d271a8c958420b879a082a265cf7921220e9c819420b87c2255c265416782ce082cb2044cb89963cec71f44cb91123cec1f088b106ae57f43bc835d0ec60ad434984cb073a1d64b4b86e091633cec45895fd0b360f8435984b52e3522c61f09727251a1de445896ec91133cec4448e3f9cfa1b3a444c2c911123cec2cd83e12bfa0e8c1cf8e7d04ea12d406e944f09a644c2444cf3b07c239f436783a304ea0b2444482a5073e1d5c3a995dd0b5e22c43b195e11c7e10449314e3fa89e0e14a128e3e8cd71de433586aa9c9f1b8c39b4e4dac5a05ba6fecdfd1d0239fc73d8519245139267278e4909d613b483d4e499c9a139c7244e4fa0fa393ab9ed0cb09d242fab9dc6630dca181a732d73b1cca137c27490c4ae7742f473084e3217556d63349027a04e56d401c57399f6639d2abdd57b14395a0e01a84ba9c7f1d4ca2584d31c7e5a0ab99c17b20051996a198664a92302ac2d14f2d8b363cb2a45cc8f18d215ac6414a6b94ea29ac2b58a6e9ccb398c26d8e64a3b3502c36f878f23b2104254cc69b058529fea45949094f729fc54c856914f55cb6b968e38ae6347c40a0571ba262037253fc5670ade29faa4dd49b2e355cbe3748ffa9d4f1e8c35c8ea6ab0b43cc64f8cbb2b0a3362a48d0a72922396ab96d02f09c640ca93fc33105c9421636e85ef0dbe19bc121472d8e5a193493f507da0fa42128c1c0fd23050bb67ff8ecf05da408a909c105069e484c039572b81c203c41135471807e00f400751ab82060802753cea708c13a2e3d48e8aa26346aca3891311cb1199624f8664a917522c72c84e11ca9522e272948aae5308cc12e8ac8ae4f1d5c1cf571bae36427ab92c567193d51c6a3884db1ca5134626887792dda0e7ab91c56909163c32b8dce5b09be429aa34c48f22fd4a963be816928d13ce69b787bfa8463ce2238c06708e21efa5e0d293254a479a55acb9f156a2e545e081852bd14f8e23f85248adb4f8c5e24487890e15b297dc6ef0132025497d83088ccb19941cf570d8de2128429756d1858a57c2b65c4d32aed389e713894e941b283454456c18ea65bb2b48c7532dda1334a27550586c21bbca82566ba1ee0b0a70bce17268d4fc69f885d4aa0b0c1c18690f72cd54c3e07a930e809303ec02446658eb25c32330c6610cc953ae08695048d2f03ec34b52ed82164bb224ed43309393af63d196c087b3023c75e42b787b20ada09ec06502794f5629d96d0850b02ac142481b80ca206a94cc06127a921e608288788997155c265412f825e4a6280ec317203938be04a8e2ea61f03a4a75404980924c3ab2dc1d52cb551ce24594729467138c5194af980862be2686c1cf1a19208e1ea8822a48b0424b8d40c7839e031a7f9c31f248937be7f98dee9ba31ba46e84905820a5a42190c32112094bb629e92ecab83047cb655477a8ee5702707cff31c1d0b767f982dc8907120c32e8676ab8b15a487d5477ab8a51dc2fc8b20ae4329742fb8a5aa87b1bbc7ce435f8dea02b41af4a35946a50f2a25c7790eae512ca27571f89a657fa4a1d367037d0a264a1828894f3123c2468a78895712ac2ea571da86e1952b8ac5f71511573607395cca897134c355466da89616dc336571384ea0e8ab88c0ab03895c3e26996ecae1b4704a27570b87ca537a255c4ab28f9279e17f89e6a83709d4a0d558fab1e1d6aa7ec22129f9298e1ae90e2947f28fc20e8a62ae130c4ca33527783ce49dab83c19105c203dab81c60329515bfe0ce96fd0c221d64af556fd833a184a4c6cbd90bea2f1a24ec98d073e12ac24e944eadf30e8c13a94deaddb1d641c29576adcf07bc0f585e8ad5b5ab4183567782220c2234ec2770d3956fe3b095beabc316bc30686132cee18bcaf056e187ca5772b6fc5f7150d41760568532a0a3015c0e24205840a07127ecd05d1fb24142b0ec5bb2c395b163799116ad775b7c54456b984f209ac01c56b781c203d42d056b389425862b58c75f0cc656a25a7cb4f082e2d62b0ec77d2c395abe0f3929cad5b4a1418446658cca4ceab55c5910b0203dab54c0e301e608aab51c36113ad5a7e1b082db1dd95a66213954ead17007c05d56838b5e17c2b3ec20708c5093612686dcacef1d842d8875aace710c421980f6895f174c87f84af0bad38162978e050a6559c62c280f688b7116c17b566f83de03da228c3db08a141fe1c3842720fe4b8ab2bc49b0a5d592e11183d506d2117ab21c42708c558ae21383d525a95866a119588ac1b0d0c8fc56058b1a3d8258cd2e5163157f61f095dcab6b16e43364e8b84463a2a96cc3eb1245438e1f58910930f0fac4c3501f89a6438a4cbc6692519037606e9103176a300c4cb95b51906108c80f92d8ab6b453c5678c7322a240845b551518ec61fd24cbc0dd06ce440c5da8c0308461dbc4cb8c832b6a52648a855b599123cec5b595b50f4e1bbc1b287932bfa580649a894eabfb31cc644955f096a36d41f58a769e771e9c79d55e78846407aaf2d2e51635265e88180dd06ce0db453b4367a206) (q (ReplayFast.packedGroup 6 0x3d48e2407f805a199403f821104cb00dc23042118d6e171203fc21100fe3802108c211099a01fc10884d308f639d436c86cf0f1e4e6a12fc25f000e0992108c07f0cde1b643c7939b00fe19bc36c86e928720dbc01b95df005a39d417280e1004602ec10882c9006a01a42de847d093a1364018866b08fe1804b5b85030586094423a867d0ada12f223ac25108e908463678023006a00c4335407f805a01fc10894332df211cc3904211805a0844332d4332df1084603f803708f6084490a8e7b0b8b09bc91d86cb2a09084603f802d042211ec01185570592134c1ce87111eb603c43c786e91e9e02ec11681c4842301fc239821108ef09dc2cb421180fe1a6426686ce80ff01fc10884768937173c2e285c888ef01fc01686d10d861c84b89866508ee1b3425d4477806e11dc24d907d04de3d846b2894e8e431b9cb10932f2df21a4e33786928da30b2403f869d8ec61eac94b42118dda1c8ca22407f80fe1b3403f86c30422453425a421180fe1ae4108439d81c2038c388421184220e7a121c6a50dae1b44073824284231d643ab839c80ff01fc3b1872080ff00b403f97130d3a0e7c3ac85d324760b243ab87530746094415a82bb02fa0604b3085e7118e084430b855923aa5be405d85a10c0211f423f84b509b21aec23a8f8522b612f633e887088eb10dc6fe89891dba51c4863889721910e7623e88ed2df101fe46f839d00fd11863378e7a873b0b248a786cb0e4a1b0425a8957074501fe3c086bb08c201fc28182bb073a1d643ab847d11da537a230c7810d8a0b248a784d90dee236423f8ebf2e2612f423a84ff08d2118415a82a50fba3e14abb87658eca1e623eec251086e262486390c92196399c83c903f0626041c04985432c7e1f745198849038e001c8ba888712360a1a46cc5070aa623623c0c2c9229e3adc2cd878128260b2421b827512b9237eb6088de92af255c1b382bb06092366b5b86bb0e212226392859a8f0310dc753421fadd65ba47d841418102087c0bf402d82825b840164767896a39f20a3ce6b218213a4867402d828e00b213ad1032b3509a67d9907b196900b60169151028200b413a8f2d2e2623ec1d1970b04d219bc83e4275a72e00b448c8767059209d45cc878110e3307466f8c5b2b1a33723c0cf1d17be3f3c5f047678d720b243b386bb06cd1d9e0a0971304ea3cb41d182690ece1e044f78e0d136d1d9e1648b990ece21c433487630bee27bc5f190270eb21d4c87948718f0e22223b3cc0915a6328446c8bc484eb09d40a097131e5a0b245f686cd0746094413487670f02025c74988ec8f034514b8547678cfa19e448387390e8238b43c088710b8612443b3893b1c5a3c745de47678ece38b43b88bbe97db00b448c8beca10b566c2fb8ab497db1b3c13ac6bb04e92ad65f68417083a2e5213acf2d0d720b241b383a304ea0e7c3ac83851c6909d612881412e2609d433c8741073e1d648428753156942162fb955f0cf92ad61649085156a43ce3b7879b0f32185c37b85e71f1e134cb855085ab3617dc438cf1d156909d63c38fb30cf900b643881410d721b247a787750f1e42141d1826904ea537c04c802d01ce090c47650858ec619bc2dc926290e321c41d182692e4e41f2438c3a31e5a0504842808704ee09d413482510592440c43890f30d7622248b9c67d120e38b22b6cf1d0ad943ce01a803121e521c6a6f88712c29451601a90f3aa0e38d2842d103210a0e8c13a827704a243cc1348e7aa10b0b24881959b074609dc1b38f2d086e421425a859b2b0a432c85e8fb31f6143ce32c866f0cf227bca6f508584ea09a4373907d0cde5144a6f507d8dce4ac493f86d8a0f7122c2478c9a9f6712342478c949e7743cca4544d18dca498a0a0d5dd02821b340a086cb059205040ae84d122062a947e78aa2910f45cc0b74141abba0502351d103185e10745da414182820b2407280db044a10dc4434141828e1a8c1cf875302821e2e3d0878a9e5b582c1cf495da196399c27190c68d470b2411486a323e25734443c095012e05744ae88869e3f1d4cb874e7f8eb21d4c1c29579289d1a8e0a38e7e87c35cf473343818702513c35183e09d4f2e4c8494e7f82820e7c73f87530f1e1e2a740c4d71f6603d41264141874609d40a0826929be19bcaee8e7a9cff1d8c1cf87590ea61d5c1c092629cfb440c7964141874609dc13a82690d9e1d8c0a0944f2b6905062dc81410d9d39ee37191c70db1262633e8b988b97399c26f90c688c35b041ce43e18eae4ac217cce37256e00e2164d5fd07c20dfc79d83e1073e1d4c3ac83a3028e2624a0d82c92e1600dc0379391099a179c10e82b505f211848a292f528710be6037878f0d7609bc4c4941b05925c2c1f085cb006a00dc17c90849c9b0b9436f498987c201bc1e683a3073e0b2413a969092af0aec283472d91da5622121c66f0dba090c38845cb8cde1b6436f833123b109ee2488cba80df0f84a09806e84174c742f6406f879a0f8403785cb041609ec1d145cb8f4e2622105c2c900de48ec03783e12df209bc46f835d006e00d42dc8753041501be73e806e828300d43bc96ca80df3cec1f0839f00de5b741c287530eb25cc41f096f912ae0502105cea7058655dc34f86ce828339ecabb406f879a0f84105806f12221ea4233820f0446172c0a087630e5a) (ReplayFast.packedGroup 6 0x2ef637392b120fa1b6416f8553173a1c42535cbbd1bb9119e1f584668eff1dfca4b438fa9e205bc1c7840a94a3294453584389ccb06148044e4986e609446e84e2fa56e1b9c2db933524be18340f48e2f0a6602b4aa484c7269d38be3738729269e5aaa70cc0b30975383616d8a348eff0b8c16e476b8efe1e0c3b5878700ba1aec5d64dffa56e0cb26fec6f5252e1d2c3a4860d0c261cac0f48709098e5aac82e470787d6021c1ae83070d7659aa196d58313421d54457422385b603b43878a34830f3b547e2832d1d561c1c1118186849f0e341274dd1a6b64da44eb4dbf8cd255726b2c413293129f632d8ec894f329f4543848b14e1140e53c850293cf0f544f34d43810e046c2cf424f8ce2093a69ccde72e7532be01a961c97e31b945f84ca18cde4ac2102d433040904f6025813c9813042c88d49e588da4f52459c939113d22be4f288b3115d2fc607a94f297db038ca014bdf822638ba5dec4df1ba52e8e34a8095015e560c3ab86a5032a4e1246fc2db1ba2237c00f93af2b061d5c8ef9384972f1be449e48d38f4e4f3a041c595010653ba3dfc8d30b6255720b5c77d02d616eca8a44b3970624f2251cde70b2e198c25984a30f7d289e149824e940b289c5024b65870e4ea256cc3d708cf084c2334ad387ae084c9d94a7bac2e0602034c01f00d129aeb45960894a3086c0df4a33a04e00e43ac84d30be119860b4866092230f5c48849e7844226de0b4817a931b081c57249898dca1d7c88b495d85c651f2238c54908e1255e2b494e516c924de3d48e190cae53d411184c6834b1cacac18f5b0ab203cc0d248fb9a724c12476c31508864c5246fcdd100b21a5246cc7792079231e3958f5b073a154c45248b98466097401548ab8d3239d2443c6f71ce921c63c981c5042a1eaa3eec6e91c7d1e0688090750bd51da64da94fa8ecf015c4f3405d80ba1e1a390c59b21611b463aa86d88d57334c57581f718b51a8e090859c879f32bc2488c98805b00b41e7837e8d3b50dc299466b867647fa332c0db011101fe03f8aa48b8b2c4459c456d84d222aa24ec293052a393213dc27b193d11d63aa866f097217521fccb29192a027456c43e794f629aa1f2c0410e4d0d9e26386da825f04bca5742c9850209de32d868e82bb15647ad412f8eaa587a02ec7830ed21dac4c6402d80ba1b04016915100b900b6164802d07ca11d402e812f1b7e0b140ae827706ce43e451e436788ea00b41f28a5084ef2fc4af88ba282bb00b41f3847502ba01740978dbf058a0b241f2827714b243e45224277975257c45fb415d805a0f9c16484750f0e17e413b8366825f00b4164847507ca057409741f9972e5b8a097c02d07ce01741f2849d005a0f9c2e282c908ea01741f286b7025e306c5ee8c5519a6335c2b68b38825f0fe45228a5906fa1dbc2238799088a07e40fa966d062e22e445a87df075e04bc95f43f997522fdc3b7949907f231322e2c02d07ce01741f28787093b453c3658eb688ef16dc6a1429784a2126a13bc6cb00bb00b41f383e500ba440c5524147858a565a02ec2c9005a0f9c0a3910300ba1b14359847707ca09dcacd86630dca0a2424e82971cea3d6c07985592b611276a02945884ef566c7e78c5e84df4cd47ad414780ba09dc9d3405d88ea0174164802d07ce051c1379103093a566c3748fcf18c22fa492a8c20893b1ba462f8be724aa307a0a3c02d07ce11d402e82c92206566c0a3849d1f9e2cfc6308be9184215b64498906893b317c6708be72ac22cf223ac93700590f8604e82f280bb1aec01683e700ba1b3a144d2ad0db1017601682c108ea0a24137802d00ba0af44a78383a29e12d2144c05d005a0ae49d383a1229e12d41c1875720f90176164802d07ce017413793a706ce10dc23a82e727e21a1c1c982bd055a253c881959b04d2398480a903b20e63cfc119831305110e0662d83431675051e59d85c50ad90176334847527e200b41f283e705920af415c82ad07421d4c0a3805d0e1a153c355405d874250cc02e83812786496c0e2405d80ba02c46ff4147a74e10dc24e814702ba39920a3d3a7074250cc24e8699289601740588437028e566c13483e1217a13b473041479c9210dc0a390850f0d051e1f081472e2a5c84abd871521f51276881849c8b8b316c20e8be28adb337ca028c5a897b02cc01c4475805a0ab415c82bd0ada0b241f383e5229e4e9c1b3843702ba171425a84bd0d323e3c1d084750b971ba499e4475896a4e9c1b3815d086e11d4a2590bf1cc201742768e43217917169d383a10eae1d4c3ac836702ba10dc3b186e711f6171418680b3289e39fc70086990979171637392628b7b2a842478a8a8adb00b41f382c90d3a00b41f383e50b36453c75b84b50ece1e1cac2826921b509961328e808a0729b49248a70899b015404442438ce2090a25ec4cd097a172a266d0bb1cc2139485f44bd89d61374731447584d229e4b6f878684871a9412180990db90e8e49c95070c1d0e16a7d84bd00d100b6aee802d073d01fe37c8aa2805b00b423a875711da5be4011807f264a0e8c137838500d20e04a7d84bd8176037c21c449d8d4645c223ad5dd073e01fc992807f005a57cc23a8f1f1f1e5be223ac7590ef201fc016869908ea188c2f34475abe60e143ac87792aed01feaee807e88c306642de86128423))) (q (ReplayFast.packedGroup 6 0xb413f428b92a60a2c5f4921517ce170c58083911bf22f8c32d85db0f5e19ec5e5847f0b6227d21c8c5c305162fa41c885e317961ebc5f191c725ba1bac01985b71c691ebe2e18b0105162fa490a8be70cb6176c33d847f091e4c8c2d245e38b862c041458be9242a2f9c9d7847f095a2f8c32d85db0cf5170e1458be9264a254c717439183520a2c5f4921517ce1b045f1865b24fe2c0401685db16920e445e585b128c50e469928bdd116e2e6c1bb828b17d248545f386c117c6196c3b685db127619ec2d3847f0b8651fa145c28b0f5e2c045f185db0bc60e4423f85b70cf6183439c938c8f5f178c14587130f5e2ae4463cf951ec10e46389828b0f5e2ae4992932f116e58d405580b10b4a254c2db95991d2619a45de428b8e261b9c33184a707220a2c342932f20f23c7c5f8439187222ea44638ab9240e3ad678f88b6918f0e445d484ad094e2ed49928bdd175a3ea21c8c4ad179611fc25392dd0cc61d7c389806f16920e4455c932502922eb42e7439180de1b9c88b88b70b6e184c7348779032e1d6ca1683908f5f2fa45f181a90b6e184c30692ad0c2e11fc4638f0f058a478c5f38669004e1de43d782db05c6101ca6b8b01251a1d8c2ed8bcb1692597c75a47af8c26060c4a98b9b1c6e38d41ff801f0f5e2d22463d2b10cd2231a956c6130c1a07a430b86e712a653b42d29635022a03dc99b88c7a8be2f9a0d2c6e7034a231a941d3850eae560a0a3c741028e3a5a93fcab9016a00b41b08b49129e389412891d11735481e5cd92070c2e4bf42db92738306184a903c02d1692481c9494f1f8dce55d49b596ff0e961d5488c8f1e97e34b745f8940aa4ab06643c9874d081d129e25386630d7e1ac43788f5b1d4e39d27fcc6f11ff1176e12c85daa433096498345e38dee1be40138be68bb700b45a442418bb6178c1205079851622dc9979078a02b0a942cb4fd58a76145c90c4c3588064f5a5ddc04300ea48dc0818fd494c32eec20e8c34947b28f420e8a60a00b007cb414e03874a400c15f82bb1dd241bc80983131c053eae0e281c303ba59d27aec5530e2109ce139923e8e433b0c3904e7f86ba09cc4a74e0384ba52826a3d6e514390c667018e7e8473019411c42d785ae537211cc23906323c9a4c6cd47154919fe3af84a1096219fcb0c45f1acee5ab2147d27f24a90a2637986b30efa3eac93f86c5131a05a49c08663051e0a2402c84b70b7205742f8498da4fe0d7413986c31f561bcc359875f0b363b0c91f8293052a3d744c69005015e475c657901526de0eecac44f5d8d8649cc75b92ff1eb949fe7d5875f01664a0c419927ea5073eac05982730d8a1bcc3af923f052649fe33196b3051d49ce13984a29d031e8c740525b8ef64a0a92acfab1d164d1414752499f2203da8e2c663238a165a91dcc8d167a3384ae28c9c94a31ddc3c540bf8d82294448c86b3229e279c97f8ded017e45f65678aed15de2e5c56840bfa2fa02fc007517d943a02745404ded8ebe1bc488b4a518f52086c8b0917d09a6590c1ab88a11bda18a452894371241174611087a90f2e1e6430b84130caa17442ae9434a45311fc1288596a3ff5aac29946eb8dae1baa8f8d3a31ce93ece7d99374a3bf22dc14551d98d2600e4b5c91d58962165a8e3c6630e554716a7c8e4ca2e3128425894229e631ba40ae88b29e5732e40a48aec9e232ca40a48aaa9d6314d42cd43f7812a007404c802f012e5a74487827f1d623cac788927307ee114c7984367870e0d843778e2526b64e1416d80a908662b941b35151870e4e148a6d58315cb19bc0ca86a5263602bc34a42658d6e1b2cb4c86e304ca0dac57287a92c96117c26390f90e6e0a5432495a0a28b06145c0511f8dce4ac424e940b05850ade1c38427056d446ea2f8a54a20f11fc55450f98dc6131c12642678712099a879d50d0ba9439e5ce95429bdb1ea46f650db8dce038c2bf88a49bdb45842698ded1141134e217967c88fb19a4269847c9d271b9c7498613032e090a23ec49f08f9433e8e0947ca183084ca9c50858ade5322717ce2f1bf941ee1c3935aa0f358d476494910b4941ce02b82489e7719bc99d4ec39e763364b928c8e84cf099c9ed4aa995523c3c59e4e698dce05743064aa9a8f62aa26f6c5b71bd90a6e0b48ec321ce0a6c7344833871220ca82ec6f72679289e1c38a26a07f2e749f2503d86e2447cb66503b8e5e14ca813c099012a0c2280ac77d195e54542dc803880d302bc0344ae5841e2b92315c29902d2568cafd91070c564c442284ffb803a00c425d962086b30c7c1ac4ff5ac3e37b407b4fed8eb256227e2c6e7291a3ecc3bf4f478dce595a73dc7a51ffa085478486e727263afca9c81c50e9a1d2473d80ab1e8d3ece373849f0a5d3ec633893e49f0b015425d4f4daa7212ea7a3d5eb098d3cf60588ff49e5b02c47f64f1f8dce14cc36c92b10156006a230c4610d253b763aa95af0d4905760ae86d89dab389415a8694916f55d43aa88b68b17162c8af4e7d816a39f40e24ec98dce03d4753824c9d7f06540df4ea78dce154c2974e938dce09ba73fcf431e7a3d247a38f4d1cfe1c544f24e8186ba119a73fc10d020a396273ec217040e1bd405a835d1ff63bb416a80f7265e3d842be95351c02503a73dce0127ca0b8c01c4e6b8dce475436c48b78e564dac0cc96ff116d) (q (ReplayFast.packedGroup 6 0x41c7f3424da2062fa20d1c09701d2451c2d0416b82d61b046f3803107aa00b4881828882d71b1413296b103460f546f3802d04ca1b0435996b10d86198c01880bd004200dc13583890cce0a4c79c9739049a0b7c75b8077206a380c88f816b017d0996372866307aa02f441088331c99068e05e8de723b21b14361803107aa1b0412696b90d66068a126c4a322063adc39041a38dca198c3af877d07aa02f42dc951103460eec13984d08347008c3af8de7195e1df41ea824d006e068cad383c108e64052126c039284655ba0d1c42d0dca198c1ea80bd006e544472683b704e5061e09486032cb505ae0c3836923ae02f4018816b08720d741ea86a503463c2c3a587590e5a0a4c1e49187037d068e7358384830f0d741ea842f09a605b43c782b6817f440c97f403187aa02f40d1842d085e00c448c818706d60da48c388a10c52093405f86cf0b06194205fc031005a061c1ea835d0d8a440c05f41878062068c21683d5017a45848a781870cc61b94362828f0dbe37b4a0591c4849b1df4132418780621df40d1842f085a093407b818704cb19a414c90e6830f0f543d481a3085a10bc0188187049a03dc48c8f910d9d09361ea8e8a830f00c40d1842f085a0f5412681871d1659c2126c3d5006202f40d1842f085a3a2c87c403193ce068c01680bd003a00c47638de704ca4e2412686c90d963c24a5784b922061d542ea88e912d6228c1fb424d817a068c7638de7003a00b44f38265013200bc21683d504fe0934373910306b63e3c370875506321b342e9969d095227ba18cc0990dc200746f380e901b600c433284b90b3e11d4451831886b703a41ea87110d76199454c424d81d20264979824c84cb025404b83d5005a0d748c388ff11ba230445f82592206241c47486b911c1083e09b85590ca9068e132820f03450ade1ea80bd237e583c24e426587aa05a4110882302fd083e016802f07aa1ea49ab8de7003a09fc48c8363229e228c79791032d39068e3be83d512321ea49ab964b017a09940d187590e9a1d5c1c492630dca104423183572bbe083c3709249173a1b3a0d1c3d50f524d5c132877d1232592c05e939d078605b414c829506de4b7492486ce817b109c1ea80bd06c61df4992907e817b02f40d186e725c60f54b15969913b20b8421382b716d2117c10b81bb1d8214cc7ae857d1cea1b3a0d1c1a3084e0f5458c845e83474b8c05e81a303520f54b15969913b20b841068427056e085c0dd94d11d82440c220899d05560a9476c82af06b642444228ee686b73b0c22684d9099e0d6c7658ee51dc6003c6fb804b112d0d6e55482ef008e0d6a554d00f201a426c797499d9eba444c2a782ab0822421c36c4845a022468c836435b9c8e41a444b906a817b440c21383d5017a117c97181dd070e5a64b15835b073a53fc113435b856e08341c395ef07aa109c05e845f08220d6c7099699005a58ac4ec82e11cea1b645d98617248231e4770847f15522674a2f8cdc86b70f541c395ef2c565a644ec82e1041a0d6c36c8bb3248214cc0888ae686b73d741ce8ae6817b0adcb4c83d52c5608349718427108a440c1ad80bd185a41d415591be817b42bc05e8eeb18f2534c28c90b309fe166a63ccc9d28be327a1adc3872bde0f5497184272bd60d6c99a88a095cf1b9c4524845870e4b8c2138ae729fe2112616c3d52c565a645d981a498033c4457b4ae78c2e0da419d83d5070e58acb4c89d905c20b141068427056e118c3c7878d17661b6437b8f5d114a02f48818ae7167e113438e4ae7805a2b9c8518c01013a2acc8be89470d8a2baa600c61b1e6a325a573cae707c232625d9c7550e9e183483f4b6987aa2c6615594d094eb085c07b499d9722337ca3d8b3e87df0fbc8818c8e87df29d44ce8bb307de30b47a78c79288d267658c899d07be0fbc9cd8451191631e48aa4b198d86321c6008bb3083a30b40378b69163230045d9841d1c7930062098c81180229d41c383df270d320620b9157185931e630b87a11902186c9998c789c7b104c75e8c2c9c3b50246464bf187ba4b525ded40513e327c41784bad9682096457d4665803a19924a9cc2f082e300a3d7c2db23e509f6b088b5284db09f413680388ed3049c71e473180ce024c2a191b28e0b0c4ca5046eb8f1e14da2f1c5ed0bd216dc89d45c39cae39743018e1c89533c5c8b941e18dda162435f83910952015c29b40538d961b0411f805313ee178a029c5c300a61b8c364825103c21c94391870526ba1b0425a839105760ae40118e150dd50786360839100ae016c2e180530dc61b2412886c10d6e0aec15282b90722008c39884d725461b64993875503c207142ea81f12b2a1ebc80d8c271d522eb2398c6c105720aec35b85c300a61b2412887310bae1bae01691310f5e1baa398c6e30e621b643a493ce8b871b8c360839100b6015c29a405380a61bb42c68f3d0b85014e360839100ae014c0e24571a05639448468edf0ae2425a029c7690132086410484c700a51da611f89f70ed1014e0298649041208643d286290fb2393a2c2c5d92269014e1c8805300b6008c3d286c901321b8c35b82a505724d2c951858526ce0b84a4d95a101b91ebe01687af16c25894a3647af8f0e31cc2b6849b19111bae75b87870ada322458d8c8d24322daa2f1c9b50721170e3608391847e) (ReplayFast.packedGroup 6 0x497436e87550eae1d243a782d50c260b7c9e483268387070c162919a8713066416d838889531d243954427aa0e56bc01c43c9832e16fc30943bf9fae2e4216fcf6124a6183214bc9b9052e1b043af92971cfe3e8214bc75f252e02d4379864d1de109e60fb844b0cd64122137c2df229e0a5c795826f15da0c6465c426f852e2bb48a78cb904f209bc1e48c1f19ba109c0168b8f1e563e2423f848f1c5a32342c383bf013606e40db81f1030658c4328449d83064b2a213ccd704de317c14b8aed03ee09e41e48c1f22963aa4209842684f30a5c5768b3d04f232e40168b8f1e564cb466e83199f1248a47db427984de317c59e82790686338418c802d171e55c41b1c3950e82555213cc02d171e2cf41378c5f052e2bb413c8cdd2ae24d0213cc363193a27e437884ad29ce127413c8fbe893b0d8c7378c9c86c700b459e826f18be0a5c57685151ede55c466e86c50d8248ea1a0c2c527f10a5e1e48c1f06c609bc62f829719c22cf41a1834119ba00b45c79571128e11141ddc2c5082653321c4d63111f90d8e1e48c1f13f2560c572928286830a5c67083c9183e560459e826f18be1d7c1a08cd70f564a5ca818c9c852f0b7c14b8389167a1afca8f8cdc852f0a5c1b143898792307c4fc96a306ce09449de8be6852f1b0466e8c8d0682335c1e48c1f0be6123c0168389052e5a8a1c4d57109350d0616f849d0f4a33841e48c1f0712104c1378c5f083a2f9c1c384090816060c210841f0776332c25486050c121e5430f834119ba5604a558b3c893b0e241dd8ccb093a12a62d48362893b09bc62f83c9183e104c20e8be7070e102c0c184090842107c30286090c3e0d048858cdc868309bc62f82c507260f2460f89f307d20b6c59e9571128e26641ca839b068201143a0837906f64624236867a8777104c1e48c1f04de317c78d841d17cd0e261378c5f0726127464e84a919ba111c0f8838919c20eecab883950e8219ec246938f19190e261378c5f093a12a466e84450676501459e838904de317ca0286e916790e261e48c1f07120b6c4eb8e972ac512a61378c5f0792307c4cd8ce1280a560459e449d84de317c24e8ce1280a2cf4251c44703e226e224ec3c9183e1e94a9e858d1cf65b3a23ac78f01524cfcac3442fa3a2094422292c506760b14b3443c985be09bc62f8417079210b6aea81f11d4910468fc833b2c010eee1378c5f0776104c208841d084f41ec5f34411877609bcadb43bb8f4a1bbc38982e7287a32e420883bb06c2307c39b855d0b261634646802d193a2e3c24590eb1a7a3ef466e84b523a2375c6d3825b062e39b429244118dee31c4392916687ef530433b43c995da09bc5e08c5e87770d843778f9d0f4a1cdc2ae85930b1a32e46468c9d0916149404d8e2486af0b4c18443218eae1b7a137c357183e09bc190958119b90c861ab8c1f04de1ba416d8321297e1b7a1bec19f1d1d0d6e3b784230f321bdcb68897486af2a8c1ab8ccb04de0d6c5f395e714c6335a1abc35719720d6c70f8be686af0b7c1ab835b17ce4784551818323dd0d5e2e0835b17ce0df41378f2b07320d5caf8426f87920fdc1379483193909be1fb83190776335c1378567082109be137848d0823323436583f684df2cf41378f0d15d90fde13783bb19ae0f2467083f7193a15ac59e8aed193a0274478852487ef0f241fb8cdd005a441c2eb43f7a7420f2616f826f1e560d6c7668be6877727e44c38aa2871311fc2eb8e2c84df09bc96c8aa284df335c1ad8be7071233743728663154655643b783b704de332a1dbc61b17061e5a1c4cb3d005a2e3c1ad92e517cd0e1637b8f132be10d6e1ad80bd183e2a8c1e88b8f23a255c40b58cdc86b702f460f835b15460f445c7837704260d740df96510306104c1fd4363a29e32e21adc35b017a307c01691e7171d0d6e0168b8f229e3caa1abc2c5064309441ae92a086331b0466e42df805a2e3a163c10325790ade30b854521d90a46710821520050a3e55c814917950a263e98545012603f477c87df03f6094c163950b05e109ae3e680a084cb1544b374247a99228ba00bc291048e28d2004c54b0d1600240158017000e350426241a381224c0a061c2bf0512030c1f5836b06ae0da410984d914fe15440d1836327ed030e10983eb06d20d5c1b580c324a615440d1836322461684043826b228d068e0f792f71d8e068a061c0c304ca084c1f582bf1c51030e13283eb01860afc72a82898c2a0a22061c26507d60da41b5828f018609ce15f8e5f0d160aac71c40c386d60da41f58273051e09940d484412d0e211c424880b22ea030c15b863b1cf10ade72c90b505520acc81992af20210a3e74689a90426118c3c789b1173a07a40df428984260fac2aa826b114109ce13283eb262d099610983eb03521104132920f0f8e202c13980c3051242ac31d90ac85130fac1098265241e1f1c4058441035209cc06181fb03921f0c3e787c110820a24b1f83eb0bc2429403881a927e618ec77d95d91f9109ce1f582131fca0fac109827304ca483c3e187cf03520a3c9f982b705be156445080951d890b7e10983eb1fd50ade0d483eb042609cc132920f0f861f3c14793f3056e3f8c7628555012a228215bc21307d60c841558fd0851f0fac1098fe6851301c4109964084e701c410983eb04d707b40bf42658206)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d6406d8055014617b423993fd284645a2051c1171fa2043c7678241009240cc2f0902f1e6e06c402293432061020e03d80851c72020c0518f6b077204d47be40a381063f441208005226e1f1c908400581063f440e580850482012481980f9240a21ec94f83a5000a3e9c9ef84410145020e042824101c6037c07093471d9e48b43e087ef01063dac94f8fa72946100c10b91a4810702141dc813526160874ab9407b8482038c07080db205601ec76780831fa2045c9f38e39204a0c5406a81d71ed61784817922d0f8221042ee40d59c7200f4046824101f2486a041d02b03e2035471c811908be40d406a8e39023240942218315039a01ec7678241009240cc31d808d230625fc4b68083113103560e6807b1d9e02340428241009240cc07c8061007a40d431d80a32ea21f043e387ef10de202c18d841921aa3d8c0af8fa703523dac203933080f70124819810f0226044471c90251fa2110c0e6807b2069028e31d922b2ea102161208049206603e481a85851c720f947678113022240947e8863b0f020354042975120561f1c22181cd2d1902161f28ecf014640b402c90350b0a38e40888fd1009240cc31d8113204a021412080f91b0a0354ba896890f961c4c38a885f207215d496f851528521a4206ac5851c7200fc79b40a3a06a161471c83e51d9e04447e88049206618ec0899025010a09043708bbb0f8e1f2c405885f014603548d58441088640ac718957287cb0f9481685851c7209040249033245a1f04426926920610f9630480db01c6021407086551fa24f9c81285851c7209041f294488f0314ec81846098092182481946558b0a38e401e8241009240ccba887c30f9e182432a4585821e045c7678fd10b0a1c860d88f368b0b043c767804920661614816851d206a045c7e8863b048203e478387d30fae202c42f857501aa3fc2385c5e11ed51616385902f010a038c6c2847309ee1612385c10f1d9e01248198609009240cc08b8fd1206a4bb442b86bf8f9e043c35f8ece8dc3043c71c902f048203e402180750f8201248198841248502160249033206e02142bdc63520690f9617382ef05d63ffc811805b0dc1021681b8085205e0f942bd8ece8cd719ac818457b809240cc29f82410af621648d785ddac7e40c22bdc241009240cc07c85dc87cb02148179031021e38e40249033206e09042bd83e5205915ee29f80432ad90f96818846f02223f440e78113204a019c02490330a7e090407c83e52046220c9fd43e580b240c40878049206615ec1f282fd0dc31a0c1c843e59c720f947ff457b88de0124819853f048251ba042d037010a15ec81846658f8a48b22bdc049206614fc120857b10b2215c3e287cf0cca4094089811d02323b3c7e88e39007a5d42332c241009240cc18b86651d9e14649168e390d7f045c32a8fd08ccb043c71c9039009240cc1c59237205915ee1208049206603e42ba85190a2e3b3c8168113204a0c5c35f4085809240cc81b853f010a3b3c0878113022240940518e391fa20124819824101f2018442c88550f8a031c001807481470904024903301f215eca758713014640e2042c049206640dc29f824101f202340428f6b00c607643324085809240cc81b853f048203e407180e101b602147e881172e6a38e4812803d00ea3e043e5851d10be40b4a7586bf871640e2335ce39007a0124819853f04821c2a042d037039e023402490330a7e090407c80850ccb21bc42a85dd8c1215d2042c1f1048201240308e39010a19444c94241809240cc0718d8509b240d427684e709c238e4816902f0232043c08b8473071640947678fd120721c5431d83170cd640dc12081cf226a19942ee80631ed519ae0249033206a13b471c84e1205e045c7e8863b021e3b3c07c85e11ed6199e0e5843f1e6d09060249033206a139c81684ed1c720154270902f08e6036ca1193fd022e3f4431d81190ca2090422f81f92055199602490330a7e023407c87bb0c131464818443f836246144de424181be038406d93fd284610fa024c11502363b3c71c8049260908fe1c8902283e713ac272902d02430e2c8174049809240e408f8fd10242073c0e690371d1a40aa090c7c710161f0c3e787c10ff6046c71c811f1fa204547678121204a03e40708f37036221f477c81fb0d2e3ffc17384432046502c11f902b07ea27dc9378fa681471a641ce4049a06a046c08a8ecf023e3f440f9902d1c7200f4275975101463e9c0d680492061028e3e187cf0f8207cc8168121204a0c5c08d8e3900c20454767803d011a047c7e880f90cca4914437902b03963dac09980a30a3640c2051c0a301420bac0d49417204507ce0909025062e046c71c8061022a3b3c01e808d023e3f4407c8d850c1240bc2a5903509ca5d443e087c30f92491443787cf106240ac0e781c9039640dc7d38f6b04823ffc8f582ef03e50906099811b023e036c7be877d077209049e4465586063cda304c4f301c611cc89c8121204a0c5c08d8e39022a3b3c01e808d023e3f4430485e11ed61954332c547206119560e580f92411182608d8e39023e3f4481a8121204a0c5c03081151d9e023407c80df206e18dc2a681cf257a52940d481ad0c021e047d345bf950a07dc501459388465b1c37b8fb51309134ea43927089a31ae465542df816a58d41e486f50e56) (ReplayFast.packedGroup 6 0x7cc81790390bc20c74ae78f6a813f040c79b803f206e07bc00283290aa24ddc81197510f861f3c1328ecf0362027c34b82ed056a4092132c7c322ee1f048e58f37007e07bc002855126ee408c04a928923ee4bd413292f705ce06a481c830f204a0b3416793c700264a9a194d035206e40c479b800520661b84085863b1d9e025497a9039065238e401f851d09da5d44b44902d0f821f2c38a80592396217c81283b9017650643b382e720463ffc11a82cc86530afc0f886e11d9e40dc819810b206a18ec3c08329205e019c0288005012a4bd481c9031012640943f1834c8653001404a92f5207207bc818855501ee0c3c194902529d61c5442e89e510ce40b4381847309ee4b9a3c0d03509b213848018691205d1c8676d924510511b8679b81b100911afe69e96168d0340d479b800502e2022402a902d0bae56e21c1ce39047f0afc812421d9e6e00fc2a79031280240ba069ce3901a63ffc00287130e66163439290252072041418b96bd0f9220c48cc834b1d9e0b9ca1740d38d0613fc1c18f371b0a145429485271d9e034c0d8864d1fa103ee0ed8f7081a703ec79b803f1f2d028625a92c328f901ee03984d91ffe0bbc81280491e6e011439982bf0b3638e428a80fb1f2d01ce7ff82ef204a012479b804500e613fc39982bf0b3638e428a821c80e73ffc177902501360bb4024800509fe1ccc19282e706e200b4b048e75113501260699025014238e4024807300b61a0c03d8eaf05ce0bac11f40d3856a01ca050c2bb00e701cc7ff8f37014204a47d38097024e3dac02490330202011400282bf0d0240940b882ef23d640d47e887d50c763dfc0ac883101a6073c815834b206e4bd439040739c723cdc8198101008a01cc3e187cf27e640c21f2d14f07c9028681a80492066040479b80452062146405087d10fae1fa442f814f0d7e38e437084e10be640bc89582bf07164094390c71520711b860248f37008a40cc81a90310a321afc71c80550b82026c9a1902f08e613dc96846bf89da0872024d033205a0124356c4e720690126819902d1e6e40d478387d10fd204042e392bb002a0122348c5e102f519ae2709034896f1fcc4de443f9ed60a260e58f37024e018c0d880fd008a024c00289bd087e1fc43f991370c661f3c8bb88090606053c0a685150a36170481680550a0212dcade8469206e0a243db4667937a3daa332d4211e6d1956084923c8c43001404c92f5206e3cdc7d785531fa239cc08481cf1f4e06ac30181fd2d0248922eec5dd109a1fbc03390251e6e00144378317062240e4811809925ea40dc818846f0c42195493a96471ed519563fd80052062026497a90371e6e19549a296951d9e3e9c3018fac8cab0014818809925ea40dc79b81a90caa3e9c09486030315195604c92f51242079c202929c8c4340c4304c5150a19177604990308107110c10080831009161628a8519096e0164767457b9e6e07b40f181e91ed63f447d381ab1c75147691b92171fa913ce02197508343136427b8e39020e0682261c4eb20691006272903487cb1acc94343b98a2a1e042ba42e589e6153c2cf91150d5a464a03dc07b2065090681c83172049087691680fb2619085e38987330e4a409481c83172331075618780f682b721043f784c3002a056a0d0c515206214ec96b4189ad421fc20afd2370a2e11b4a3087c282a73ffc71c8733204a048617788fa82331394237854328de48b206fd2c70b35035671092651561028e81a8067000a1a0415d902d1ffe11ac02685c72486210c40791770f6256cc12b8152810b5aec552407b9c7213b481a40498a3a3a62002c0d51d9e043c71c806102264094002903700f63f440e78049206618e4051853f010a090407c80df023a408c08c82e7242223b43e087c70f9640ac405885f186a08047798fa7067e49e208ec061039e14fc9fd87c52421046606a8ecf021e38e40308113204a001481b807b1fa2073c02490330c7214fc04287570ea61d6407c80e11b0a092c172962f08023e9c815808f08865a3a06acf37009240cc002903700f63f4431c853f048203e402281b10c1247d4050407b800a40dc04280e301be03849a3811d1d9e409479b80d50ffe046417382eb00f6408c7d381d504960b940d781290311046606a87d101be038407193471d9e045c71c8049206621d481840d581be038407193471d9e045c71c82410cc9028e00280850eb2180430780a3035201248198005206e14fc04280df0272528c0d0902b080e076c81180d51d9e043c08981111c7240947e8928b0c72110c40591aa81ab021405181a90272037c0d0840720460244a51902b0636001481b81db01aa38e408b87211fa103560249033000a40dc29f8241007a5cda051c0492066001481b857b01463f4408b80d51d9e00143359036814701248198005206e14fc07c80a281ab01248198005206e14fc07c81111fa2028e31c81cf0c4221b440681fc810740c4049924480f702143ab87530eb203846c282e705d6020a002c049206601ec81680a31c7248dc3e088410fde490c81785e1206a3dac002902b2df63cda051c049206603e4087811701463b3c7e8902f0bc240d47b5863b0ccd028e03d902d021e3b3c02490330a3a490c35f884280f70124819807b0a8214f40909038810758bc811407ba06a01ec04180850ea6)) (q (ReplayFast.packedGroup 6 0x3cdc818800b00e640b40498545039e01ec0d18e390b8e18dc23680051b0a34342fd886b09ba213c817850b0a9e145428d80a0818b40c400588691a190286964859f0d7e3b3a041c1290356180c95d94b1244901ee062807300f638e40418e39205a07c479b90350302171c27585d714d9020e79b8073205a013400584d900ea1f1c41b90350c6e4f8203dc07b1ed608fc002831506220c5c81590232072026493a407b81a240c4039902d08da3cdc026800b0a8a073c0498127137a4b343f8884f00f638e41448ecf0142020c81240a180a240c41598fff046a408c30494188107002c818831506220c5c81590232072188431b903480f744dc3e3866480e73cdc0418f6b137a44dc3e38073284238e2039c0831ed63cdc4de87f3101201ec05080c51c7618cc03984d9206200141448ecf0a524a242cd859d06c2154c12040a18016020c7b58f37024e40c42a281cf01261ed422c81030705020e03d80831c7202847d3809703ca40d408180612062002c2a281cf0126001431b821d03aa0b1a050ce391e6e40c4b81800a810701ec818800b0a8a3cdc81a86370106061c7d3408380aa01cc26c8097010640bc2399115229e382a041c00b206a18dc03d90310a8a073c049800500ce0afc812810901064af4815831724ea40e2039d03500f6002c0e78f370c6e027c71c8073059a07f2039c8070f9e01cc6c285291e6e002c0e7807b0c6e027c71c850125120b9c402910f2062151415f92c7204a350c2cd810911da153c81585dd205d01ce0f88f370016073c03d8637013e38e4887817b1d9e0c0c28a80a1037a025c0f282bb1e6e3be403d8fff00e621f409b90248143140402a88cf01421b0c8818ace813f00fcba891c91ec501ee79b81a9036247dc767400b83e240c479b90370016150c2a3902f2072027c03d8e39007e5d443e087ef0bc2199a03dc1f1206e40c40058543205e14ec81984fb00f640b42f081ed9e6e40d42e381f120623dac0bd812720060bb4767409fa06a001426c81f31c7238542f0802302f6022203dc691221d002e81a903703e2002c81c807b03e638e404f90330dc21e04767409f801640e481a807b03e638e4166809f2056073481b81f12062024c00281fb205a443c0bd81ed0bc2006c81790230636019c3f0883105760afc7ff8e41204907ee0059039206a01ec0f98e39206e40c426e902f059e3b3c2f0843e80f7002c81c809f2056073481a90372062024c79b800503f638e401f81032ea20b943e187c7062a0c6c3e7880b204a006c03d857b03d23b3c31d8fa705f640cc0d58d05251240b20fdc09f20560b3413281fb062a08fa132d03700ce40bc031870a83f740dc00590390ab2027c81581cd2062024c79b80050fb61f8443787cf1062201403d8ecf012a01440fd81a9035602dc7d382e703d203dc195919f204907ee0e69031012621bc4028655047d01ee0e68f3703621b8477c865503f60b9c812844101b1002e04f902b039a40dc0f8903101263cdc37b8323001640b41328ecf008a03f40d886e100f60b9471c910f02f61784817806708de46c49a48273100a195481242e580c20d3203dcf3704ca3b3c07e809f20560c8c0e69035206e40c4049807b1c72018427291b3205e599c385407b89b209947678f37036203f4005902d013e40ac19186f7039a40dc0f890310126001402a808902f6178481780670fb64af43e78633057601ec77c4265801640b481a903703e200146c2826509b20b9471c878120661544944852907710b9602c800509da1394819902f0a520b92132c09f20560c8c0e6903101263cdc1328e3900c200fc081834da2d65d42132c00b205a027c8158323206a40dc0f880051b0a09948178067069a40cc2a892890a5214041dcc2a1223216721a6c1cd2062024c002810b0c765a9c95e885f065306a41dc934484cb13dc2f097328017027c8158323039a40d481880931e6e11fc2e381a31c720994031800b00ce3dac81782ed1d9e0b3c19485172066175c27d8990865340c42368f37009a124c41a883b109a1fac285814f0c0206a40d590751f4d0bb628d8eba84cb40c40499035013e40ac0e68323034638e479b826509ba40bc1678ecf01fa146c68387da859f136481b81f120061784b264265a062024c81a809f2056073419181a31c720994166c109047d09968188093039a0c8c0d18e3908da3cdc2e3804d23661f6c9a487e9107246f440284930a2a146c76780511c42585c0d482e70caa4aec812801328320b3481141a380c213ac081916b09e5027e81a903703e240c479b800503de0ca42a893772046027c816804d0b8e11b41328e3903020184275810309e61f043e187c5109a203c249851b1d9e025497a903903463b440e481cb0c023e9c7b581a7026659cc98542659e6e40d404f902d0b8e40dc818800504ca40e471592f51d9e025c28d8ebb02523e9a132cf37013e40b4026903703de0014194855126ee408c0f89031063a099497b8097012a3e9c0de88ff1d9e21fc28d91b684cb40c4811902d1e6e00146c290250a0a0aec7ff8235278e3d5c4138ecf10a6388c28a859d0d7e167a04fd0370652027c71c850103de00142a8937720460aec15f8fff204a042411a8f37000a470c7ab871324d63b3a04fd03703de0014194855126ee408c81a903101263cdc081809f09ca) (q (ReplayFast.packedGroup 6 0x1541f24049a06a000427d800b1fa23cdc81685c7009201447b58171224e400c2eb93251d9e280c83a81af1f4d014681a902d000213ec2a7800b1fa2361415d8fff00a248d476740519e6e049c031903108da01340058fd1012601cc3dc87b110621fc40284073a06211b428d8f370b8e01340418499024e002c7e8825702a21f9403987ec81073cdc0058fd1107a20d4039c8310fde0146b239037042e4492024c00109f6153c0058fd1000a361402482152592443437692350a6901262eb8f37206a40b42e3800109f60014044802325461ae4417400180163f44817800100920144282868080a340bc71c84011e6e00fc8188bab205d0126024800b1fa2000481784d90d025cb2024d0330092041c08683828093002c7e880011e6e40c4817963f10961f2cae88e3902e201440d480491d9e06ec7d381292066024c0514051800240bc0058fd120623cdc039903300a2449c71c972d007e041c44b405180e640cc0058fd10002077c8179031000a3614319805102e2035476781010a32447426c868080a301cc8199031205e150c71c972d00a101ce000902f00163f448188f3700e618cc3249035206e020c05081711c7204642728ecf2c7e47dc423902d106e4f82050c00b1fa2077c8188f3702de53c48a79325026a3e9c1cf86031409020e0058fd100e6001400081df010608941e68a511e6e453c05f408382d20002039c00b1fa20004818902f1e6e449c71c903502321394767963f23ee211c81688372e0901460058fd120623cdc01f81070a3a01d481687cb10be15d428a851921ae3b3a000c001206240bc2378543031240c48178f6b000211bc2a180511e6e049c0338093158e4a7cb7d83a51f4e40ac15d8fff0096143442887b3046a478c81140519ed640bc8188f371c7200fc02880732c7d014671c8401205d000679b8f6b206240bc2a18515000240b428d8ecf00a238e4252804d25d601ce423884b226e1f2c4a5848080a33cdc09390310a86002c7e880511c421fe40d48fa7206a074426e92bb02b61f92000cf6b000240cc28a902f00163f4400280731d9e020c71c85010bd2025632495bc810740c408c903480e73dac00090330a2a40c4817854300163f4479b8d8523ee06ec7d381d100e640940418e39007e041481a84e500ea056c3e040838a020a4406f407380b20c0422e872f0c9a166ca89850102f9000628a8f37024e40c4817846f00ce002c7e88093000a146428b8ecf205a016486b942f0ff206a47d381d100e6043481282fb05fe40d48118fff000208d4966407383a23cdc093902f00163f4481880730fe21fcc3fe873103160c3c301903703c64d1c2ac9039062e0c7481282fb204501ce0e884811e6d002e002800b039e01cc81986e1021618e476780a1205a031428a9345035207f440481370016073c03990330c72042c3708ecf014240b400280c50a2a4d140d481fd10121fcc02c80bb0106025430b81f120623cdc239858509724db40df8667034e04cc9fe947d04da0b5a062c073014240b400590330c72185c0f880c500c2019c71c902f0ca20afc1c5902520721c544ed86c92206277a062c00b00e640cc31c810b206215140e780931e6e03148d987db257a46f40d481ab1f4e04dc03980a1205a40cc0859031001615140e780931e6e11cc06894411ed5034600280730dc23b3c050902d00b202dc1738095026641d499880391c1e0fd420282310596408a062c0730dc23b3c050902d001640cc31c810b206215140e780c51ed6040c09b838b20720c5c18e9025204603444548713035215e4aa881fc826f01cc819902f0cd640c423791af00e6258c819410380e61b8476780a1205a016404a800b206618e408581cf0c2e40c479b8005101221640fe8201225606a40d5833f016e3e9c81282fb05fe41d444f94310c19031603986e11d9e0284816800b206618e408581cf018a409408187f3101207f410081a911520c6c2224103937a3cda068c30f00e61b8476780a1205a01640028d8506460c74815902328320bec296845506e1031679b800b00e640cc31c810b206215140628579096e2162062cf37024e002c03990330c72042c0e7833f040220243f983ca814301cc3708ecf001640cc31c90310a8a073c28b851d1c721ab423f810b0aea216c40581fd013f06a47e34083801601cc8198639021640c42a28f3709b2020c816804d08da145c2ba88591072434c81a4083814240bc26c80730dc23b3c00590330c72073c79b800509ee38e404f81a10105028626c80730dc23b3c00590330c72042c0e79031000a11bc050902d206a258c42391af101621641948ff0814340c4237800b00e640cc31c810b0a8a145c2ba8859235e258a041c1a9268901ee2a7807b07564b2203dc52b05424f0a039c07b206201cc816800b0a8a073c0498f371b0a40d42e381a31c7203142eb80d109ba40bc04192c72219020e81a8073205a40c479b85c70016020c7d380c5012615140e7807b034638e40f680a10c0241d42eb80d109ba40bc2a781a90c6e00146c28923258e0afc2cf9025265e042495e89bb12e60d0c47b40d1801640d431b8c6b12323512062d031012601cc816800b0a8a073c03d81a31c723cdc2e3846d09b213ec1d4902e814301cc816800b206a3cdc2e38637018a218405084d90bf5028681a80c510c2) (ReplayFast.packedGroup 6 0x40248a78c6c83430fbc0ce83871c664d6c58a419f97fa105c63e84471d3607c464483dd136e29c20cec41307de3f3c0c38c8483170dd48ae9447277a450c2a681cf0ac1061e88181868313440cab38c88830f1ae4644417ba20632220afc03101b9054e5ec841d18a1054609781511006054a0adcf190cb212ca0a9d1031712054c35c8b8482a704bc3648b8716b2054ca4e8b4682a71b245c38fcf02a2104c83d8b4e82a3056c5ac8151170e054c5c294ad15e9056e0ad8151170e054c5c29103171259645b689572991056e88186cd1711054e88186b91711054688186c9171104de3b085af08fa36fa09ac3d505321ba491f412fa2062e2208cd2fd2bd24eb430f823b1e4d044e12c94bc821705240024107820e440c60d41078d721b0c60b86cd17f63064787847f091e175c0024103884a1c62080c7a303f103e60dd8e168147584c1ca407381462c02031d56919bd00a607c8a23005228bc0808a290ade018c039410180e61dd403980290f421ae47928a1f145a28bc8a4949d144103e63668072805300a43648a3080c71c4c123806280531adc01440df9f1a4d4206acaf7165230047c440d3944a4ef451c40d1805a2daa05dc28f1691029e849908d09ca394203bcb03082e2c32004c07700121e9495b85b713e901de00487a5256e029c171807700b2541c4578def0e46380203bc0090f4a4adc37680a72dfe14cc024c2e12d55002675a80090dda511403b80a71bf20e440f0804928aa02ea062cecd17c502ee37680bb281e14ba05dc6ed0b12503c839853480130024053c6ed025e3a5436e837d033a1c2426396ab1381028e2ed8be280131bb43c980990dda180428a874b2dfa183400485330a6a16042c896ab243e1f6400d830f0e261adc88a80a31ada36cc6d58d831b5208cc269802a8147028c6c68d0b1b1635a493887cd1ea9028e05180a723423442053c233014e2054415802b2332346a053c84f0f9e49c47aa8d12814735fc6bb8d750a96386a004c74b0c26101430695752dfa01dc55880a30b1a16042c8824923ee487c3ec801b004600ec004822b2cca089a004c91f0012359c6ad8d511aba53dc6a940098e26247c0538da71b6633c46c18da909be0022053c0a71b8a33e46f08dd91b160734049854710f1029e08480bb014e33b457c8d76817733dc6eb8dcf1b8636242a58093039a21e2053c109014e37a457c8d02814f019ca7b854b1b1a361c049872081471d2caba8613033e01dc558840501321bb438986010a2a229429780f902260444053873707160b8c01c8469014602ec0628061284234946978d291a6234b42718315012614ec0e6921c818b33f46788cf519f633e4049853b00ce1c8205dc7c10f92213441885111b563b6c6e340a39a3e33ac6af8d611aba00fc393888f0a2101de37680bb2dfe01dc3c2843525f60d84051830d060e02b4169801b2d561cda051c6ed00ee1e4c3c2843525f65bfc05d952701460b4c17e91fe81470d843a692fb0c2e1bb41848409015a104c97a87370b0259cc35b91ce80ef5bfc3c687a5256e028c05980c5033e034499a835524ce01dc13692c72e1901de01680d10f1a1e9495b80a3015a5bfc05d93352a92515c1aa9267016a02cc062819f0f4e08ac98d87a50f4e1e34a9386ed0e464b1c36582a505760ae42978339093e4f7ca0395ad017e01da068c7a5256e1e3405196ff015a0b4c99a80f6818b184c3ac96bf2a0d02ee49c832c81475bfc376853320760d5cb5540a185162f5204fd2ff001d02263af96c48107163c8af407b830652e2039d1031461018e35c8a2c80a30944026c0b503860c2a024c037004609fa005c105278e010493e4005a98a002c61d86c90d721b0c0028ca88017531426894c5005a2dcc220804d195a002c024404d8d925312024c6c31951002e61d951d04a20964590800b1786563460383871ba1002ea8e825b04b209441ba87711d9a002c6038415257e111422383af068e06ac8bc400b964237444eb8757067652cc9af4005995632b40058b21000a5312005c02d10c62dca002ccab0df21db48258ebc80030014000800b09ea40b2005cf37206a171c0248e3920620004002803f09b2057c27c9032800b012471c804d205a130c026902d009200048188f37000a40d42eb85c714da05f42f2800b0a2a014428b92c9206501463c58d44801701342eb8f37205a40d42e38a6d009205f40b196612062014481b854508da38e401f800b1fa2124c41a883f109a1f2c2858a47245a18047d386431d9d0146026902d009238e40008f370bc217640be90350baa171c2758a6c809b01440248e39009a40cc083903100020e2c81c854708e63cdc01f8515206a13b403a87cb10be15d431a9037004e575a028c051000211cc8a784d52e7212d2028c0012626453c45584b4809b012400080050a9e013496480d30b3d01366c2800500020134767854f00163f4428a8527229e4cac028864d0b4501460248152809b14a402c807a8093000402684f700163f440028055011205c47b58f37024e40c402490330a76024c1c582bb057e40e47ff9025062e043438a87b5238607640eb9023206e40ac2aa8f14809b000427e8f37205a0134818846d009240cc28b90350b8e139c249883b0fd6002c7e885d714da318c0b885311ed6049c04f92ba8093000427d8049222a)))) (q (q (ReplayFast.packedGroup 6 0x24c048905480b700b400d80cf07ba016a067c01b00063ad406082f52032033c48089dd2ac22512067c2f52032033c47a93591211033e17a9019012602340489363129a26ac20e876f0f36148475440c180362604060897b1d6a25c401682f520324d644c540c186ae260202dc08f012606647dc401b8182016c1e9801a8183016c06083dd011e024c0488fb920aa469c20b908e8183016c3bb80030126023404880c10826032c1ee8ee520aa06ec1b78fe50786110c12595df20d5032e047809307ba3ee2060c08f0126032c0608fb88197024c04880cb234e0f7482a40cb8126423c060c3df0475016e0018093011a024421b805b018223bc497841d20b63bbc9e98967068641dc19289488183033402dc08f12aa4784499401b92aa23e448b40038326006c1ec808d0126024476b805b00063bbcae58e728007024c046801b00063c1408c80ca8007064c001805b00360f640d3811901260234b578eef0bd2024c04683d9034e3ab40488ed7018241847a940c18182033c049808d0d0e1aa47f98ed28327000c02d801b02321ba4046809301223b5c1ec80f3087204ec9eb875d03261b5c821419387b2069c89686d88233006c08c81e903c6070208cc00300b6006c3ba875d07b24f5c305875b0c62023404985590aaa19a41f493391da60ab477240cb8f2a3c0a064c3dd1dc9016e00d808b05b6560c572920c80070e24001801b0dea41840458093011a024416f85331dae0cc435c8f5c8007418400d808f011a02441c1811900063accb038eb900b64d641cf405b882e259a001c00326650036011866f2e3e3cc2001c08b011a024c048801b1dae0b548eb82d9266a1d7403586e9032e064c83081a90006561c0078475040a544cb3a8eff1bf6003477a805b03aa00e40ae84730d0e3d7c77b400d81820034049808d0fce3c0200dc08f01220ea400d80cb0192260200dc01b25050ea600d925e873f105c4ac4383811e02444aa83ff005a245a08cc08f012203269d6810680370e0c3c7879f0192064c0cb80a9015e075436c86df05b2006c45940cd811e02449d640c985ce0e7c06480cb811e02441ab897b275a257a064c0c10192032c066808f1302271c08c8106873f0e0c3cf878f015e06541c8c1d52b050e0e3ae806a86e300b41b8434d8d921b0c4f4432b865655f41a6437185ea4f021a6c32b011e02441b8802d125655fc3a4958306990df686880f686e32434195898913da00b4018892b25ca254219cc8f906a90cae19c832b2a6627441abc08f01264dea19cd53313c50cae195802d0672239c4f183571d6a26bc17a837126b227f21b8c199011e024c6a4937286af00b449588f912d10ce619c8355805a24aa19cc08f011a0d54486936113860ce49d74355a39a270c4f18093011a492c4fe9355135e023c0488dff069b0ffc4b4433988fe024c0468091133227b496984ad135d0cae01682f5097d0bee16d86e913424a0c93b86dc80d31d542da85b10b660becac1806900710ca66988d250e2a34d218ed1030ad90a8637c82a085230a440a8431b81323e62185d48f02a10c0686f84eb21e10bfe37783650be23aaa17ed14516a10bee374867105b21b7a176cbe319a63324172d5e718390b76399859a85af41a484684431fc50216a648084859f12d425d8059089d0b362db9100816f02dc93380b8859716ecac742c78d06501a150c88d0f31042e0858ae2814f029c2b84299805a07ea148d1e7020d0a2e32081f1038a175c04d93e2851316fc52e4273805a2dd211ac311046a4fd2136c19519421a9437382dd24ee1b6a124c3b307e505d60e7854d02e903e607c81bb2b7508ee11d81070492185c30d9333149d09261248a5704861ae488d423b84861b3411d8a530d86090a11dc26d005a00a40ee823b04b219f423f848f0bae293211dc23b048509b652581dd04da294c246802d0052090ca3d8a110d921ba40ad8a5684db077452582430d82295c2b494c90d5e2952132c6e902b509263648243a206296211dc23b0dea4f0211dc1dd0d72286c787823b08fe175c50a423b891e3c3c35c8a1a83bb08ec0ee83ee84772fac361875d04861e8c0358a1300de00a411d817a8487296c12186b9293a29ca121c243142600b401481890477096411d4243946e296c01682431492105c3748029048f11148e8833b04a25954183424387ba227483d9151082628048a5891914dd090630d879c847f1b241f7423b920e4aca0eec6c917d5062e20e944d088e0d1c0c541018f42040207cc1dd01f108ae1ef89b6844f153c8f442258cd23cea10ec671144d025608f8094842f0f6c419420b87ae3a820fdd103172107e6386802683e7157c24341ed8ef228ca0f2c09912b90786020920883bf16e410541d98ec21efa0eac6690485074626c957a83871a241d6419f858a43d20a3c417028d06260c4819f02f506f6020896f0e09068661783431635067e0cf86c30d6602f4360958107de440c6178b1b1c3a52aa0cfc6c3033e440c3608c0307de29dc359826f1c3a1db4ac685d1185d067e88186c102d61eac1f78c2f12a63ef489f419d978230ba0c4c17b0d86440c5da41879a7a0b6c3a695f91c1905ee0bd86c9030e30a48818e071911061e0c48baf07de061c0cf4189831206720cfd49d1909067663e819f070e06740d081f715963c6c2058c750306) (q (ReplayFast.packedGroup 6 0x1aec09a407f81262a0404e86f7004e01fa060c09315020274339806914d200b445d80cd023219a473e8d470206030409bc6f70e55040e01690fd005103060498a810ce622ec066806914d200b473e8a1d020600a43cb86170c1a54fc54d8031018104660018aa5005a00a403488b504de01fc7e7865b0eda5324347945f10c60d6438c410380060274552809315020334545802d0052169c081826f00fe241c7878fcf0cb61db449d868f04b612248b6837b1035040e2d3809315020334545806914d21b9c3a591171536505435d8a76819b16bc04e8aa500d229a43738761222e2a6c45d80cd2a7e517c137866923822e0c04e8aa528be09bc45d87970ede04dc52240cd8dce4bbc9d783c90b6208f424f88b11cd256fc213824b2561024e0168029019a1ba43398d470206024c1cd4103820600b401480cd0dd219cc6a38515013a2a6c4c681191516065e2488185a98619ea08cc28b276e54fa081c02d0052033437486731a8e01a45348031277a2912067c6692b05033628a809d154a01a453480cf019a2914018898d0d7601fc38b40cf800602745528069005a00a445a80cf0cd209bc03f945f1f9e53244318102819f033c11d83852d8d033e016867300d229a406782512ca6351a066c15b03b903069728a44813b02740668a9b00d229a43d3802d1176030412886c11a8e0d946fe89d7129e46ec549823b141e399454540c1818201a453487a702321d840358a1d005a00a435b886304dd046608c806914d21b2c0ee80cd0dc61e9c75b81850d26065c36087931af6503c6e941978d8216f20c2c0cd00d229a4545811904762a6c3d388bb1bfa3ef473e8a931cca283a08cc06914d202f452280cf805a4ef401440cd80d229a445d809d0b1a1b8c1b58936813b1b045508a810d6e09bc3658f6703b9024e8a792fe80d3033c137809d150200b404982431176033455089071e1e22541288d4708fe2a2c46f80690ba9033604e8a81019a2a9404982432b021b1450e95c503b9033e0cb809d019a2a9401680290ce62a0435d951d03ba09946a340cd8d6e09bc0498243013a2a04067958115423d9c06640cf813a1b0450e802d00522a04550921908fe12442eb8a8a819b1b2c53b40cb882e091a04ec11904760334552802d0052027420880ca813b00b404e8028819b1b0408c823b019e2a4c0168029082e0334507818523b9033608c823b005a00a420880cc823300b401481a7154a1b04550811905b6351ca8e4119805a04640d38aa527d62a846a38f9303ab241c13741a782321b9c0d381d5143a02d4776833b263207120ead40508260c8420441a7823200b445d82c505b628741a182f1280a09446a384130b2e4754250877e832f1acc55041198232453c5454119941e00b4014811915424cb450e81939f8239247db4119805a00a40a48318819f00b401481191542033c5528193141e044c50e8093048622ec1968a8127962a2c2d8954b04a2237a0c9c093048655ac220809304860664ac8936a8233033c220875f02321eac70441198232024cab58242823300b40148a0f276e2a2c97f8318819f1b04049824300122a04016802908822a840678a1d0712283c9e58a8b022316c4b13954a819f2a840498243005a00a422088bb04b20e541cd93bd06e6291406781992886555ca7093a5022250acb3940cf805a00a412c8e9125fd03366a391d08197583450e40c98d6609ba060c6c11541024e0168029012602765e08a0e8127105c016842d0051024633492b0811f0b6c911408d96e22acc04e8af681175cac920405b800617242d685ab2311000e881800280371b9c75386d8800700b4001914f0115000e001805b011a006c9a989008037023402d808f12121b2400d408f811a016c445808d00b6006ca9288eb0d7252741f4408d811e006c0468091275626641a6408f805a006c36493ab1249000e19580031192016c45e801b27561b24471408b80060cac047808d1192245c9b0897680b7022c049805b018200144d385d281834de44e34093acf6006a045c05b0006023c049808b26f62352045d35300b60cac047809326f625ea02dc01b0eba000c195808b019218cc06080cb1316016c6ff85b724be183471a81390c2e00cc00f95b528be0fa202dc0c100b5032e19580c10dd2006c3ae879f26ba4a5c4bb897101961af44c140cb812602349da40c181924d4c06480030116024c04680c1065a2344065935511c5032e001808b065a2344ac088db0036143c1f48f670d8e2332064c6e900361d7419580c9277e2602064c6e90036022c064832d2b024f044d289d501260234291847f09224ebc00240c98dd2006c00180cd118a041c3d094451226023c0469361276e256a060c0030656023c04888c5275a232202dc01b065625c402d90611315016e195800300364d6498489808037016c00188e7011e02349db801a80b7016c4e8401b93864d841aa40038006006c486832b131e0234048936313fa1b044f6899906a9006e00d832b0712000c06089d08037000c00d89688183000c02dc08f01264d348a789c280370ce4001c32b06e2006c02d80c1000624fc35c86c907d252744e740038182000c04680910d920d5c480936313b9006e049808d0192033c00d80cb080a00b417a82e10182000c04981bb203240f41ee908f1fca110c83540cf87ba) (ReplayFast.packedGroup 6 0x1dbc0548c7b06ea061c8ed8c72825304a4360817b01ba196c287826e830f061c3d387f70251061e5da8c2f083a1dbc0548c7b256a04a40c380dc82532ed4360817b163600b49728b6a81bb03740948b1b015206c417f8acf04fe1e9c1b28ad914ed0bfe6418c0318f639948a78c72836306c413fc953185e300c0168b6b025210bc58d41b182522c6c1b2891114ed04a601682ff16d50446456817a81bb1b0406e40a981a202a458d860113460e4c08881a90d8205ec12c838507ea00240cc835904fe04a42d8818da1e651f2094c17b133e31cc2b684b50cf6482c7cf865f0cba04a40a5818d100206c21c2c0a916360bfe360817b04b25722088c6c1159e02a458d817b265a4edc63940a981a202a40888acf18060ddc7e08c731782492c61740a98dde044460189a323a209441b092a1061a0b540544111870a1bbc16d8111185e1e9c917925505720bfa088d58102f611041c48acf0326044463943858012300c0168b6b06ee453c6398fc123a201445674383a64a38ba1b8c2ad1b790dbe04c92b084ff26d413f40ab815653a40e04359871a58e2054c0a923ad0c062fb830086af307412c8b50859f503c16740c38186119a1aad4ab0df203221a6c70104090ce6aca8734864b17e42f98ca6847b4574a23854d083a0dd42228447277a450c08481cf04790c6619283190d7230fa195c10d0a7e055a18cd10318860c64a9543238eda1be432d89070e0a1a3a18cc31918821be4195832306490cae18c818b18810c8eab38321863231045cf8323184a0cac61f832118861d7419c8c3d069a1e8437c893d18624424583802d25ca2d521a6c323184a0c6462080050656421461f433986421b0c621432b8d720c968818c4286471b3462183219e3a2e7a18cc6b7187e1b241418c4286072f549de8b80860317e400242f587b618aa0c5c8c30009000e001818a85d7000c39042e580065b4a0d1c003034507ce00181f283c3000c0f042df800611c216ec00323290a9e00184c88517000c43c40c78006031a09ec0030279063e001818e84c7000c604425b80064072129c0032435090e001916e847b000c2b04205800611620f4c003292906c600187b68033000c00c41a780061ec20bbc0030fb505d6001886e82af000c3f0415580061eca0a7c003232d005600a8dbc829b166c25a8ec30ada427209bc17700d104d6a728b6e825712a494b41258df25b0c13741238eea16e42f6411985ca334a081c6c3151d03f63618cc681b317cca3440cd8d72328a04ec6b916f901c67e08ca6808b1aec13740158022349a009c0150026136403880d9039e06c407e94210f8e202c0fe86390c661f0c3e783030a2a516c708804524023dc419e80cd013a0b7483840cd857a422200ad4210f861f3c0e781b101fa1f1c40581fd060638440229201002601c406c86390c661454a2d91770f82018429c85450a3e51cc23f81550232136484486a30601004e00181cf036203f4a1087c7101607f43e187cf0606516c3de91771c22011490087c5002a05340aa8013025a4fa413180cd088a0cf430e9208819b073c030932902460bc200ac1cf036203f4a1087c7101607f431c80cd00e203643e187cf0606516c8bb880f0f82384402292010f8a018408c844502060054091c61d2e3100564a382f104a60052081c6390a3e055c18f9089054e413200ac103002a050c24b41038006040c0a74119800603f40d8804505de0cf408c839502ae050c1bc851f020712143d640718006073c0d880fd28421f1c40581fd0c721f0c3e783030a2a516c8bb87c11c220114900806100e2026c30b81f102060cec17782eb1c960cf490481570a72152430c94a9023251cc1fe851f090a048c0a6929906f20e52091c633024a048c44490c9025613e4831412b9f961014a0b8e732bda08ea091c1231f9a3fbc73990648233053c0aa812b0729040e0e781b101fa50843e3880b03fa18e406680450362073c9008445057a073c0d880fd28421f1c405945b008a48043e281f1020604642a290828233104c03097191fb1040e0d894210f8e202ca2d80fd0f820184081831f02ae420a081c1b128421f1c405945b0f821fbc08c8549137a040c8404119839e06c4a1087c71016516c3e087ef108201149008f7108321da4081908120523dcc1da90f721061a1c0bc4103a0523dcc12283b51d0d036600181cf0362508402292010f8a01842a6817502063dc2066c09d039e06c470880452402036406641038646111206cc2e7284206c43e3880b28b60cf4220906f088a036419190b8819b06c407e94210f8e202ca2d87c100c2055c856409d839e06c407e94210f8e202c0fe86372161024e0c881be80ff026cae3406980fe2a84331809d154a01a453489891536033454080931ff207742b781370e2d024e0168029012624d411d40cd813a2a940348a6900fe2a844c48a9b018315ac4438716812702740498aa500fe2a8454086e50cc61b1425981dc812701a4534807f154237b454d802d0126477c253847f095a3adc75a8a8b25fe173a049c09d154a01fc550953f28be032203fc00301262a0404e8aa5005a00a445a80c1141e01fc066839b02064bfc0a2813f0f2e1e6497781db03ba120c38b86790e3215cc2b1865f062a4622066c02d0ce6351c128806914d20d744eb823b00fe027408c96c7148a))) (q (ReplayFast.packedGroup 6 0x94c2a18de482b300446bd8cff1b96358c18a844302b2392c4828d1703520b9c72141579a5634b46948d1f19ca34cc18a81cd0346150c697408b819e36bc0088d2480bb1d743af86cf09f2136409a81450222033c92086492d6e145402e8da71b5233c46d794751a4901763af875d0d9e13e409a81450222022c02e8d74811704d40a281110ebe1d7436784d902ae041403a87c30f9e490432496b70a2a13e43c68f5502f6022c688417b826a0514088805c82af1d7c3ae86cf09f204d40a2811100ba33e2088c11119ee013c676405da4821924b5b85150eba1d7c36784d9028a04d402e8ced1ae635ec08280750f86203cb648d2080bb490432496b70a2a0c3c0a28617026a1e3402e817b0117055c3249241016a022cae1912082af19240f886170aba440c3ae875f04de055c3208cd282af1d743b1815682f714543ae875f0d9e136409a80cf0f221d8c1868d0f19c611ac08280750f86203c24a910304de055ea2f956880bb1d843ae875f0d9e1364067879101360bbc7aa91a1061a1f443e2922d19fe28642e28cf307b601720a2c75f0eba13fc367413f802233fa09ac2b9002904a6189828d11c9044602180411ae503764428d2881a3440c03440cf857a0052026cdbb09c636da006c00d009a04d49e0400da29e0032032c41720ba0902006c11101a205ec00680cf005a019463f8b6718de31dc0ee80dd2a3e2c5a06ec065005a2d9c02680dd17fe399456681291d0230aa094c1350195037602683df2bf60abcb12400d81a205ec067804d0d920374032811103ba16dc7b482172d6a18b4a8f84d72626003458b40dd809a00b403286b916cd033e08880651762033c615802d047a2d9a032c065019e03741f786f90eda04fc0168b53293a1e645a0841320f609f2032c0dd02520fbc37c876d027e0b9c48394c90f321e5c12b81db04ee1c64032831f02be0cac0549175050d04fe068817b031223cc0c38145009a04b436483ef027e1be438c8fcf0df60d1c191842122ea055a096c76d0cb608bc8ae8ecd083a4e2c223944d025a1c0437f8204831305ec4318187828a00b4578804d0d9252b41f74145809a05143d1876d07da1b2415083ee82bf1be43b687990e2e1e5c0ed82770e320c7c1214145960a03440bd802d10c62d4a09fc65b0df21db4346854928bd04d6026823f005a04d43c7804d0eba4a5a09ac135019e2d4c09f83430dd22bc209fc6e9026a2bc40678b5302be54b409a8af116be04fc0a28387009a1ddc3ae840908160b1417086d5030658bc2d383e1155a3c6c3028b6282bf033c09a8b5302be1e54a55415f826a033ca028b52828b033c09a8b530dd22bc48209404827f1ba40678135005a2d4c5a58af1082e0374a0283ee826b04a40678135027e1b9c611413f809a08fc09a86e9027e1b9c587413fa95604d437c86e7009a1ae46324135809a08fc06783930dd204d409f80a9028a2bec5d6940521ea0e5420983411725051602683dd2a3e01345288b12827f1ba4067813e826b15ac09a413faa3e2c1209ac6e9009a1c5c37c951f2a4104a6068817a82231ae402640dd8d920132068c6c30099033ea99804c812702bc1c393852b060654352408f826a0542037c61b1e51012620584091f8a0644024404da2060344047804d185e0fbc4d1806f159e024c37480a9176a454406e40a9a93a000a049c08f009a0fbc054817b1636068412c80928153013461780a90de6033c06ecc0312a6091a067d58101530134617808f07de0d5458d4093811e0fbc0268c2f23a2501417883bb180501be037804d033901be60180a902f6024c58d806f176a0e1c0268c2f1346064c1338dd118e6094413890ff2a9502a603786730311024e0268c2f011e0fbc089818900df023c02683ef185e01bc0d0944c80df0134617841d0ede0b6c037804d185e452c641878f28a501be3b7804d185e023c1f7949d225e09bc37b96c2809b0134567806f16d6453c63981490126479c601409380de2dac05e8ecd17690136049817b009a300c0378b6b017a2ed4af28ba304a2033c0ea4093809a300c04783ef0126320c0b586e50cc62ed40608c691d6a31ec3b783b6809b01bc5b58093009a02a404783ef190605ac5da80c118d2579c2c98c7a8153044458d404d80de2dac04783ef0126320c4d1835d23a20944026972f254231a4761809b015e0b64060852508fe3efc2b64093812626240af409380de2dac0498b1b1e822ed44c492e502f5024e0498413011e0fbc7e780cf04dd024e8f2821b0f52024c4d18f211141023e06e81292d3200b45b586c102f604fc58d8259011e2b3c996836318e5023e04787a50152185c7a88a768153023c0548c730ec21fd2054c08f015231ec8a981832b3e29da09fc08f0d8205ec0168b6b015231eca1e8c730b5204fc69e960518d215b49f480111f1104fe047943d18e61b040168b6b159e04fc30b91fb21de15b209fc12901ba143c83d826f08264552047c129185e03741c38c83030e2b3c09f86ef011d04fe58d8c2f1906061c56780a918f604a40168b6b074a267c30d818903ee09648a5864107360e54210841f028a04fc3a0873d06f2112c33d879703e6096a0c3c0a918f6320c094802d16d603741c3818716361b0430d817b04b20e543a1873d0c0a06c69bf9498830f04a406e89a306cd04a60688129176a) (q (ReplayFast.packedGroup 6 0x33c6848313241e1f244189447069d047e0678d090626483c3e4883106960b9c3ae87630ebe047a095c0cf008e03fc684808b009a021408881290626483c3e4883100c2098c76d812a827f1d74126412b819e011c07f8d0901160134042811102520c4c90787c910620d2c173875d0ec61d7c8ad811e800f0c4c90787c910620d3c00394472e2d04a60678d091b1e354c095812900ea1f043e487cb0fde20c442f8edb1de6361c6c9813f07b63a146ca83170a8253ac7b281f504a504fe95483a50766481469b412b9aa60034067878d0882119409480750f921f2c418885f1eca3bcc6ca8d930d764b7a094c03f1a4504460f880cf008e03fc6848085001a022c02681110d7604a4095807528ce1f2418a8831088e0d42095c03f00823482094c75f0eba1d8c17381292206047e66f9569023d04a63ae876303f61d7c6b4825919be0a0c66d41118572044208fc75d0ec607ec3af8cdf023e04ac9728128825700fca35411f8ebe1d744838cde82231d743b181fb019e011c07f8d09010a022c026875f05860004189920f0f9220c41a5807985ce440c66f807904624b94b8b40ff827e3392075d1031f45035e8818cd8810b022c02680470ebe1d7426c808519fa33bc06b8cf701d633b436782330d0e2b24b94881d19c6212cb3f8cf919f614f40bc40eb810a219206bc047010a33f42738cfe810b011c04280d719d237aa06bc047010a136406b82b91b75035e3af875d008e1b3c34380d71bb601346c7808b1af2339c40e884b23fa378a06bc75f0ec212d4023804d1b1e022c3c884732cfe503c8d68d151af21a1cb94408589b2022c026875f0ec213a427180851b12362c25a967f26560e2c28a8d0b1ad2365418b87152341021627184e9010a0ae46da8761265636da042c08b09da13643af875d0d9e35ec34384e309da13a426c8ce7102a1f3c6e9875f0ec212d428a8f551bba59fc68b4063809a011c0678cfd1b1e36b46bc8d090a26339a026c047009a0ab46dd404d855a0a94067804703463424026875f0eba1b3c26c806321ee36946b7800b1b2d018e881875f0eba1b3c26c8d6f24da1f2c42f87c1108201040678da505260a543a4879104de1b7c03180850e2a37047a985571b7258fc6db40858ebe1d743b08cbb010a337a031c75f0e921d743c8876305ce393405e80990686018a04cc75f0eba1d8c0bb8c5a810b519c06b88950aed01e63ae875f19be1d843c887632cbe28246da853704f501360d180470d3e1aec156804d001901766bf8d7125be35f2023c7470e96011c2a7817a808f03fc26c8047026a01746bd84ff09f2374c0d0807906e2364203ccddd0e8e1d2c07581891be5017604c80ff09b2011c09a8085025613fc088819d03a2047c03c80cf1082463c0ea805d030d07566b491b91ad5074626c81d50f8221048c781d109b2033c0ee81879b52360c6d3846b030d077626c805d99ce01747228d88833b04d407f80470132021409584ff022213640ce82ad023e07543e088411b6e39146da41d5819e5d444728d54823f047c78a419d833a01e63e08078833b13fc26c884103a206746cd8e451b39074626c8d751c8a35ca0cec84123961364067819d1b5239146d3419d89b21d1c3a58105062208d4174807507ea1f24418834908820ef42f6412b89f203fa042c0ff09f20744023819d2dce011c2ae878d0eba1d843a5812b2d6e168404296b51d3e10f20e8c04701fe06743a487910b2a413c0f793770db5067634387470e96062696f85e6813303fc27c80990e8e1d2c0bdc5510bcd026607f84f909fe04d402384d90d764ae468181a3013103fe0238135019e1d7c3ae800d0d9e1a1c07f8cf119fe33b40bd8cf709ba33e42a786990d3e340c6778ce72e522054671884f022a167c0c48cfa82f733b467f80cf19e200343af875d0ec21e4425a85290a2a3fec1868ce3028a0bbc7aa857f0b1e07443e896f1102e03dc673833319dd03fe3af875d026a1b3c343817b01fd062628a8e2281ff0034067875f0ec206240ce80fe83470ab4679405d819e36a46738d8a808f017435d804680f3136403c41a189b21a1c0678cff1b5e377427f8041020a374c03a846b0f8221048c784c50a9637cc34d8d91030f08cc9264047830e01743438135019e1d7c3b0800d0312011c67f80ff9b5e377426f8dd3096a14a468b8dbd2e520ab46c84047801a033c3af8761033a33c467a8cf9062a019c26e8cf7096a14a428a8cfb19c6150c02380ff05de46d40e681db19d64494680419d801a033c3af876109d613946e68da9096a14a428a81211a2106266768d7509ca35ea0c3c05d02f71a64b7b4159819e33c42758da682af348cb94800e828b00343b083012de5017602e87470ebe1d743a58fd30d9d026667b8cf919da03ac677405d8e921e4402e80990dbd017609a8145022215743af875d0d9e136427c805d011605ec0ab858702b2041403a87c70f92202c4188187020a033c3c68465033a06246ad8d5d15f2357a0cecdc31b8a2be46e34189820a1d7c3ae87610ec60734221919f2652080418c81a90bea1aac0bbc25916b905663ae875f0d9e145427c8cf719d633d467c8109062a0734033846b19f6150cb50817682af04d43af875d0d9e13e4045815902ad061e6ba8d711aa2073476d82dd0e2d05ee67f8dcb1bba358c0828315039a) (ReplayFast.packedGroup 6 0x4744137962b182901068a791032a6600b40208b8080c340845ea405d8df25b1a026c6c5001a2e5c0644047ae46010e362800c80832b845ea9021194d00f633882e32561005600387f5042a1944a9c857f0efe380465085b9203e3d4a009c4910cf5001e00382c100290046273800c800f004436580068023004c00885e100810046008803d001a010c27284ed000e011c2c68dda808300f4006804309d61d7c3b08011000e01042c684b51a76004c3248d5b039605643928dd7062e04146e7854703d207846c482a51ae50106067878d0f220102008c03d001a010c2728013000e033c3a3878d0f221d2c02685ed0022010639b838b19d100463a3803d0ec21d743a58013001a010c272804d0bda00443af821f0ec62d8475b805d012a37d40bf811528d60104a3b405d807a003402187470ec21d2c00984e5009a17b42a8801109d6033c6958d250a524aac99596490d0e055cb6b404d802217846964043ad0a00f2020c0cf0f2244f201eccff019e1d7c3b0803d008236bc6e984b52cfe11cc28a8d17281e04846bd4041819e36bc00684e91bd6001c3928df3062e010c38980410882484a020c013007a00342748deb000e01043928df31bca151c236847f0f2214d408285e11a7e0c5c0218dbd05720ab46bd8d91029e08cc6b188911d0606ec6a64041801a1d7c3ae87610f0e09a201ec00d0ebe1d8401e8040808f00343af8761008312d4020403d801a01046ee875f0ec2401400684e30a2a004c00380cf0e8e1d2c6f58daf0b1a14a40828de51a2e00f42f691110c02002471a9271035209aa009c7470e96004c2f34041adde29aa009c04d008e003400a80ff0082001c3af878d0ec2004c2c685990ca612d403187250e8e1d2c6f985eb02e60924045401380ba001c02080ff008e004c392801500f237cc6e98043009a153c03082b7006a1d1c3a585eb055a364404291d301171e546e5408582e60a2c0e78d6280f30034031c4eb002234aa030c6b709ad004e02e804d008e03fc02080070e26033c3af87610f2212d429484730a2a3feca0782cf2dae051468b8d332342004c18795c11ac50176023800d01fe01042ae8007019e1d7c3b08daf09ca05646d484b508e64cac560858d059e0512026cdf1019e36c4023800d01fe01043af876109d613946ea8ddf096a14a499585151a3204846be40478e961d1c2f384f90083011c0208cfe808f01046f580070016033c003878d0f221cdc02087470e9613a40238dd2808301040038cfd0f1a033c3c887370e8e1d2c365800d19d2011e1c585e680835a1400384ed00171b2c00640078e8e1d2c00a8079001605cc2f5801500f2002c0b983eb07b6001c067804701fe3424045804d008200446f58d911a7e1c546f988851d0a372a020c0cf1a12348c1948d1d1d0a0372005c08501fe033c0238d0900f2483c3e48831002a0fac1ed8007001a022c0268d4f00161aec020811100ba1c543ae87610ec601841a48313062a36546c3876b06164b7c7c34061a206026202ec04d010a005403c83db07d6011c6a7800b00820444067813501fe342490787c91062022c6c78063062606f41a487710f060262020c085001a033c02681350d76002c02380ff1a12483c3e187bd0f82001c030808b068601740208d8f037a3b3479f40418116001c023808500f2353c00a83db01fe033c684920f0eba002c03087c122060cfc3b18041061615940fa817480831d74042800d019e013409a86bb008e022c00380ff1a12483c3e187bd001601843e0805d0082031c881826f1aa604a40de40c78686097c1308237072d017619f8d511af2110c38a80c700b904463ae8763023a2d748c58ba88017005415c8047010a003403c8d4f01fe033c684920f0f82213400a83eb07b6001c045804d0ebe1d7435d8111023a09bc0058d531aa206f408f83810253011c042800701161dc438a80ff019e342490787c11082196c78792430d19047e6a882e70d4e196c6af92690ced002e6a7800b023b1d843b5400b8eba1d843b1826f00165b64a4e80ba8017033c684920f0f8e20dc3e081a9037e392c00593651b9618ec2ff400b8e2a002c6ca8d871b024b7c08e8d9280171c540308313018e047c005805c823f36646d192df1b41044604280cf009a03fc0238d0900f2483c3e187bd0f821fec8e5801507d60f6c003808b1b1e35846bc9103022206a40df8e4b1b924d949e38d9e822335e4067875d0ec21e443b196d90686110c6008f3f1b920c1c9b28d4b048e49ba03cc75d01a101d635d800c807f440c1374007819e011c07f8d0900c20214045804d0ebe1d743b181fb022200fc1618dbb0002355c1898263000e01e4b84403f82221d743b181fb019e011c07f8d09010a022c02681290626047c22083d5069e093441687c524da01d401f918a823f022c023804d010a03fc08881290eba047c95483a5037a04ac0bb813f02f3440c63041778572354209fc31300c2098c221915b0eba01a2095c2b91af1047e0458047009a021407f811102520c4c0678d0907b6483c3e087c910620d2c09f812b1ac23b6c0bb915b023d05de3ae876303f6463c30b8651277a1d743b181fb0ebe1d8412c8ce71966337c6688771273104ae0458047009a021407f811102520c4c0678d09241e1f24418834f0f8201840958177031e111a0bbc3db027e))))) (q (q (q (ReplayFast.packedGroup 6 0x453c08183432a3a094402495250d9a003408f80350cee1cfc06694152a7503360668048806b00d423f848d091e32447138b1e823f1be4787848f0315040e02480b1018e112c0f8822a818f02c402480c70d922f4a063c049018e040c5e680490df21b34461800c8207012401a96330d921ae430b8bd328be2f4204cc0fd0132012436480a9198d026607e8099179d02c602481030162547c50b4115882e10ba058d14f009259ec01a80b11476229c3749151019608ea058c375083a2a34541938b2286111422394470626187431b81310409026607e803501322cb40588c110223105c21640b1806a272c8a84099813202c41a180fd197a0444662876d0df21c6ca97879682231ae402440ff8d9a012207ec6c3009102c604280fd00910266ab38048810b1b24024407988262d92026c0b10a65012688180990092325c0268cc900f20214006804d19923c3c022408581fe01346648ccd0092325c132808481ff094404286ef06c20c3404d8049192e0134664848d01ba56ac66140dd800e1fd204cc11f005a2e048e88c15010a274c8a88034810b00b45c08049192e01346648b3304b20e543a0867b00f311fc24885d7194d002e246800a809b1b046668049009a325a024c099199a02140038099199a1bb49b98049182a313401a80791666104407f4079809201e460a4049800e026466686ed13a600d49c98cc30d823324b4f8b33005a2e0412c83030092329c1ca87410e8619eca0a847f001a04142c5811c809300d404c8ccd0dda274c3608cc92d3e2ccc0168b8104b20c0c1c38049086610c4b55948d28fa00cc7d940998132332436280991992198c01a86f10e26274c08886850036094406e8c15008204543d58083023a047e5ea93bd01fd04761c3967308125c1c2054115813233246f68cc30d660034842826e81bb026466486f10cc60444342825101b90446003800d006a0264664829716661bc423f84ad0222445c1aa8c4c8223329c661856f064a42147d285c90e2e1c7c31e81cf0dfa0d1416f84ee820b15f429740dd805a47445c04099806a026406e80b5166611fca3d80ff805a2e0206ec0dd1de2010206ec55d0e2e532437b80dc8133026437b86f901bb009c137409980821e3c8b2871680e31bdc0924041800e4a5a01ad103006a0374038809917aa333405480408133440c01a8ae100e2026464b914f194e47ec7db93cb08fe09442cb8cc881bf15a40064099a20600d44e9809901be085c25740df81ba440c01a8ccd15c201c40208ca71782305406f8cc90226064c59940dfa20600d45708071194e3edc12891fb08fe026437886c50cc21a1201ac1050082026401a952501ba037c5e98ab70f4201c43618bcf0d9a044c006958b01fe2bfa082c041013200d4a9280dd01be2f4c3d0834315fe1b0c5e786cd0d7200345e88f6701ff018c5dc40df806a026403880dd06ea037c56f8fc1194a174c1f887510f15037e02080a900e300b404c803522062e04a928b4501ba01c402040dda20600b43648b810d82440c3648cc915c2453c65381491f12022e247800a808301040168b572206313435c808a8193562c006409981322a4488186c900d1026601680410052297c04c80a91475026688180352ace01a204ac48f001901ee03d81b2811701046248979006a1e8436486c31e4a312c6238ba125ca057a030c12d047900d603086c900690186020806122063132030d4c7006a1b048818cc9011630548a7802d17022b846538061265a2cca030cae1005a2e040fb809900c1022e016808b25b62aba045d10317822b8201ac03501160254609804118964b6c56f4095808200d4016809517de2afc5ab83771f82453c18c4095811600d40648abb082e440c57086b9012903260fb80c9019f111c067856f13f503260fb95d522063052045c02d02a2010401a8107188a2f0456d4035806a022c6608041188a00b4054815080e32dfc35c949d16f900d6038808b006a010401680c925022d5a064c04106ea4a047e0914f0641022e038803501162f32063c6b917a1028e204840d06e6060c06f8394811700b45a2804117422f4c0fb914b1e66104c57f935b08960dcc19d80a280e300d455b802d155e010455f80a915bd00d68818071006a2b843bb808b070e450201ac41300e2010455f80c9006a50145534035800e10cc21884130082235c1c393850f5e440400f80351b7e02567e78adc80e3001c064804122060e1c0388095189a25f458480dd082610c421993850f5e440400f80351b7e3f3c6244095a2060e1c04a8cc30eee03fc00380c9012a440c0388b2b139201041c38413086210cc9c287af2202007c01a8dbf1f9e32fa04ad103019201c40639581012903761c3840b20ea1ddc06e4095966619cc04a40c783ee031c5998b2d0eee111c20983dd17e2247459782810eda29f207fc40b20ea03761ee83c480e30104016807102a23ccc5ab407180820374a8f80711e6652b4a678cbc81bb31347998cc2819300b45bf80c916620374a8f8cc681bb440ca6a40cf8d9a0032064c0411896330456f80c783ee0266948907a812b1b0c596408b87ba2b82038c6c3188d018e0039108808354cc881802d17022b840208c1506ee453c038404180c6083402040858d82332203cc02d115a2e02031cb33005a2e04020806302d63322031c259120e) (q (ReplayFast.packedGroup 6 0x9968818c0484c7440c5814261a206308212fd1031735096e8818c0e84a7440c4b54249a2062c02123d103158908fe8818abc8477440c57b4237a2062aca11ad103157108c68818cba843f440c4df4069a2061dbc3cc841300da01a2102c405234d08062d8803483e70e1c07e41ef810e5b720f6c08729f907a63738f2d1e8e1dfa0eec66906de038407882d5207d075699980348327184401a417d8dea14cc70c852e82c3021c1ed816102f9046616c86a0818b0d4c16a92a119424c6a024c01f0dea541c024869d015a3fd2041c6e724720e1c041811d0afe04140c74099842e0562049c0d9001901eeb6d947680bb122c00640458e7219ea00ac05d002a011460e81e917c64a3c02e801500f6411462d407b95d607548a7807a80bb0174034407b808a30748758cb480bb011460e81d506ee017404c8aeb276e077202ec05d229e580c01a800d19a6011460e801518b632d410f8e652a362bacaac8cde80bb5b6c0228be3023200d403d826f0d96011460e805d19bd01ee0228c1d17c6108c2db8fb526010116022802d01890116034802d002a316c02292d92c0600d4022914f196a16a400a8c5b04262e2c1058be30ede01ea022c01518b6082c5f1803515d6024c8a79603034632d42d48cdf196a2e2c3b78fdd0f2e011410f4093802a316c4f7898680f70dd401a801518b6334ca4c87970e8a104c37b865907d6532c36c401583aa01ec0f88093229e32d400a8aeb0326574c0ef407b802a2bac8a78cb5029201ec1024093802a2bac8a78cb50292024c59d844119a61aac096419381262cec550820519be02a4a02807917c5024e102801515d6064c1004015840a1104049801503e607bc98f821500d10056102809301ba337c59d834308821114054841317c60e1c205801503d908162208bf3183a10b45e08aea83bf47ec365856c825b529c82440c580d202645758b8b025a316c9db8cb50292082c062412d825a0814550802d1716077c76692a517c501ee7668be300f6111a0efc09903bd0816102841d17c60e1c20993a91541081604c8cd322962baa0eecfc1196904b62208bf3183a04b466995f703060772096c09925b62baa04cc09918b600b45c5812d183a2fcc216412d8132316cab58092813308c41028069046a2f8c04c90c113de3b74230812c846b08c404c88b70b263072118c7a90082026496c8068813308146698099183a06648f78068840b00b4102420d842626e2102cb8b13de01a42db820503c23072102c21306ba0fac22f841324e64772100d14f196907a60188c5a813302645f1876f084618cc1fa91e107c60bb204cc0991541064644991d081332cec1fa83d117160ddc8e8819118b62fcc04c844483230f6c109941d2c2e05a409b40938126334c0f4820116761e6ca02954723d9024e0c8820113de024c8ac8e2483232f8c016876f0402334ca4c8201088200d4a2385b70c2e06443074201a29e104c2208bf3083a2f8c1c3840b03063c6c01a8cd303d2454c65a411f823e1dfa0c8ccd318b62e2c0c18191006a06649498c1c8323186ca989498802b010462d87130f5650140cc8035032206540c189ef082610745f183b105c250dc7e28cb522a6185c00a8aa083e707b4ab586f5016a316c0c8819513de00b45c5923109462f8c20983b105a61a720f6c1ed0f1e01ac0f6878f2ad600d406e8cdf18b606440ca8183167650141a18413083a38cc5f181f107621b54a3c8cb50cae454c2ae94ba83df07b40f780dd19bd07be62d81ef17c602a40ea41ef98b61e3c1c3840b082650140358b3a83db04a462d81ef03da104c20e840b070e2f8a0f7c129027e337c62d8c9b2ad600d44f78183032a06448a78cb50b5218149a6914d167650141a18413083a1e545f1871b0762146407741ed827e337c0948c5b280a4a0c59d41e98c66185c9b5960283c3066416d8389081a28ac5f692f8808b1be402241df95d605249db8cb483bb47740eac02d1715074637a812883970c14283800c80a301448e84007800e0b1a0e0c007059506f600394068377001c6df406b800e01aa0d9c00703d9068e00388d28343001c3ee419d800e21c20cdc00711b1063e0038e048317001c0ef4189800e1cb20c3c007226505fe0038e3e82f7001caa04177800e19b20bac0071a7905ce00395a682b3001cac44157800e58a20a7c0072c9d051600392e0827f001c9c94135800e56a2098c0072a2104b600394888257001ca404129800e445a090c0072639047e003927a8207001c32640ff800e1e4a07ec0070eb5033600387551fd9031e374923920f60b6c97a86dc816347e404cc2e92b2d01b61f5806c810b001cabf40498c4e066c1d14035809202c401a8099000e03fc00680b1006a012404285690ade30cc62287a1252d02160588035018e021462540c7816200d402494c90d723122058d533009102663648c4a806b00b401a809901fa2dea04cc02d013102760e095f50611026601a80490d922dfc04c86f90139026601a8049013a1db4164803501322d1402486c916fe0f747e780490eee00d42098417123a2d3204cc02d006a02145bf80992ac22bca04cc02d006a02645a6808516fe0b9c3b7949d10e502661d2844105f500d601a8061013100d602486c900921b3402480b1018e549401a8cc1013200348a780d9194900d605880c70132) (ReplayFast.packedGroup 6 0xa2a196c043065a1b0400a8339011a0b240f893d106e214942ae9016811302240fd4339808608ec196833903f60e0c0f8834312c219421c1c0431c6608ea19cd0ef065b054419681d50c3640243028e7714150cb60c18193008608ec11b815103ee0cb471981fa865b08dc0fb93b922521b0436586b7002a0044787803e801b13c400643018982003217ec4db00190be6270800c8537137c006429389c60032133c4e50019092e274800c848b13ac00642438ade0032107c4dd00190786276800c83b317cc00641d18c0218c20d9c601087100d63078034834b184c01a41a18c4a00d20ccc62d006905f6317803482ef188c01a416d833200d20adc5b70069053e8008338812f03cc04b4017848a005a082c6e70209046691c9150815f114c9f6409781d2083a00bc293002d01d67a684b480cb025c57240498ce6140a021c04303f601d437b8049001258da024c04303f61bbc0a7828d051602bc0a88065006a012420b80d90f35019620b8065293102be021817503f501d602181fb00ea05d40a8407580ea00d402181fb029e0a341208413083a105cb528287093a0a2a03ac049008607ec0a780ae8093010c0fd86ef06021cec3658383229e003409f82c9141649440a84043808601d400a83010dd20464024866902da00340ad82c901120cb471b871705161574b6385a50a6605f4143805903b105b635d80488233046404488c682331ba40218015059204640ad800c82330b24374811901db1bdc076411980ea0c040f0828b023202142ef815082330a34ac6809d8d7600fa03ac09d0dd201d4076c6f9071501d608c815101da0a340e882c900ea0122076c09d07623f3c076803e813b027402440af851a0ec43cc409d8dee1c3438786690dd204640a883bb05165b1c14381a10c2e027411b82fd0dbe0b149d68176813b19a409a828b0dd204640a88301010a4d9ca08828d02da105c8fc833b04ce027405781b283431e741d88177810a0a3208cc0350602186ca2f803f0cd2172c37b82410f2e104c1d8873b0ede0a341dd83b9050e04d408c816d200d04665ce84391455022637b86f9004e00fa03ac93d00e90126021801505ce0bfc01f876d0cb61be4a64868f1f9e517c38c831f03b60ec41214043ab020a2c02186c1011204640fd4043a29e010c02482c902ee1b040fd417782a20a2c0bb81a117f20a1a0d0c1511ed2185c440945f077a2d820bbca0b1f0611dc44040438d82010a032c0650eda00fa021c1fb006a010c0a8828b010a0466146958d068d012636086631fb60a5c0fd95810092054402180350232069417c925f02720682024c2970602560414586631fb608dc0448049051a0bf420b83fd058a4ac2024c6e7034a38dc99b804881b3185c30d81d481230a2c06c800d0dce0c0404880350c363994af3945f046e0a1c01f8f291f0643041eb829a81230b9c048803f08ee517a048c669012241f40108033049605da1e2c6b300290f0e1bb929307f609bc209954e8777560c4d0866908263f3c01f43b9846e186c87283b90515010e1dd83b9229e010c50543bb852e0b241e1914f1415010e2d483bb052e0b24a06804287875034006861b077f517c1dec6b1007d0eee145861b21ca08da1dcc3b9051a186c16d86e9017a01c4a718286877308dc0fb861b12520b2437a82db00e20ec412043b5a5960a1a1d8c413082e4574145907b050d03b635980150d76003407683b1127a0b221d8c1d111860542076c0ed05160a3420b914f1416123c1fb43afa96a05421d6c6c500290eae76682ce87533b3416443a388fe0e7e874800c833f0964a5586f7033e5b0a1c5d33d007d012608c80490071032e065823e87130a04211825a8217042c0a8438581163c3a1c0cf6700190dc6246800c86df0ddc1ba825e86cf3b341244365859209641654009a29e00221b1d28511bd002616d86ef0012495a185c56700190026016800905b605d420986c1002a4bec7c9803f0eda196c128867b0f361e6418586170dee4f149af80350cde480c98d4009ad3e00220dbc413070e103c2228183048e0c0c0db40098d9600241b0c6c1002900260068009006a0b6c0ba814f1f2600fc209865b0ce619dc2478005002a545c18c914b27050d5e483803e86ab133c8614353868603221a8c1f702590d3e3b68346845f1b04a8f8014838710743b7822f047a0dd40e1879886933f3c1a3c6b3007d0d1617a80d086832d94068433fa2065bd200ad1030029077e88181de80e3440c03840a1a2060282199d10306ad04968818124811b440c046414da2060532195d10307f104de88181368177440c05d42fda2060bf2039d10300e50ca68818a1c813f440c04f40d5a206035203bd10300ed0c968818c00851f440c1474323a2060efa190d1032ad10c5e8818f10862b440c7eb430fa2062de2185d103079d0c268818ec284f7440c13d4305a2061132181d1032db10c06881892c85ff440c49342fba206242a178d10313890bb688189fe85bf440c5fb42dda2063152169d10319290b3e8818bbe8597440c58e42c9a2062dc2163d10318710ae68818c9e856f440c4d642ada2062b42152d10315dd0a868818aaa851b440c5ae428ba2062d42143d10316910a0e8818ba88503440c5e5427fa2062ca213ed103167d09de8818b3884df440c586426ba206243a134d10317b9))) (q (ReplayFast.packedGroup 6 0x194a7d419d805a0a32029c065034a06740ca818d04de014c06e827d005a08ec13581f30f1e07a41658241002a0184124877d229e020c23f8f0f007e0bd419442418cc65ae434284b100724ff400b82e329b907a6137802d047602a4124914f03d2080600a86b30d8a00fc06f94c883e709bc06e827d005a08ec07f80410dca0b2c05480150492453c0f4c26b04fe1244787832908a200fa0d2c065031a09bc02980dd04fa00b411d8037004619bc13580a904920e1c0ac401b80363d6a0cec06500a6567c194418d8186014e0328277031a067430d8053229e09fc0d0818322a50676032914f031a1b9c16586e30dca005413f849104fa09dc5888646831b05b40ad81a480f35234a3e81e504da0d62029c06500a61eac13b878f01ca06340689215007e01e49e2418d80ca1b0400a819d04dd014e032826f04ee01040f480e50c36014ca23824880a7019402080530dee0804032804103d24d74082826f0d82005403d81e280a7019402081e926ba0414165827700a60c1418586c10d6a005444a803e80a70e1c02081e926ba041403282cb04de1b7473a8015031a01ec02983a1047507a603282cb04de1b8c3728305031b019400a818d033b0924030802d04750636032827704fa0e1c0ce818d293e265c01f419d80ca005413e844104fe1244a64803f0ef619a40f985a70b9209ac2288a1880f7019422085c101ca16a403782cb00c24fa4194824907b601ec032813f042a29ec0ce406f848201bc209834080df0b8412c844100821e3c072824101d2104c1a08185073602542e381e900de161c17b43258cb21ce41db42e184b24ef40cb82ce8483096422080e5277a090417080ed05ed0b8609f94050499090607283870682111c0f880d10482103c0c191530c2e1b7c3aa937c84830b142028e8913310416032827f005a282c1708231020a00fc120812906320d0c192801504b24ef4140838713e20194a02827e864b0d1c082c06504fe0b84118876d0df2041409494ab06310b86032827f005a282c072813f0d82001400a861b064a554ca8c42418cd20394002861b0db21bdc3cb879d2d4a1dbc209818325960a02082c00501ca186ca2e40ed8c36090482e91ce815703b40d0806501da0b8407f81e301d21eac360801506e209dc002825905ee06141c3847f012a102c055810506f90dc6076837087175b6c0ec437181fe1eac07480e501a2548c1ac83710cde524a192c06501ca09fca8c83730e7a359420540ed81fe078c03280e5030603b43d586c1002a0c941c5827f2a32186c8b1438ba0120392192c277000a09640c2847f24b20252076c1e300ca039405e812b01da035c13480050ede0dd42d4874501a219641f582130db21b7c37b82e313ee142422f40ed8256060c072838b01ca186c05e832505021dbc0768796864b543c07241e3805a0394505815103c603fc3d5950f034103960b680e483c700b40a88a0b03c6060c804816c83c71b0400a802d02a2282c072861b0b52078c164830f064a55647c185c8864b00b40a88a0b051a4fa40ec8f83288e5b6c14341e3805a054430d8a0b1e521b2c0ec41a1834206fc07f80f325c6115c109840b071e1d643a9875705e648cc36c41a185c203a410381be81d34ec418d40e58342036c07280e701d2009419281292a91068607f81e303420f443ac840b081e0cbc4a143d1806a0f3e32581be834306840c941e383c60c940d285590da10b86170840f081a1d5c92341e3837e0c940f19260840f081c53a43cd84de218c14643cb84ee218c0a8420184fa0c1438b418da86605b4100835903190f2600a8863007d0ef618c823101520a021ddd0d921c2180c7e14065a5061ba416d80650dbd0e2e30d915304610db60ad817d00690dae01680428333186c06b417d82fa0664aa44369871642aa192c16d03250bde16e806104d10bce07980e301d2181a178c6b300e5088603691e681930e6cb0980c883db02243cb408d846e02340dc41af812a0052064c36f072d025ea5b81fa8093012453c406d818600b48a7806d044255f405f406daafa00b403680970516030c016914f006202ec211876f2a6e027a04bc09700da030c0a4823f018600b48a780bf14c60c940f680310176108caf8876f058a1e6437b8975002a0254a3d406d805a453c06180bf21c60cec03684290856104c1b68323017a02ec04b81ed0f521dbc3cd87990c2e1bdc37c809f007e05247c7971d01920ab204bd14f018600b405f8a63064a07b4178938307760cec1b583690646025c05e806d01764be403486f721b60b4c06f83e11e1a0b144ba831c812f453c061802d017e298c1928a0b27060eec1b5833b0f52096c1de81af05ee0bcc12c8097078a17ba1dec0c3005a453c8f0803101750bce19282f305ee0b1412c897500290eee016914f0186438c05f41ed805a030c8a786cd03da02fa1dcc177249d030e2fe87a901860ed6abe80d0876307ec06f82c885df3b9c83682ef20210e2e85986031f750e0eab982110b450dc61db876d242a00fa19cc2c90d82002c00a409f836a0a3419680430672390c04681b5051a493c8a7809e867306d49ca828c865b1b9c09441b5808608ec0da81fb280a010c11d81b503f60d0c19c808d05e60b142098417083a0a2c4e68286836b010c19c808d046e0cb40da84470306104c20b841d076a) (q (ReplayFast.packedGroup 6 0x3f41cd825104b200542cb847f208e1acc01f86f928be186c0028069050103f603c8027008202361cd8259002a0d3c12c808d0029030635986c50612041203cc0270082453c13f824906ea1dbc060807901fa1be401f8f8b0d7651da07ec2490ede1e5c077c61703a9030613f85a90e8a411c1cc847f04a219d404fc597002902360ea861723e1009e020914f062e453c036833f072602ec3b7802701b21e5a044c2d302920ab2013d14f0dee1be401f86bb0d660054a3d80270639010601680410d6e453c505803f0d820e1400a4041811a07ec077914f141608dc11d804102a2034410582870ede0224a2f803f0d76076407e863c811303440f881fb0c720304044809f1e1a0b22060c7990e3a104c3b9409f83f6022418782c901820052020d14f01de01e40208617013d01e60bb924f0769010603687a91416411c02080790591023607781030f5201b4020808c820703bc0a880d902050416a64803e820707ec8a78a0b125218fc1648f8303da082c3b7828681df453c14681b50c2e282c11b823b288e0a1c1c3810303f63ccc1a194051c6604bc209817722a6060c0d680ef284d040e8a781b50c2e282c11b80d1020607c40fb81510d8205dc00a95d322a616a416481ab1049040e2238413275103fea8e801481fb054412181fa81930d7406440e987560b22072d46b0029037e13b801502a222b408340dd915a0052048c1fb04760244b06828c812308ec1fa81fb065a05448a78091141502aeaf896c7058a01c204bc1fb013e010c11d94050bfa0a32041c5150672027c36080830516005437181a3051a051c33b407b9d3a005203cc51514160c3c19c805d002a0efc0fd406f830605b4974828a80770074372801a804708fc0a4825a8037453c00d81290156008a01cc1d922f5008e012801b0252008c184801d01ca453c08281a10306454c73a86f70e2e0662011c6c50039006e00e8663004a008c072914f020a03a401c817905061dbc1db82dd01a2085475f86c500360b1c02e80df2ab6149200dc66304821acc250801a807303948a78105004a008c2d48039049a070c14c4039803a014c019c6b303490096360801c80470e1c011840b082600749718025088e07c43318387004603a400e813502621accb5c86852c460d640c44025869205e2011c01d017a4b741028340803b453c016801d01ca020c0298015020a00e401183250cf609640f14023803a0414016803b00460054187849100f60b1a00ec02d00a60054011803b004a008400e80650dc600cc00a810300f100ce2d78194804b008c01680330dc6009401d8053008b040c00a403380ca008c0168083004a19a401d8053002a0394019837304321adc3d5935d020a078c01c849104b201141db403381d200cc0bf8025804a09441ab8014804b00fc0118015005a025c371802501ca00cc06e81050b521db449d803920120dcc0d840398106008c00a805305ba01bc0a84033806600dc338803881bb008c012947c812f0374a19838d012d037601195ef0412025e0328023005a00fc041803b00a6005404b90ff079a0f2c06e89072a060d9206ed54d03f5025e0168065002a00fc32d803b012e0c8413d867a812f008c01f8083007600540298863051a0b241a183ae80f300fc1e680790686241c12c809680f307ec13d92188077020c06e80230106010437387ab01d216bc8e0803b0e5201e47d98033219d00ee8e090cf03ca3ec2011c0d1010602f422081a907d6453caac821301ba03f400f8023007601f40f7813700ea0c242cd831d1efa3fdc86e8d591ce103f6041914f00a603fc33780fd0342078c36f840702f60f2207ec0ff0b7219bc10983eb0f1e118c0df8413080a100ca1c80fd0dee1d9207fc61504260faca4980330ce200e4a8482b50556093a06ec6e70155020e061802d01061b9c06e806500a6005407f803f0207547c0fd828d0d76040a07fc0150d0e0f3443181e88017002c0c24083805a020c10d80fe810700b400a80e9027e014c0f98125020a01bc0fd834303d207e4a268287070e1dec08e940501064414209811e824b04fc0f9801500a6089c092826d25ca0932136d4ab033e066e37c803e824b03a402981fb050e52748ae803f21f61bdc09286690aba3804171948d0335089e00a813f03e6014c8c881e9232200fc431805283e704a414680152a3e014a07fc13f02520194029801503e60964190828d1c6607c407f41f3825204fc02981f303f60a341a18bbc83e704a409f8053072a1d0411382b9058e01ec08295290baa1d540f94227830a11fc24885d70209086e3ab821b080e1b7a10dc1bf042a03420cac4ab032908661648365072900e601c82e30dbd03fe01680fe8413005c1274195aa9a07ec1468103876243ea07fc0dd025203fc0ca810300a600541048259229e041403d818509220b1a104c1fb051a07ce5c194aa83d307ec0d2d4ad007d040eaf7801500ca196433486a5007e41448a783a1020a0f3403d830f0ced03fe0d280ff079e06940818129081e102c19795ef01ba1944104936703d21b5c2ad84cf05a107a617981e90816103c197843d06b257bc0ac4103820606fa0d2c1a5081e1b54369878f08160cbcaf780dd037e086410d8209087a193c2c1822724b61b3a0d2c40f08160cbcaf781bf26ce19242aa81a503d3543440981ca834b) (ReplayFast.packedGroup 6 0x1bdc37c92c526e200fa041c27500de10b4012407b832209f2037c025003a01bc1304079833e0f12037c2df0152097a012c025007600b41454025805a009202dc76f0f321bdcaf882c52bc50096021828d050e00740fd8415280a08ea00ec02d0116037400e807902a2020c012828b00b60a1caf3944700de038202dc04304760a2c0a8841714160bfcaea91f903e204240fa833d01a2240c3608b61002a01ec2e7849b0c3a012c12a805a81070544021823700164b6c145407981ba00b400e80790106022c05291d100f20fd413a808301ba00748ee92c523ce111c22282e904ee0924af38f9b271502961bb91d1014a02c413f40a581a20fd4b6d86c101be4744360801504ae479c0a1804b06ee076432385c92a3216ac17d83c302aa57543ff922480f3020c06e801d01160294012825b020e098c06880f9071617243a18078814b020c005808b0206096a041c01d0116020c06a80a4820747ec11f40f984be09d4a23915d1d9a4e2c11e944d088e18740a1834c814b0024052810681ab045406e40a58d961b040ec917f0029020e00480a501b9007606e802d003a282c041827f0012029608a825a810700740168a0b0d820054045947a803b0374045802d003a0294145841701060b242c6828b082e1e94360807b0c2e06d47fe80d081071b04041861700f50296021800a803b037400e83f50c66022c389841701aa4a4c0c18103029203e405241038b9a411c2d3873b2a6e00d206ac6c1002a18cc38981a923a20964052c3772baa47e4949959702120724188834b2d3607f200ec6c1002a022c06a801d02ea098c36080a481ab022c01691fb030a08fc12c800901a9037608186c1002a037416f802d051a474412c817504dd040e18c808b0d8200543658c2722fd0376004800a814b51ec00a408b805a022c14680dd04de002416f80a50116037413783190206047416340dd811600b4146811f004a037416f411f805a022c14682e701d30c6412390eb00160b7a045c02d01d20094045825b1416045413f80dd8d82037208ec49106c1040e23f829727de06ba07ec0d10c660e541b9873d06de0f6c9c395a50826572c14a9499234a0db207cc23f01760ddc05840e9811603a4016938314162f04075c00b04b503a601680090086022c12d8bc12705022e360808b0029039614095e70009038630b819281b702f400940c784a202ee8e88023073502e619f8290815f43ac15240ad89220eb2052c30323cd01ce00a831d22fd01a607180e101b6081cb884057849a0106191918a807b594c004401f8d760762004c01300122682009c01f1c4a1a54158801f1c4a004c34a803d2b060a7cb1d403d803e1a540098387270a04cc138803c803f004c16d907b0dd2019404d801f06fe010405980a506c65ab419d81b680830194009801f070e4e1416d907b0dd20c6cac0803d027604cc36f874f2c76010405696730dba154c02b813701f2174c0b0818e80af0aa415189d6808338843fc8136807b1ba41c8401f80260b6ca2b86e90636019401e801f008202e4071943a80831ba418d8013007a0e1c9c2813b20f60ecc16d80ad2ce6031c36e8557273d00f616d8041007a328425e404180ca0b6c37495830d4a029415e96ac80270b6c37480130eda4bc401f401380262684ab980652b020b6c374831b002a01044eb96ad04a2015c65093fd04460d5a020c0131342084420982db17be1d5c46581fe8027268434a8e25015e4f640f582b3056204da007c085001700ec8a780410032003c00580130dda04a403486c101ca0052034c6c1002a453c1248235265a0a02009c00f0d82005400c80410726453c009806901ca02ec140807309220e643a0867a81cb0dd4030839304de0c0c4d9406987260b3c1b293bc8027003c005801900820e4c03680e90d82453c00982a104fe40841244013802a453c12c80690e820dd4009828080d3005412c806d0731002e00780190082453c03480e501d61b0400a80fd020609fc12c800a820712440cb8259062e09dc365839e81fb0e4c04483a881d7003c095806881cb08d414080e502560b3a072c249283e07c4aa280d080d3453c0208393003201a405d823504d20a0c1a8824880d3003c020914f06ea01a418b8079aa320d82034cecd0081013e2d483250e89009e1cc82510d8a0e8c2cb400f801e0064126914f00820c547664019801e01041c9914f00320c5c1178322803302f41c38019054209bc013804f04ee03449dd9386809f453c020800f0efa02f400c802704fe0a8413e826b070e1b0406881692a02077c0b28141052a436c07b402787b6034200cc00f00820064013914f05da08c4152932d002a03441c3877d02d20f6c17a8141273a062cb39862906aa5ce486140198032009e36080e480330a940bc80d701d604b2007c04f0032009c1c38041072601a4020839b0032009c1c38041229e094412c821d002a379c331859702b211fc33f80591f120cac0074069a29e02fc181816907b6576ca02404f817a009a00cd14f00820c5c13f82fb072603541cb839b1f1611fc027874106f20dec1288597002a025424486bb003200fc425945f2c8a3db2013c041004e01a412480a904dd01a6020802700d201e407e914f05024cb400a40fd80660a0a03cc393229e02a41818ecc80d308d40548246804f009c020914f00f2)))) (q (q (ReplayFast.packedGroup 6 0x44c5e0844715fa112c5ca841306760b6c05140258d860022011c6cd0011007ea998008803b53642cd401b84524b0479140198032006c7318245218d006e107829b1ccd006685f8e6104ce42ea00ac2cd12c9004e0c581872c35003e16b820f2b39003635c800880171b24004d14f005a0034007871300260024005828b00320054048830f1e1e00fc00d828707aa00c435d814c803700340078713002a004c005828b141602441878f0f007e108c94786170d76025c5b08072803300b4006828b001e00240b586e501560a1a009c36b001b006c009801f04c600241ae8019020e003c12d800d047e008c00e82512e5e026c0dc81f101a20fac22f84131f9e014200fc00d0012002c05e800f05b61ba400f828f00e21dbc3cc84131341007e004800b017a032200dc2e70016006c00ec01304b600347db823e8037004c00c8107001e0e4c19986c5003900660048085003200c40044019801201b41b3801301d60e4c0078019001201b400983b500160ee41b7825f0b52411c1cc916d08fe09441998659008e1a14378826480330034009800b047d004e1bb8013072e0034004806d067d004e0068393002602fc8f340138c660fd400d80130712039414091dd02b60062009c00f0026007c13f401b8026003c00690eb0542006c00fd1d104b25b6c00a801d8486007200dc00f001a004c87582a1046a1dbcaf38423011a022c02d8088802700241ae80130dea409c00d8015003e021c0b386bb007e241c128835f24ce0c3438382d505b203dc05980cd099e5ad200fc01500121bd481382e7001e110407f82430126094438b821f24ce0c3437b815f1c020b6401c80b3007e03340dd401b801e1acc362803f04865322009c00f0c661c4c060800d07ea031c00a800905ce003c220801305a60adc049815f0139004e007800906ba0054319856b002600241f5800f0e265b6c0a640138dd20c9c03f8038801b0034032801304b600240428107001e009400d94c9007e007c06c863c804b0034004820d01a1004e49a800d00120d7495082c507fe060c0df821301a1003600480131312003200ec6b3020a003a006c02506ee007400780130352002422086e502d600d41218039004e07640a580330c7a191412881cf2402165c23f800c8073003c0558280806b02ac1344033a3a2009600e800f0076096c08381d9048618f401c80ee803b1b14009401b820e15ac132401381fe0024061801504b209fc004827701a20fac10993910125003e00781a30011003e007800b01b60934009801b007a0944016804103f5003e14c8261046202bc1188009001e035c0688213003a080c0ea401d84c2003c11880090026185c947824d01ae034403482131042080c0be400f8012003c130802d044207ea009c009002605ac00e4013801200b411882b903f601e406883eb0026021400e8f89029a2b4c191401d801200b411881fb0026021406b86e905ce09341ba876f009e056c00e8261031a00f41288056803b478400cd28f0306185c01a4013805a07ec005826106ee004c00a83210729004e0058261001205ac1ad824c8013007400482990032009400e8009062a479c009826080330074012800905320c548f3800b04c10026004801900860094074401980860e4c0128009060600748f3801305bd00260128043008a006400480ba80330094022804323a200cc0548fb707360a3c00c823e808b00cc012804304a2011400582510726014c87591fb04c611fc2cb833280a708fcb0682a0808b010c01280090dd2032c0218009006601140a48fc121d63e243a1826508fe209404f4045808600cc0a486e91f12011423f8597002a02542c3852e808b05240048025072609e405c4033808a010c0129383003a004c13f8113006501160218393008a096a021c19d005a00940da8617008608eca2f9447007e0a1ca02960d08260a2ca3280d080a300fc35986bb01260052022c319004a4e0c5e08a0a804b00b4037805100a60094131823b00ee10b2012c01d008a0094374806b0f560d1401f945f0c2e034410a8169225a20447ad406f80a2014c00e804504de0b7c01680d1051a474412886e900d61eacacf818307fe0b1418380710a110146173800b00de01441638045033a0b7c8e88259040100ce019801480df00ec022802500a20d0c222841700de099203cc0ad00b901be06896db06a50146022806f005a014403c828d2c1a08ea03cc06f003a0344373831b00f200948e882510b2e45c42588663013101e603780510dce009400a807904b209fc13780d12db6051c04a867680f347440374051805a01bc028804280df00b4022806f0036098c00d82df05160694373807880df011414b801500de00fc37c890704a214244a7406f80360a2c129806f01fa041c0ee81f926ce26e2037c01b23520b7a00dc6e70035011600e8299003a05e401d811104c1009601d8025003a0ef413a801d00de009404180a5008a01ec1264045803a00941b7806f04ea020c05280b104920d0c224958d2bd200fc0e480450a2a028437382f101da116c1cd404580de0074012839306de09d404180a501620924acb82c52b1a00fc96e8044816309d405480a582f20a0c137876f01160b1c02dc76f00b6066c3cc408b8f321bdc96282c512ea250400a408384ea00740378025010605e4141876f0f32) (q (ReplayFast.packedGroup 6 0x1c161833b0076107403581d9014a3c3c02d403b8e3e00ea054c07f0bd1022601b80250046453c80280790aba0be40f08041057601fc03e8f85253611a47bb8f45027a4032020c0f31caa15540ea80410b85013601b803d00f2025c04c914f01ea008c012800d213e424cab284b5053a000418f80890f1e02a40b88e5b0156004c04690a7009a4a1a055c023229e009425a80370a72002c8928529216e03ec77440a980de453c01180251ef6074c1199013037a4cac4ca40a1a132133472a408d85f20a4c72d408382a2090c5c640378046002c01b803d20bd015e10782671ca500de01b8023001a002c0098091022e05c415f82bb055e0004041906f20263dec7a5810d0466023426b806f011204840e9878f2cba424c96f8056811b3dec009800d00160cd485392b91ea614f4849891b252a4162041c01301061e3c03a408380460be40068091055e000401b81710016020c95c8f53011a02cc8298f771eb23d12046c00b001a008c046822502b9020e01182f90022003404882af00020aec15f803702e201f408b802500ae020c8a7929b09ae3d0c8458f75201611a409e408381660c7c041408d8046003426b806f2cba0482041c0b31eee42a47a29069074e075c2a080b680af3c5436e403780460034005806f007a01d482f80570f1e020c0098037011a0abc048c0911cb6092c149909f2556429a048c01103c20be472992ab1ca90236055803f015e015c011800b050a0f9a01fc3c707820e1c04640378046002c01e905f002602ac02b800d229e00940508037053a024401f4037806e135c05440a18022028454b8f0f1529028612181d9151100fe01f891b212602841218a42807f01ec01f40b7821a0b92059d08d05f2424a054c0a903960aec01282c1055e093c03280b3003e01d4042909e805f3fa417c8fe2804300dc01780210efd02ce05990c721960bf485f40b38166431410790bc8167004417c90ba81530094ab24085815207640424087801e422a00fc085012a021a00ac01f002902c600f8382815f007c0a740ad803e2fd2004c123001102ae00f90008153040400440a5803e054a00bc01f002d028e11580088143007c51e409f803e298204ec01f147d026e52880088133007c1084097803e5aa2048c01f29b5023600f95928117007c96040899e9e0022043c01f1731021600f8ab48107007c48a4081acf2002203fc01f244d01ee00f957280f3007caca40779e4a002203ad39b001101ce3c4800880e31ddc004406f8eea0022036c01f18a101ae00f831880d3007c61b4067803e2b0a032c01f086d018e00f8c5880b7007c6274057803e08a202ac01f14cd014e00f8b5a80a3007c532404f803e315a025c01f18b9012600f8ba6808f007c5854045803e314a013c02715ad010e1f88008807f007c990403b97ca3c3c5f0402b812a3c3a009c0090d9a002435c8009216200ec015914f007e3964122909d255603cc2aa877503aa0da402085bb02c604e4009404180124e6c3c796932bb214cc8c6403f801200ac01d939b0d921e3c040807d007e010436c831b0d4a058c11240418aae1c4201fc0090076039c07880f509ae3d3c23d878f0c0d00ae858803b214a099c72c82bf20da00fc15782bb00024044855804100561c140219091066e0cbc85a90570d165c02015c009214a42c41338e5900761b0c15782bb2022083c84e90ab008203d4078846f021e0afc02a802d074a00ac967914f0eea051425d8759219a179c0e8926102da101c05b402b800208cc03381711ef2132c7a48127066e012c0d390b5102a00aa020c01f2162099c72c803b008a0e94020817127ba132a020c01f008a0e942a190b104ce396415f906d00020c4c01d8fe7021201047bc84cb230210f40f38fba8083007c084854304660c4c03389e121220104175802b0e2d011600f90b104ce396415f906d00020c4c01d87051032205c89b8043212201147f381092daa1cc47bc81c713c257ec21d404582e23de45638f48808711bc189804102123f9c0b88f79027a3d22020d175102e150c39882a7039a3de40b88fe6807f002485882671cb21b2415f8ed91dce41b4033803b0576404417782af00020c4c119972904ba52840158301216a00fc198833720ae424411c841b103d00fe00f83a500020c4c38893cd042242cc84884cb03b605c491084431fcd00ee00490b1001a00ec8528267041e396484e9003099a0afc77386c9055e0aec1ce906d0002404445c90b48077002400f803b007e396480189191f5500fe004801f001a453c01d90b1048a4274955847301c603cc48c822d1a7201d201dc01f00763f9c858802d005200f48a782891e920764503403d9232002201dc01f00122464114403980c60122013c009003e00e40138319004a2f141ee86c9123232cc0028f3316461ae46588fcf082641ec5d24039804e00e4012801f00120c6420e86b91f9e32c201cc0090d9200243618cb2804f00b40048027000a24641ee8009004e001401c8877005100e600f8009004e001418c887700c228e201ac01f063201845e38381176d00ce1ee8008804f00b4005801f063207dc0198ea9004d00ce00f831903ee18cc01880328037007c00d40338012007c18c95d5088e3034209838707ba4e1c00dca0d003500c600f8009063207dc0674027803e0c640fb8bc91686) (ReplayFast.packedGroup 5 0x2ddc6598637277a218c84a8251164e0d7c891401780060024005803d0002004c0588011004a00b40ec815100c23342008c41d212500268a7800b004a00345f08be500562f22001c03d0016012400080130162453c00580450002004c2cd800d00960094031802d00a6001c035886303b20254b1e804721261724033801701590006012800d001600248a78023007a00040018011000a00bc015805a805f10740158bd68023008c121830b00160034004803d0002000c8a78007004a00b400880690092018c029806b015a218c0ec80952c7a17240238067002f16a40b6931e8023008c121800b001200048a78025083a2f840498bc8800700440528243083a2f92000c03d005a008c004855d000e0034005802f010600440008efd19aa000c5ec40018016003400480230aba01ec04c80172572024400082bf057600d4b73833526ee0be482990692e02403201ac00d0046002404c806500ea1e3c037803a805f01d43c7802300de00240068035006e019404c802f0077135c23d847902ad00be005800d0012026495c8017007a008c003802513d600bc17c943f19a100de03a878f0046003400580370166135c23d8f5a806f00d401e855d000e009400580370aae15547f7893119a100de01180b2806b008c01b830b229e00f401a80750f1e00242ae8007001a002c77e8099002e4ae401792ab0a5e324c63381d9213d00be4f5863b005d00de8a78023007a00d40058009005a0544022806117b500d6121802b0009005e03280171d450046025824300d90026012800d004601dc3c7855d000e453c051800908fe12d40088091011a038c01a8059253602840f090a6806b008c2ae802500ee1e3c004914f0a6612d2008c0810a65002600380a30046002c03b809b0aba004404086eb07cd001e01b8007013603d4004962500f1004601a801103c2394a01ad09f0496396a004c071055e01fc01f4007806e03d4006800b000e11fc0048f5d1d4e00d40094009800e11fc01b803d012e0264011800b0012166c99786e70db238047648eb10ce2017a004c0070026002401ac023229e00f4003803b002200dc04c8025001a002c016808f006a027c849403b80ba0c2c0024035812a00d2004c47f0b49001e01e80370132008c005804d000e002400991250a9e4264054805680130be484c85570aaa4282003c023229e00f4026803700f202640129005000e002400980b305f20784943807d0081002601b80f5001a0094011914f2aca0a7425a803d0132154c2a78529014e01fc0048f84800f00dc07a800d004a008c8a79565053a000401e804d0016022400991250a9e02a4037930f0eb2))) (q (ReplayFast.packedGroup 4 0x85c00840158012453c001809b001a002c66a8015196d00460b49539221a05ca004c00129920024001809b229e0034657800b004a01dc00080130b361e3ca288007005a005c00a815119a2218c59b80c51eba3804951801102d226e400d4017804e2ddc6598863164e104405a8ed518190056012800d0016000c03b878f01360004009800703b23fa400a8017213e004404a8169153d00562cd91150a5200440b481c501150026001809b229e002c00080130b3600940068007005a01aca64804500c6014c0ec809510c63fa484f8047222a00440b489b90115000e0008025001a000c004914f007a01aca64800f80da024c02740098002004c0058009007a02c2004c0010026001c012800d0016453c037803d290a002488a9005002205bc00785e72246046c0c0400fa29e001c01285b91f0a0602004c0750f1e002c0008013007a166ca42806f229e001c01280170012154475881d5210e179c0e095ff001e06cc00a8019057e021a00ac085003e0eea007c759002a008402f40098002004c003800b27ee003c00440178a9e0072008c06f0bc6448c2f44009a116419c2218fe08007000c0008013001a002c01e80b1229e0024008801719aa076465b40178002004c005803d0162001c0018009229e004420e8fdf0b3600940168017000a) (q (ReplayFast.packedGroup 3 0x1a004c00d0002001402840018002002c00440018002008c0074001a29e008c00080250006001400380d3150e096478780391429003e0128003000a00ac04e8fce801300940018005000e290c54f806100a9001e0028028800301cc000400580860002001c0330003008c001809b004a00348a780090002003c03540018012000c04d914f004a00b400580010026166c006800702a20014667951f012a19f459a8f8904a246740854007802a0024001914f004a00340038cb104e600c4a8f8ad502222c9408c8c0a800f0024001809b0016009400680770002004c2cd878f28a2001c0ec8fe903ee024c54e8ae92cc6) (ReplayFast.packedGroup 0 0xb4012800d000600140008a9d000a0004520800900c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38952 : (runProg 6 (evenMask 217) (s38952,get4 s38952 0) p38952).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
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
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h58 h61 h63 h64 h74 h84 h94 h101 h107 h108 h110 h116 h117 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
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
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s38952 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3446,Z7494,(R u1 Z3 1)⟩,⟨(R Z783 u12 12),(R Z4739 u12 12),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1484,Z5529,Z1484,Z1484⟩,⟨Z2295,(R Z6735 u74 74),Z2295,Z2295⟩⟩,⟨⟨(R u84 Z184 84),Z3914,(R Z7714 u108 108),(R u84 Z184 84)⟩,⟨Z917,(R Z4857 u12 12),Z917,Z917⟩,⟨Z1714,Z5690,Z1714,Z1714⟩,⟨(R u116 Z2598 116),(R Z6874 u108 108),(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u7 Z338 7),Z4227,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1118,Z5220,Z1118,Z1118⟩,⟨Z1857,Z6018,Z1857,Z1857⟩,⟨(R u63 Z2843 63),(R (R Z7023 u101 101) u108 108),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R (R Z598 u74 74) u108 108),Z4443,(R (R Z598 u74 74) u108 108),(R (R Z598 u74 74) u108 108)⟩,⟨(R u121 Z1268 121),Z5395,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2059,Z6402,Z2059,Z2059⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),Z7273,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3519,(R Z7561 u108 108),(R u65 Z22 65)⟩,⟨Z803,(R Z4786 u12 12),Z803,Z803⟩,⟨(R u63 Z1563 63),Z5584,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R Z2423 u43 43),Z6772,(R Z2423 u43 43),(R Z2423 u43 43)⟩⟩,⟨⟨Z269,(R Z4011 u12 12),(R Z7745 u28 28),Z269⟩,⟨(R u84 Z998 84),(R Z4892 u12 12),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1744,Z5762,Z1744,Z1744⟩,⟨Z2651,(R Z6896 u74 74),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z370 71),Z4287,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1148 7),Z5270,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z6114 u74 74),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u116 Z2905 116),(R Z7070 u74 74),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z646,Z4506,Z646,Z646⟩,⟨(R (R Z1339 u74 74) u94 94),Z5435,(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2080,Z6482,Z2080,Z2080⟩,⟨(R u126 Z3302 126),Z7313,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3642,Z7605,(R u1 Z38 1)⟩,⟨(R u65 Z845 65),(R Z4808 u12 12),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1606,Z5614,Z1606,Z1606⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z6814 u108 108),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u7 Z302 7),Z4060,Z7775,(R u7 Z302 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z4984,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1771,Z5820,Z1771,Z1771⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6932,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨Z447,Z4340,Z447,Z447⟩,⟨Z1196,Z5315,Z1196,Z1196⟩,⟨(R u7 Z1987 7),Z6234,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2946 57),(R (R Z7128 u28 28) u74 74),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4582,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1388,Z5465,Z1388,Z1388⟩,⟨Z2136,(R Z6566 u28 28),Z2136,Z2136⟩,⟨Z3351,Z7370,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3725,Z7668,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z887 u20 20),(R Z4831 u12 12),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1654 u94 94),Z5650,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u121 Z2535 121),Z6848,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4104,(R Z7812 u108 108),(R u71 Z321 71)⟩,⟨(R u117 Z1064 117),Z5034,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1823,Z5866,Z1823,Z1823⟩,⟨(R (R u117 (R Z2771 u101 101) 117) u125 125),(R Z6993 u28 28),(R (R u117 (R Z2771 u101 101) 117) u125 125),(R (R u117 (R Z2771 u101 101) 117) u125 125)⟩⟩,⟨⟨Z522,Z4396,Z522,Z522⟩,⟨(R u84 Z1221 84),Z5353,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2035,Z6330,Z2035,Z2035⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7176,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z739 71),Z4666,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u84 Z1431 84),Z5496,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u107 Z2233 107),Z6650,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3388,(R Z7445 u28 28),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3471,Z7515,(R u1 Z7 1)⟩,⟨Z788,(R Z4745 u12 12),Z788,Z788⟩,⟨(R (R Z1495 u94 94) u125 125),Z5545,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6743 u74 74),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩⟩,⟨⟨Z189,(R Z3982 u12 12),(R Z7729 u108 108),Z189⟩,⟨(R Z940 u20 20),(R Z4865 u12 12),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1720,Z5696,Z1720,Z1720⟩,⟨Z2626,(R Z6884 u74 74),Z2626,Z2626⟩⟩,⟨⟨(R u7 Z342 7),Z4243,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1126 u94 94),Z5239,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1876,Z6042,Z1876,Z1876⟩,⟨(R u117 Z2855 117),(R Z7037 u74 74),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z620,Z4458,Z620,Z620⟩,⟨(R u121 Z1276 121),Z5401,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2068,Z6418,Z2068,Z2068⟩,⟨(R u116 Z3115 116),(R Z7287 u108 108),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3545,(R Z7584 u108 108),(R u65 Z26 65)⟩,⟨Z807,(R Z4792 u12 12),Z807,Z807⟩,⟨Z1581,Z5592,Z1581,Z1581⟩,⟨(R u107 Z2432 107),(R Z6783 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩⟩,⟨⟨Z287,(R Z4022 u12 12),(R Z7753 u28 28),Z287⟩,⟨(R u84 Z1002 84),Z4932,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1751,Z5768,Z1751,Z1751⟩,⟨Z2658,Z6901,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z392 1),Z4306,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1163 71),Z5275,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1963,(R Z6134 u74 74),Z1963,Z1963⟩,⟨Z2912,(R Z7082 u74 74),Z2912,Z2912⟩⟩,⟨⟨Z652,Z4535,Z652,Z652⟩,⟨Z1359,Z5441,Z1359,Z1359⟩,⟨(R u57 Z2089 57),Z6506,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3306 126),Z7325,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3649,(R Z7623 u108 108),(R u1 Z42 1)⟩,⟨(R u65 Z853 65),(R Z4814 u12 12),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5627,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2489,Z6831,Z2489,Z2489⟩⟩,⟨⟨(R u7 Z307 7),Z4071,(R (R Z7783 u101 101) u108 108),(R u7 Z307 7)⟩,⟨Z1028,Z4995,Z1028,Z1028⟩,⟨(R Z1790 u43 43),Z5826,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6939,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨Z459,Z4350,Z459,Z459⟩,⟨(R Z1203 u20 20),Z5325,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1995 7),(R Z6270 u101 101),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2951 121),(R (R Z7132 u28 28) u74 74),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z707 7),Z4624,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1392,Z5470,Z1392,Z1392⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6582,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3357,(R Z7379 u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3750,(R Z7690 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z892 84),(R Z4836 u12 12),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1659,Z5661,Z1659,Z1659⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6853,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4116,(R (R Z7833 u101 101) u108 108),(R u71 Z326 71)⟩,⟨Z1077,Z5042,Z1077,Z1077⟩,⟨Z1831,Z5966,Z1831,Z1831⟩,⟨(R u126 (R u117 Z2807 117) 126),(R (R Z6997 u28 28) u108 108),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u107 Z529 107),Z4415,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u84 Z1225 84),Z5360,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2042,Z6350,Z2042,Z2042⟩,⟨(R u57 Z3020 57),(R Z7211 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z746 71),Z4683,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1436,Z5506,Z1436,Z1436⟩,⟨(R (R u107 Z2237 107) u108 108),(R Z6670 u101 101),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3415,(R (R Z7449 u28 28) u108 108),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3495,(R Z7526 u28 28),(R u1 Z14 1)⟩,⟨Z795,(R Z4770 u12 12),Z795,Z795⟩,⟨(R Z1499 u125 125),Z5560,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R Z2345 u101 101) u110 110) u125 125),(R Z6754 u28 28),(R (R (R Z2345 u101 101) u110 110) u125 125),(R (R (R Z2345 u101 101) u110 110) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3988 u12 12),(R Z7736 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z944 84),(R Z4880 u12 12),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1729,Z5709,Z1729,Z1729⟩,⟨(R u116 Z2640 116),(R Z6888 u74 74),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 Z362 71),Z4256,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1132 7),Z5248,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1896 u53 53),Z6074,(R Z1896 u53 53),(R Z1896 u53 53)⟩,⟨(R Z2876 u127 127),(R Z7054 u74 74),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z628,Z4473,Z628,Z628⟩,⟨Z1282,Z5415,Z1282,Z1282⟩,⟨Z2072,(R Z6434 u108 108),Z2072,Z2072⟩,⟨(R u126 Z3204 126),Z7296,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3550,(R (R Z7591 u28 28) u101 101),(R u65 Z30 65)⟩,⟨Z811,(R Z4797 u12 12),Z811,Z811⟩,⟨Z1590,Z5598,Z1590,Z1590⟩,⟨(R Z2451 u127 127),(R Z6789 u108 108),(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨Z291,(R Z4031 u12 12),(R (R Z7759 u28 28) u108 108),Z291⟩,⟨(R u84 Z1007 84),Z4947,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1757,Z5774,Z1757,Z1757⟩,⟨(R u116 Z2695 116),Z6918,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u1 Z402 1),Z4316,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1171 71),Z5289,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z1972 u101 101) u110 110),(R Z6150 u74 74),(R (R Z1972 u101 101) u110 110),(R (R Z1972 u101 101) u110 110)⟩,⟨(R u116 Z2921 116),(R Z7086 u74 74),(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨Z663,Z4548,Z663,Z663⟩,⟨Z1372,Z5449,Z1372,Z1372⟩,⟨(R u121 Z2115 121),Z6522,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3319,Z7346,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3665,(R Z7639 u108 108),(R u65 Z62 65)⟩,⟨Z864,(R Z4819 u12 12),Z864,Z864⟩,⟨Z1639,Z5633,Z1639,Z1639⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z6839 u28 28),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩⟩,⟨⟨(R u7 Z312 7),Z4079,(R Z7791 u108 108),(R u7 Z312 7)⟩,⟨(R Z1049 u53 53),Z5010,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u107 Z1799 107),Z5840,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u117 Z2746 117),Z6964,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R Z464 u12 12),Z4363,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R Z1208 u20 20),Z5338,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u71 Z2012 71),Z6294,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2956 121),(R Z7145 u74 74),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z716 7),Z4643,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1423,Z5483,Z1423,Z1423⟩,⟨(R (R Z2183 u108 108) u110 110),Z6610,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3375,(R Z7413 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z141,Z3823,(R Z7696 u28 28),Z141⟩,⟨(R u84 Z902 84),(R Z4843 u12 12),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u1 Z1674 1),Z5669,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6858,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4203,(R Z7845 u108 108),(R u71 Z330 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5196,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1844 u52 52) u164 164),Z5986,(R (R Z1844 u52 52) u164 164),(R (R Z1844 u52 52) u164 164)⟩,⟨(R u126 Z2815 126),(R Z7005 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z577,Z4427,Z577,Z577⟩,⟨Z1232,Z5371,Z1232,Z1232⟩,⟨Z2048,Z6366,Z2048,Z2048⟩,⟨(R u57 Z3033 57),Z7241,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z758,Z4699,Z758,Z758⟩,⟨(R u84 Z1440 84),Z5514,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u107 Z2241 107),(R Z6690 u108 108),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3424,(R Z7457 u108 108),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3503,Z7547,(R u1 Z18 1)⟩,⟨Z799,(R Z4777 u12 12),Z799,Z799⟩,⟨Z1558,Z5567,Z1558,Z1558⟩,⟨Z2403,(R Z6760 u108 108),Z2403,Z2403⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3997 u12 12),(R Z7741 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z952 84),(R Z4886 u12 12),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1737,Z5736,Z1737,Z1737⟩,⟨(R u116 Z2645 116),(R Z6892 u74 74),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z366 71),Z4271,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1141 7),Z5255,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1928,Z6090,Z1928,Z1928⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z7059 u74 74),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z635,Z4495,Z635,Z635⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5425,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2076,Z6458,Z2076,Z2076⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R Z7303 u108 108),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3635,(R Z7596 u28 28),(R u65 Z34 65)⟩,⟨(R u1 Z823 1),(R Z4803 u12 12),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1602 u127 127),Z5606,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2463,(R Z6808 u28 28),Z2463,Z2463⟩⟩,⟨⟨Z295,(R Z4043 u12 12),(R (R Z7765 u28 28) u108 108),Z295⟩,⟨(R u116 (R u84 Z1011 84) 116),Z4964,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1761,Z5781,Z1761,Z1761⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6923,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u65 Z430 65),Z4324,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1177,Z5296,Z1177,Z1177⟩,⟨Z1977,(R Z6194 u28 28),Z1977,Z1977⟩,⟨(R u57 Z2939 57),(R Z7107 u74 74),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z4571,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1379,Z5456,Z1379,Z1379⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z6546 u28 28) u101 101),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3325,(R (R Z7356 u28 28) u101 101),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3691,(R (R Z7648 u28 28) u108 108),(R u65 Z68 65)⟩,⟨Z882,(R Z4824 u12 12),Z882,Z882⟩,⟨Z1649,Z5640,Z1649,Z1649⟩,⟨Z2507,(R Z6843 u28 28),Z2507,Z2507⟩⟩,⟨⟨(R u7 Z317 7),Z4096,(R (R Z7804 u101 101) u108 108),(R u7 Z317 7)⟩,⟨(R u117 Z1056 117),Z5019,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1818,Z5850,Z1818,Z1818⟩,⟨(R (R u117 (R Z2766 u101 101) 117) u125 125),(R Z6982 u28 28),(R (R u117 (R Z2766 u101 101) 117) u125 125),(R (R u117 (R Z2766 u101 101) 117) u125 125)⟩⟩,⟨⟨(R Z514 u12 12),Z4379,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u84 Z1215 84),Z5345,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u71 Z2023 71),Z6314,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2963 121),(R Z7155 u74 74),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z723 7),Z4655,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1427,Z5489,Z1427,Z1427⟩,⟨(R u107 Z2226 107),(R Z6630 u101 101),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3382,(R Z7430 u108 108),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3866,(R Z7701 u108 108),(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z906 84),(R Z4849 u12 12),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u65 Z1700 65),Z5684,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z6864,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z334,Z4215,Z334,Z334⟩,⟨Z1103,Z5208,Z1103,Z1103⟩,⟨(R u116 Z1850 116),Z6002,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u63 Z2830 63),Z7017,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R (R Z594 u74 74) u108 108),Z4437,(R (R Z594 u74 74) u108 108),(R (R Z594 u74 74) u108 108)⟩,⟨(R u57 Z1244 57),Z5380,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2054,Z6382,Z2054,Z2054⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7252 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z778,Z4704,Z778,Z778⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5522,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2259,Z6724,Z2259,Z2259⟩,⟨Z3430,(R Z7468 u101 101),Z3430,Z3430⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3449,Z7503,(R u1 Z4 1)⟩,⟨(R Z784 u12 12),(R Z4741 u12 12),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1485,Z5530,Z1485,Z1485⟩,⟨Z2310,(R (R Z6738 u28 28) u74 74),Z2310,Z2310⟩⟩,⟨⟨Z185,Z3915,(R (R Z7719 u101 101) u108 108),Z185⟩,⟨Z928,(R Z4860 u12 12),Z928,Z928⟩,⟨Z1715,Z5691,Z1715,Z1715⟩,⟨(R u116 Z2602 116),(R Z6878 u108 108),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 Z339 7),Z4228,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1121,Z5233,Z1121,Z1121⟩,⟨(R u116 Z1860 116),Z6026,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R Z2848 u53 53),(R Z7024 u101 101),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z599,Z4447,Z599,Z599⟩,⟨(R u121 Z1270 121),Z5397,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2061,Z6406,Z2061,Z2061⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z7274 u108 108),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3521,(R Z7568 u28 28),(R u65 Z23 65)⟩,⟨Z804,(R Z4787 u12 12),Z804,Z804⟩,⟨(R u63 Z1566 63),Z5587,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u107 Z2428 107),Z6774,(R u107 Z2428 107),(R u107 Z2428 107)⟩⟩,⟨⟨Z270,(R Z4012 u12 12),(R Z7747 u28 28),Z270⟩,⟨(R u84 Z999 84),(R Z4896 u12 12),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1746,Z5763,Z1746,Z1746⟩,⟨Z2652,(R (R Z6897 u74 74) u108 108),Z2652,Z2652⟩⟩,⟨⟨Z386,Z4295,Z386,Z386⟩,⟨(R u7 Z1149 7),Z5271,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6118 u74 74),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u116 Z2909 116),(R (R Z7072 u28 28) u74 74),(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨Z647,Z4508,Z647,Z647⟩,⟨(R (R Z1340 u74 74) u94 94),Z5436,(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2081,Z6490,Z2081,Z2081⟩,⟨(R u126 Z3303 126),(R Z7316 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3644,(R Z7612 u101 101),(R u1 Z39 1)⟩,⟨(R u65 Z847 65),(R Z4810 u12 12),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1614,Z5615,Z1614,Z1614⟩,⟨(R (R Z2479 u64 64) u176 176),Z6815,(R (R Z2479 u64 64) u176 176),(R (R Z2479 u64 64) u176 176)⟩⟩,⟨⟨(R u7 Z304 7),Z4064,(R Z7776 u101 101),(R u7 Z304 7)⟩,⟨(R u84 Z1017 84),Z4988,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1787 u43 43),Z5821,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6934,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨Z450,Z4342,Z450,Z450⟩,⟨Z1197,Z5317,Z1197,Z1197⟩,⟨(R u7 Z1990 7),(R Z6254 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2947 57),(R (R Z7129 u28 28) u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z4583,(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨Z1389,Z5466,Z1389,Z1389⟩,⟨Z2138,Z6570,Z2138,Z2138⟩,⟨Z3352,(R Z7373 u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3726,(R Z7669 u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z888 u20 20),(R Z4832 u12 12),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1655 u94 94),Z5653,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6849,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4111,(R (R Z7819 u101 101) u108 108),(R u71 Z322 71)⟩,⟨(R u117 Z1067 117),Z5037,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1825,Z5954,Z1825,Z1825⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z6994 u28 28),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u107 Z523 107),Z4402,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1222,Z5355,Z1222,Z1222⟩,⟨Z2036,(R Z6334 u108 108),Z2036,Z2036⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7181,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z740 71),Z4667,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1432,Z5497,Z1432,Z1432⟩,⟨(R u107 Z2234 107),(R Z6654 u101 101),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3390,(R Z7446 u28 28),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3472,(R Z7523 u28 28),(R u1 Z9 1)⟩,⟨Z790,(R Z4746 u12 12),Z790,Z790⟩,⟨(R (R Z1496 u94 94) u125 125),Z5546,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2334,(R (R Z6744 u74 74) u108 108),Z2334,Z2334⟩⟩,⟨⟨Z194,(R Z3983 u12 12),(R Z7733 u28 28),Z194⟩,⟨(R Z941 u20 20),(R Z4866 u12 12),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1723,Z5699,Z1723,Z1723⟩,⟨Z2632,(R Z6885 u74 74),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z343 7),Z4245,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1127 u94 94),Z5244,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1893,Z6050,Z1893,Z1893⟩,⟨Z2858,(R Z7038 u74 74),Z2858,Z2858⟩⟩,⟨⟨Z621,Z4459,Z621,Z621⟩,⟨(R u121 Z1277 121),Z5406,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2069,Z6422,Z2069,Z2069⟩,⟨(R Z3120 u108 108),(R Z7289 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3546,(R Z7588 u28 28),(R u65 Z27 65)⟩,⟨Z808,(R Z4793 u12 12),Z808,Z808⟩,⟨Z1582,Z5593,Z1582,Z1582⟩,⟨(R u107 Z2434 107),Z6785,(R u107 Z2434 107),(R u107 Z2434 107)⟩⟩,⟨⟨Z288,(R Z4026 u12 12),(R (R Z7754 u28 28) u101 101),Z288⟩,⟨(R u116 (R u84 Z1003 84) 116),Z4935,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1753,Z5769,Z1753,Z1753⟩,⟨Z2665,Z6910,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z395 1),Z4307,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u71 Z1165 71),Z5285,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1966,(R Z6138 u74 74),Z1966,Z1966⟩,⟨Z2914,(R Z7083 u74 74),Z2914,Z2914⟩⟩,⟨⟨Z653,Z4543,Z653,Z653⟩,⟨Z1361,Z5444,Z1361,Z1361⟩,⟨(R u57 Z2091 57),(R Z6510 u101 101),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z3315 u127 127),Z7332,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3651,(R Z7627 u108 108),(R u1 Z43 1)⟩,⟨(R u65 Z854 65),(R Z4815 u12 12),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5629,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2490,Z6832,Z2490,Z2490⟩⟩,⟨⟨(R u7 Z308 7),Z4072,(R Z7787 u108 108),(R u7 Z308 7)⟩,⟨Z1044,Z4996,Z1044,Z1044⟩,⟨(R Z1791 u43 43),Z5830,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z6949 u28 28),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨Z460,Z4358,Z460,Z460⟩,⟨(R Z1205 u20 20),Z5328,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1996 7),Z6274,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2952 121),(R (R (R Z7133 u28 28) u74 74) u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z710 7),Z4628,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1393,Z5471,Z1393,Z1393⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6586 u108 108),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3359,(R (R Z7384 u101 101) u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3752,(R (R Z7691 u28 28) u101 101),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z894 84),(R Z4838 u12 12),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u1 Z1663 1),Z5665,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2547 121),Z6855,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4195,(R (R Z7837 u101 101) u108 108),(R u71 Z327 71)⟩,⟨Z1079,Z5045,Z1079,Z1079⟩,⟨Z1833,Z5970,Z1833,Z1833⟩,⟨(R u126 Z2809 126),(R Z6998 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u107 Z535 107),Z4416,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u84 Z1226 84),Z5361,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2044,Z6354,Z2044,Z2044⟩,⟨(R u57 Z3022 57),(R Z7217 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z748 71),Z4686,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u84 Z1437 84),Z5509,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z6674 u108 108),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3417,(R Z7452 u28 28),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3498,(R (R Z7527 u28 28) u108 108),(R u1 Z15 1)⟩,⟨Z796,(R Z4772 u12 12),Z796,Z796⟩,⟨Z1553,Z5563,Z1553,Z1553⟩,⟨(R (R (R Z2346 u101 101) u110 110) u125 125),Z6756,(R (R (R Z2346 u101 101) u110 110) u125 125),(R (R (R Z2346 u101 101) u110 110) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3990 u12 12),(R (R Z7737 u28 28) u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z945 84),(R Z4881 u12 12),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1734,Z5714,Z1734,Z1734⟩,⟨(R u116 Z2642 116),(R Z6889 u74 74),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z363 71),Z4259,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1135 7),Z5251,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1897 u53 53),(R Z6078 u101 101),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2878,(R Z7056 u74 74),Z2878,Z2878⟩⟩,⟨⟨Z629,Z4485,Z629,Z629⟩,⟨Z1288,Z5419,Z1288,Z1288⟩,⟨Z2073,Z6438,Z2073,Z2073⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R Z7297 u28 28),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3613,(R Z7592 u28 28),(R u65 Z31 65)⟩,⟨(R u1 Z814 1),(R Z4799 u12 12),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1591,Z5600,Z1591,Z1591⟩,⟨Z2454,Z6799,Z2454,Z2454⟩⟩,⟨⟨Z292,(R Z4038 u12 12),(R Z7760 u28 28),Z292⟩,⟨(R u84 Z1008 84),Z4950,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1758,Z5776,Z1758,Z1758⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6920,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u65 Z424 65),Z4319,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1172 71),Z5290,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z1974 u101 101) u110 110),(R (R Z6154 u74 74) u108 108),(R (R Z1974 u101 101) u110 110),(R (R Z1974 u101 101) u110 110)⟩,⟨(R u116 Z2923 116),(R Z7088 u74 74),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z4560,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1373,Z5451,Z1373,Z1373⟩,⟨(R u121 Z2117 121),Z6530,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3321,(R Z7349 u108 108),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3670,(R Z7645 u28 28),(R u65 Z64 65)⟩,⟨Z869,(R Z4820 u12 12),Z869,Z869⟩,⟨Z1640,Z5635,Z1640,Z1640⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z6840 u28 28),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩⟩,⟨⟨(R u7 Z314 7),Z4084,(R Z7793 u108 108),(R u7 Z314 7)⟩,⟨Z1051,Z5015,Z1051,Z1051⟩,⟨(R u107 Z1805 107),Z5841,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u117 Z2749 117),(R Z6965 u101 101),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z465,Z4364,Z465,Z465⟩,⟨(R u84 Z1209 84),Z5340,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2013 71),Z6298,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2957 121),(R (R Z7148 u74 74) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z719 7),Z4644,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1424,Z5485,Z1424,Z1424⟩,⟨(R (R (R Z2185 u74 74) u108 108) u110 110),(R Z6614 u108 108),(R (R (R Z2185 u74 74) u108 108) u110 110),(R (R (R Z2185 u74 74) u108 108) u110 110)⟩,⟨Z3376,Z7416,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3824,Z7697,(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z903 84),(R Z4844 u12 12),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1689 65),Z5670,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,(R Z6859 u108 108),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z331 71),Z4205,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5200,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1845,(R Z5990 u28 28),Z1845,Z1845⟩,⟨(R u126 Z2816 126),Z7009,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z578,Z4429,Z578,Z578⟩,⟨Z1235,Z5375,Z1235,Z1235⟩,⟨Z2049,Z6370,Z2049,Z2049⟩,⟨(R u121 Z3046 121),(R Z7244 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z761,Z4701,Z761,Z761⟩,⟨Z1443,Z5515,Z1443,Z1443⟩,⟨Z2253,(R Z6698 u108 108),Z2253,Z2253⟩,⟨Z3425,Z7458,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3505,(R Z7548 u108 108),(R u65 Z19 65)⟩,⟨Z800,(R Z4779 u12 12),Z800,Z800⟩,⟨Z1559,Z5570,Z1559,Z1559⟩,⟨(R u63 Z2404 63),Z6761,(R u63 Z2404 63),(R u63 Z2404 63)⟩⟩,⟨⟨Z247,(R Z4002 u12 12),(R (R Z7742 u28 28) u101 101),Z247⟩,⟨Z958,(R Z4887 u12 12),Z958,Z958⟩,⟨Z1739,Z5741,Z1739,Z1739⟩,⟨(R u116 Z2646 116),(R Z6893 u74 74),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z367 71),Z4274,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1143 7),Z5256,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1931,Z6098,Z1931,Z1931⟩,⟨(R (R (R Z2901 u52 52) u54 54) u184 184),(R Z7061 u74 74),(R (R (R Z2901 u52 52) u54 54) u184 184),(R (R (R Z2901 u52 52) u54 54) u184 184)⟩⟩,⟨⟨Z638,Z4502,Z638,Z638⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5429,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2077,Z6462,Z2077,Z2077⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),Z7308,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨Z35,Z3637,Z7597,Z35⟩,⟨(R u1 Z828 1),(R Z4805 u12 12),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1603 u127 127),Z5610,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2472,Z6810,Z2472,Z2472⟩⟩,⟨⟨Z296,(R Z4044 u12 12),Z7769,Z296⟩,⟨(R u116 (R u84 Z1012 84) 116),Z4971,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1762,Z5786,Z1762,Z1762⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6925,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u65 Z431 65),Z4328,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1182,Z5301,Z1182,Z1182⟩,⟨(R u7 Z1981 7),Z6202,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2940 57),(R Z7109 u74 74),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z680,Z4577,Z680,Z680⟩,⟨Z1381,Z5458,Z1381,Z1381⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6550 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3326,(R Z7357 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3692,(R Z7654 u101 101),(R u65 Z71 65)⟩,⟨Z884,(R Z4826 u12 12),Z884,Z884⟩,⟨Z1651,Z5641,Z1651,Z1651⟩,⟨(R u57 Z2509 57),(R (R Z6844 u28 28) u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4099,(R Z7808 u108 108),(R u71 Z318 71)⟩,⟨(R u117 Z1058 117),Z5029,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1819,Z5854,Z1819,Z1819⟩,⟨(R (R u117 Z2767 117) u125 125),Z6985,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z4383,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1217,Z5349,Z1217,Z1217⟩,⟨(R Z2024 u101 101),Z6318,(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z7158 u74 74) u101 101),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z725 7),Z4661,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u84 Z1428 84),Z5491,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u107 Z2228 107),Z6634,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3384,(R Z7434 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3868,Z7707,(R (R Z166 u12 12) u20 20)⟩,⟨Z908,(R Z4852 u12 12),Z908,Z908⟩,⟨(R u65 Z1701 65),Z5685,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6865 u108 108),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z335 7),Z4216,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1105,Z5210,Z1105,Z1105⟩,⟨Z1851,(R Z6006 u101 101),Z1851,Z1851⟩,⟨Z2832,(R Z7018 u108 108),Z2832,Z2832⟩⟩,⟨⟨(R (R Z595 u74 74) u108 108),Z4439,(R (R Z595 u74 74) u108 108),(R (R Z595 u74 74) u108 108)⟩,⟨(R u57 Z1245 57),Z5391,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2055,(R Z6386 u108 108),Z2055,Z2055⟩,⟨(R u121 Z3059 121),(R (R Z7253 u28 28) u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z779 u12 12),Z4722,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5525,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2264 u12 12) u43 43),(R Z6725 u101 101),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3441,Z7469,Z3441,Z3441⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3469,Z7505,(R u1 Z5 1)⟩,⟨Z785,(R Z4743 u12 12),Z785,Z785⟩,⟨Z1487,Z5540,Z1487,Z1487⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6740 u74 74),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩⟩,⟨⟨(R u84 Z186 84),(R Z3974 u12 12),(R Z7723 u108 108),(R u84 Z186 84)⟩,⟨Z935,(R Z4861 u12 12),Z935,Z935⟩,⟨Z1717,Z5693,Z1717,Z1717⟩,⟨Z2611,(R Z6880 u108 108),Z2611,Z2611⟩⟩,⟨⟨(R u7 Z340 7),Z4231,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1123 u94 94),Z5235,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u116 Z1863 116),(R Z6030 u74 74),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u117 Z2852 117),(R Z7026 u101 101),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z609,Z4450,Z609,Z609⟩,⟨(R u121 Z1271 121),Z5398,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2064,(R Z6410 u28 28),Z2064,Z2064⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7275,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3524,(R Z7578 u28 28),(R u65 Z24 65)⟩,⟨Z805,(R Z4789 u12 12),Z805,Z805⟩,⟨(R u63 Z1571 63),Z5588,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2429,(R Z6775 u108 108),Z2429,Z2429⟩⟩,⟨⟨Z285,(R Z4018 u12 12),(R Z7749 u28 28),Z285⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z4901 u12 12),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1749,Z5765,Z1749,Z1749⟩,⟨Z2656,(R Z6898 u74 74),Z2656,Z2656⟩⟩,⟨⟨Z387,Z4303,Z387,Z387⟩,⟨(R u71 Z1158 71),Z5272,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6126 u74 74),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u116 Z2910 116),(R Z7073 u74 74),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z649,Z4527,Z649,Z649⟩,⟨Z1341,Z5437,Z1341,Z1341⟩,⟨Z2082,(R Z6494 u28 28),Z2082,Z2082⟩,⟨(R u126 Z3304 126),Z7320,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3645,Z7613,(R u1 Z40 1)⟩,⟨(R u65 Z849 65),(R Z4811 u12 12),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5625,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z6822,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u7 Z305 7),Z4067,Z7777,(R u7 Z305 7)⟩,⟨Z1023,Z4989,Z1023,Z1023⟩,⟨Z1788,Z5823,Z1788,Z1788⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z6936 u28 28),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨Z457,Z4343,Z457,Z457⟩,⟨Z1198,Z5319,Z1198,Z1198⟩,⟨(R u7 Z1992 7),Z6262,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z7130 u28 28) u74 74),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),Z4584,(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨Z1390,Z5467,Z1390,Z1390⟩,⟨Z2145,Z6574,Z2145,Z2145⟩,⟨Z3353,(R Z7377 u101 101),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3727,(R Z7678 u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z890 u20 20),(R Z4833 u12 12),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R Z1656 u94 94),Z5658,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u121 Z2541 121),Z6851,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4114,(R Z7823 u108 108),(R u71 Z324 71)⟩,⟨Z1070,Z5039,Z1070,Z1070⟩,⟨Z1827,(R Z5958 u74 74),Z1827,Z1827⟩,⟨(R u126 (R u117 Z2803 117) 126),(R (R Z6995 u28 28) u101 101),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z525,Z4403,Z525,Z525⟩,⟨Z1223,Z5356,Z1223,Z1223⟩,⟨Z2038,Z6338,Z2038,Z2038⟩,⟨Z3018,Z7195,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z742 71),Z4668,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u84 Z1434 84),Z5500,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u107 Z2235 107),(R (R Z6658 u101 101) u108 108),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3412,(R (R Z7447 u28 28) u101 101),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3475,(R Z7524 u28 28),(R u1 Z12 1)⟩,⟨Z791,(R Z4748 u12 12),Z791,Z791⟩,⟨(R (R Z1497 u94 94) u125 125),Z5548,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R (R Z2342 u101 101) u110 110) u125 125),(R Z6745 u74 74),(R (R (R Z2342 u101 101) u110 110) u125 125),(R (R (R Z2342 u101 101) u110 110) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3984 u12 12),(R Z7734 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z942 u20 20),(R Z4876 u12 12),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1724,Z5700,Z1724,Z1724⟩,⟨(R (R Z2634 u52 52) u179 179),(R Z6886 u74 74),(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩⟩,⟨⟨(R u7 Z344 7),Z4247,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1128 u94 94),Z5245,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z1894 u53 53),(R Z6062 u28 28),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2863 117),(R Z7041 u74 74),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z624,Z4462,Z624,Z624⟩,⟨(R u121 Z1279 121),Z5409,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2070,(R Z6426 u101 101),Z2070,Z2070⟩,⟨(R u126 Z3200 126),Z7293,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3547,(R Z7589 u28 28),(R u65 Z28 65)⟩,⟨Z809,(R Z4794 u12 12),Z809,Z809⟩,⟨Z1584,Z5595,Z1584,Z1584⟩,⟨(R u107 Z2438 107),Z6786,(R u107 Z2438 107),(R u107 Z2438 107)⟩⟩,⟨⟨Z289,(R Z4028 u12 12),(R (R (R Z7755 u28 28) u101 101) u108 108),Z289⟩,⟨(R u116 (R u84 Z1005 84) 116),Z4940,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1755,Z5771,Z1755,Z1755⟩,⟨(R u116 Z2693 116),(R Z6911 u101 101),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u1 Z396 1),Z4308,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1167 71),Z5286,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1969,(R Z6142 u74 74),Z1969,Z1969⟩,⟨(R u116 Z2916 116),(R Z7084 u74 74),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z654,Z4545,Z654,Z654⟩,⟨(R (R Z1363 u28 28) u155 155),Z5447,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u57 Z2093 57),Z6514,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3317,Z7334,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3661,(R Z7629 u108 108),(R u1 Z44 1)⟩,⟨(R u65 Z856 65),(R Z4816 u12 12),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1637,Z5630,Z1637,Z1637⟩,⟨Z2500,Z6834,Z2500,Z2500⟩⟩,⟨⟨(R u7 Z309 7),Z4075,Z7788,(R u7 Z309 7)⟩,⟨(R Z1046 u53 53),Z4997,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u107 Z1793 107),Z5835,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u116 (R u84 Z2712 84) 116),Z6950,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R Z461 u12 12),Z4359,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1206,Z5332,Z1206,Z1206⟩,⟨(R u7 Z1997 7),(R Z6278 u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2953 121),(R (R Z7136 u28 28) u74 74),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z713 7),Z4631,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1421,Z5481,Z1421,Z1421⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6602,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3372,(R Z7388 u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3756,(R Z7692 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z897,(R Z4839 u12 12),Z897,Z897⟩,⟨(R u1 Z1666 1),Z5666,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2548 121),Z6856,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4196,(R (R Z7839 u101 101) u108 108),(R u71 Z328 71)⟩,⟨Z1082,Z5049,Z1082,Z1082⟩,⟨Z1836,Z5974,Z1836,Z1836⟩,⟨(R u126 Z2812 126),Z7001,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u107 Z538 107),Z4421,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u84 Z1227 84),Z5366,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2045,Z6358,Z2045,Z2045⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7220,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z749 71),Z4687,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u84 Z1438 84),Z5511,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R u107 Z2239 107) u108 108),Z6678,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3418,Z7454,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3500,Z7531,(R u1 Z16 1)⟩,⟨Z797,(R Z4774 u12 12),Z797,Z797⟩,⟨Z1554,Z5564,Z1554,Z1554⟩,⟨(R (R Z2347 u101 101) u125 125),Z6757,(R (R Z2347 u101 101) u125 125),(R (R Z2347 u101 101) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3992 u12 12),(R Z7738 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z948 84),(R Z4883 u12 12),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1735,Z5715,Z1735,Z1735⟩,⟨(R u116 Z2643 116),(R Z6890 u74 74),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 Z364 71),Z4260,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1137 7),Z5252,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1924,Z6082,Z1924,Z1924⟩,⟨Z2888,(R Z7057 u74 74),Z2888,Z2888⟩⟩,⟨⟨Z631,Z4490,Z631,Z631⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5421,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2074,Z6446,Z2074,Z2074⟩,⟨(R u63 Z3231 63),Z7298,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3632,(R (R Z7593 u28 28) u108 108),(R u65 Z32 65)⟩,⟨(R u1 Z817 1),(R Z4800 u12 12),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1600,Z5602,Z1600,Z1600⟩,⟨Z2459,Z6801,Z2459,Z2459⟩⟩,⟨⟨Z293,(R Z4041 u12 12),(R Z7762 u28 28),Z293⟩,⟨(R u116 (R u84 Z1009 84) 116),Z4956,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1759,Z5777,Z1759,Z1759⟩,⟨(R u116 Z2698 116),Z6921,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u65 Z427 65),Z4320,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1174 71),Z5293,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z1975 u101 101) u110 110),(R Z6166 u74 74),(R (R Z1975 u101 101) u110 110),(R (R Z1975 u101 101) u110 110)⟩,⟨Z2924,(R Z7095 u74 74),Z2924,Z2924⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4562,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1375,Z5452,Z1375,Z1375⟩,⟨(R u121 Z2119 121),(R Z6538 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3322,(R Z7353 u28 28),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3689,(R (R Z7646 u28 28) u101 101),(R u65 Z65 65)⟩,⟨Z871,(R Z4821 u12 12),Z871,Z871⟩,⟨Z1641,Z5636,Z1641,Z1641⟩,⟨(R Z2504 u110 110),(R Z6841 u28 28),(R Z2504 u110 110),(R Z2504 u110 110)⟩⟩,⟨⟨(R u7 Z315 7),Z4091,Z7798,(R u7 Z315 7)⟩,⟨(R u117 Z1053 117),Z5016,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u107 Z1808 107),Z5844,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u117 Z2752 117),Z6971,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z466 u12 12),Z4371,(R Z466 u12 12),(R Z466 u12 12)⟩,⟨Z1212,Z5342,Z1212,Z1212⟩,⟨(R u71 Z2021 71),Z6306,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2961 121),(R Z7153 u74 74),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4651,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u84 Z1425 84),Z5486,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2187 u74 74) u110 110),Z6618,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3378,Z7418,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3825,Z7698,(R Z163 u12 12)⟩,⟨(R u84 Z904 84),(R Z4846 u12 12),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1694 65),Z5681,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2570,Z6862,Z2570,Z2570⟩⟩,⟨⟨(R u71 Z332 71),Z4211,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5201,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u116 Z1847 116),Z5994,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u126 Z2818 126),(R Z7010 u101 101),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z580,Z4430,Z580,Z580⟩,⟨(R u57 Z1239 57),Z5377,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2052,Z6374,Z2052,Z2052⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7249 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z768,Z4702,Z768,Z768⟩,⟨Z1447,Z5518,Z1447,Z1447⟩,⟨Z2254,(R Z6713 u74 74),Z2254,Z2254⟩,⟨Z3427,Z7461,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3506,(R (R Z7553 u101 101) u108 108),(R u65 Z20 65)⟩,⟨Z801,(R Z4782 u12 12),Z801,Z801⟩,⟨(R u63 Z1560 63),Z5575,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u63 Z2409 63),(R Z6769 u28 28),(R u63 Z2409 63),(R u63 Z2409 63)⟩⟩,⟨⟨Z267,(R Z4004 u12 12),(R Z7743 u28 28),Z267⟩,⟨Z969,(R Z4889 u12 12),Z969,Z969⟩,⟨Z1740,Z5745,Z1740,Z1740⟩,⟨(R u116 Z2647 116),(R Z6894 u74 74),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 Z368 71),Z4275,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1145 7),Z5266,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1937,(R Z6102 u74 74),Z1937,Z1937⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R Z7064 u74 74) u108 108),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z641,Z4504,Z641,Z641⟩,⟨(R Z1336 u94 94),Z5431,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2078,Z6466,Z2078,Z2078⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z7309,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3639,Z7598,(R u1 Z36 1)⟩,⟨(R u65 Z840 65),(R Z4806 u12 12),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1604 u127 127),Z5611,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z6811,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z297,Z4055,Z7771,Z297⟩,⟨(R u116 (R u84 Z1014 84) 116),Z4977,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1763,Z5817,Z1763,Z1763⟩,⟨(R u116 Z2703 116),(R Z6926 u101 101),(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R Z436 u74 74),Z4332,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1184,Z5305,Z1184,Z1184⟩,⟨(R u7 Z1984 7),Z6206,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2941 57),(R (R Z7118 u28 28) u74 74),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z4578,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1384,Z5459,Z1384,Z1384⟩,⟨(R u121 Z2126 121),(R (R Z6554 u28 28) u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3327,(R (R Z7358 u28 28) u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3694,(R Z7656 u108 108),(R Z87 u74 74)⟩,⟨(R Z885 u20 20),(R Z4828 u12 12),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1652,Z5644,Z1652,Z1652⟩,⟨(R u57 Z2515 57),(R Z6845 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4100,Z7809,(R u71 Z319 71)⟩,⟨Z1060,Z5031,Z1060,Z1060⟩,⟨Z1820,Z5855,Z1820,Z1820⟩,⟨(R (R u117 (R Z2769 u101 101) 117) u125 125),Z6987,(R (R u117 (R Z2769 u101 101) 117) u125 125),(R (R u117 (R Z2769 u101 101) 117) u125 125)⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),Z4384,(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R u84 Z1219 84),Z5350,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2030,Z6322,Z2030,Z2030⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7163 u74 74) u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z733 71),Z4663,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u84 Z1429 84),Z5492,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u107 Z2230 107),(R Z6638 u108 108),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3385,Z7437,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z3895 u12 12),(R Z7708 u108 108),(R u84 Z181 84)⟩,⟨Z909,(R Z4853 u12 12),Z909,Z909⟩,⟨(R Z1706 u101 101),Z5687,(R Z1706 u101 101),(R Z1706 u101 101)⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z6866,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z336 7),Z4223,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1108,Z5212,Z1108,Z1108⟩,⟨(R u116 Z1854 116),Z6010,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u63 Z2834 63),Z7019,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R (R Z596 u74 74) u108 108),Z4440,(R (R Z596 u74 74) u108 108),(R (R Z596 u74 74) u108 108)⟩,⟨(R u57 Z1248 57),Z5392,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2057,Z6390,Z2057,Z2057⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7268 u108 108),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R Z780 u12 12),Z4723,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5526,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2266 u12 12) u43 43),(R Z6727 u108 108),(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨Z3443,(R Z7479 u108 108),Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3470,Z7513,(R u1 Z6 1)⟩,⟨Z787,(R Z4744 u12 12),Z787,Z787⟩,⟨Z1490,Z5544,Z1490,Z1490⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z6741 u74 74),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩⟩,⟨⟨(R u84 Z187 84),(R Z3976 u12 12),(R Z7727 u108 108),(R u84 Z187 84)⟩,⟨(R Z938 u20 20),(R Z4862 u12 12),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1718,Z5695,Z1718,Z1718⟩,⟨Z2613,Z6882,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z341 7),Z4235,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1124 u94 94),Z5237,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z1866 u108 108),Z6038,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u117 Z2854 117),(R Z7031 u108 108),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z615,Z4451,Z615,Z615⟩,⟨(R u121 Z1274 121),Z5400,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2067,Z6414,Z2067,Z2067⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z7283 u108 108),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3525,Z7581,(R u65 Z25 65)⟩,⟨Z806,(R Z4791 u12 12),Z806,Z806⟩,⟨Z1580,Z5591,Z1580,Z1580⟩,⟨Z2431,Z6776,Z2431,Z2431⟩⟩,⟨⟨Z286,(R Z4020 u12 12),(R (R Z7750 u28 28) u108 108),Z286⟩,⟨(R u84 Z1001 84),Z4929,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1750,Z5766,Z1750,Z1750⟩,⟨Z2657,(R Z6900 u74 74),Z2657,Z2657⟩⟩,⟨⟨(R u1 Z389 1),Z4305,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1161 71),Z5274,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1962,(R (R Z6130 u28 28) u74 74),Z1962,Z1962⟩,⟨(R u116 Z2911 116),(R Z7075 u74 74),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z651,Z4531,Z651,Z651⟩,⟨Z1358,Z5440,Z1358,Z1358⟩,⟨Z2083,Z6502,Z2083,Z2083⟩,⟨(R u126 Z3305 126),(R Z7322 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3647,(R Z7614 u108 108),(R u1 Z41 1)⟩,⟨(R u65 Z851 65),(R Z4813 u12 12),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5626,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2488,(R Z6829 u28 28),Z2488,Z2488⟩⟩,⟨⟨(R u7 Z306 7),Z4068,(R Z7778 u108 108),(R u7 Z306 7)⟩,⟨Z1024,Z4992,Z1024,Z1024⟩,⟨(R Z1789 u43 43),Z5825,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u116 Z2709 116),Z6937,(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨Z458,Z4344,Z458,Z458⟩,⟨Z1202,Z5320,Z1202,Z1202⟩,⟨(R u7 Z1993 7),Z6266,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2949 121),(R (R (R Z7131 u28 28) u74 74) u101 101),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z705,Z4623,Z705,Z705⟩,⟨Z1391,Z5468,Z1391,Z1391⟩,⟨Z2151,(R Z6578 u101 101),Z2151,Z2151⟩,⟨Z3355,Z7378,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3729,(R Z7689 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z891 84),(R Z4835 u12 12),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1658 u94 94),Z5660,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u121 Z2542 121),(R Z6852 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4115,(R Z7827 u108 108),(R u71 Z325 71)⟩,⟨Z1076,Z5040,Z1076,Z1076⟩,⟨Z1829,Z5962,Z1829,Z1829⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z6996 u28 28),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u107 Z526 107),Z4411,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1224,Z5358,Z1224,Z1224⟩,⟨Z2041,Z6346,Z2041,Z2041⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7208,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z745 71),Z4675,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u84 Z1435 84),Z5501,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z6662 u101 101),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3413,(R Z7448 u28 28),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3489,(R (R Z7525 u28 28) u101 101),(R u1 Z13 1)⟩,⟨Z794,(R Z4749 u12 12),Z794,Z794⟩,⟨(R (R Z1498 u94 94) u125 125),Z5549,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6747 u74 74),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3986 u12 12),(R (R Z7735 u28 28) u101 101),(R u7 (R u1 Z205 1) 7)⟩,⟨Z943,(R Z4877 u12 12),Z943,Z943⟩,⟨Z1726,Z5705,Z1726,Z1726⟩,⟨(R (R Z2635 u52 52) u179 179),(R Z6887 u74 74),(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩⟩,⟨⟨(R u71 Z361 71),Z4248,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1129,Z5247,Z1129,Z1129⟩,⟨(R Z1895 u53 53),Z6070,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u117 Z2864 117),(R Z7044 u74 74),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z625,Z4463,Z625,Z625⟩,⟨(R u121 Z1280 121),Z5410,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2071,Z6430,Z2071,Z2071⟩,⟨(R u126 Z3201 126),Z7295,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3548,(R Z7590 u28 28),(R u65 Z29 65)⟩,⟨Z810,(R Z4796 u12 12),Z810,Z810⟩,⟨Z1585,Z5596,Z1585,Z1585⟩,⟨(R u107 Z2440 107),Z6788,(R u107 Z2440 107),(R u107 Z2440 107)⟩⟩,⟨⟨Z290,(R Z4030 u12 12),(R (R Z7756 u28 28) u101 101),Z290⟩,⟨(R u116 (R u84 Z1006 84) 116),Z4944,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1756,Z5772,Z1756,Z1756⟩,⟨(R u116 Z2694 116),(R Z6913 u108 108),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u1 Z398 1),Z4315,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1169 71),Z5287,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z1971 u101 101) u110 110),(R (R Z6146 u74 74) u101 101),(R (R Z1971 u101 101) u110 110),(R (R Z1971 u101 101) u110 110)⟩,⟨Z2920,(R (R Z7085 u28 28) u74 74),Z2920,Z2920⟩⟩,⟨⟨Z657,Z4547,Z657,Z657⟩,⟨(R (R Z1364 u28 28) u155 155),Z5448,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6518 u108 108),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3318,(R Z7339 u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3663,Z7636,(R u1 Z45 1)⟩,⟨Z859,(R Z4818 u12 12),Z859,Z859⟩,⟨Z1638,Z5632,Z1638,Z1638⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z6835 u108 108),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩⟩,⟨⟨(R u7 Z310 7),Z4076,Z7790,(R u7 Z310 7)⟩,⟨(R Z1047 u53 53),Z5000,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u107 Z1796 107),Z5838,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u116 Z2713 116),(R Z6961 u28 28),(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R Z462 u12 12),Z4362,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1207 u20 20),Z5333,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2010 71),Z6282,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2955 121),(R (R Z7141 u74 74) u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z714 7),Z4639,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u84 Z1422 84),Z5482,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6606 u101 101),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3373,Z7404,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3757,(R (R Z7693 u28 28) u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z901 84),(R Z4842 u12 12),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u1 Z1672 1),Z5667,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6857 u101 101),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4199,(R Z7843 u108 108),(R u71 Z329 71)⟩,⟨Z1088,Z5054,Z1088,Z1088⟩,⟨(R (R Z1839 u52 52) u164 164),Z5978,(R (R Z1839 u52 52) u164 164),(R (R Z1839 u52 52) u164 164)⟩,⟨(R u126 Z2813 126),(R Z7003 u101 101),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z540,Z4422,Z540,Z540⟩,⟨Z1228,Z5370,Z1228,Z1228⟩,⟨Z2047,(R Z6362 u28 28),Z2047,Z2047⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7223 u108 108),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z751 71),Z4688,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1439,Z5513,Z1439,Z1439⟩,⟨(R (R u107 Z2240 107) u108 108),Z6686,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3422,Z7456,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3501,Z7532,(R u1 Z17 1)⟩,⟨Z798,(R Z4776 u12 12),Z798,Z798⟩,⟨(R u63 Z1557 63),Z5566,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2401,Z6759,Z2401,Z2401⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z3996 u12 12),(R Z7740 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z950 84),(R Z4884 u12 12),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1736,Z5730,Z1736,Z1736⟩,⟨(R u116 Z2644 116),(R (R Z6891 u28 28) u74 74),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 Z365 71),Z4263,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1139 7),Z5253,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1925,(R Z6086 u108 108),Z1925,Z1925⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R Z7058 u28 28) u74 74),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z632,Z4494,Z632,Z632⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5424,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2075,(R Z6454 u28 28),Z2075,Z2075⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),Z7300,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3633,(R Z7594 u28 28),(R u65 Z33 65)⟩,⟨(R u1 Z819 1),(R Z4801 u12 12),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1601 u127 127),Z5605,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2461,(R Z6802 u108 108),Z2461,Z2461⟩⟩,⟨⟨Z294,(R Z4042 u12 12),(R (R Z7763 u28 28) u108 108),Z294⟩,⟨(R u84 Z1010 84),Z4958,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1760,Z5780,Z1760,Z1760⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z6922 u28 28),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u65 Z428 65),Z4322,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1175 71),Z5295,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z1976 u110 110),Z6182,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2928,(R (R Z7097 u28 28) u74 74),Z2928,Z2928⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z4568,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1378,Z5454,Z1378,Z1378⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6542 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3323,(R Z7355 u28 28),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3690,(R Z7647 u28 28),(R u65 Z67 65)⟩,⟨Z873,(R Z4823 u12 12),Z873,Z873⟩,⟨Z1642,Z5638,Z1642,Z1642⟩,⟨(R (R Z2506 u108 108) u110 110),(R (R Z6842 u28 28) u101 101),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩⟩,⟨⟨(R u7 Z316 7),Z4092,(R Z7799 u108 108),(R u7 Z316 7)⟩,⟨Z1054,Z5018,Z1054,Z1054⟩,⟨Z1814,Z5845,Z1814,Z1814⟩,⟨(R u117 Z2758 117),(R Z6976 u101 101),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z493,Z4372,Z493,Z493⟩,⟨(R u84 Z1213 84),Z5344,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2022 71),(R Z6310 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2962 121),(R (R Z7154 u74 74) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z722 7),Z4654,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1426,Z5488,Z1426,Z1426⟩,⟨(R (R (R Z2188 u74 74) u108 108) u110 110),Z6626,(R (R (R Z2188 u74 74) u108 108) u110 110),(R (R (R Z2188 u74 74) u108 108) u110 110)⟩,⟨Z3380,Z7427,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3854,(R Z7699 u101 101),(R Z164 u20 20)⟩,⟨(R u84 Z905 84),(R Z4847 u12 12),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1695 65),Z5682,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z6863 u101 101),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z333 71),Z4213,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5206,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1848,Z5998,Z1848,Z1848⟩,⟨Z2825,(R Z7016 u101 101),Z2825,Z2825⟩⟩,⟨⟨(R Z593 u74 74),Z4431,(R Z593 u74 74),(R Z593 u74 74)⟩,⟨(R u57 Z1242 57),Z5379,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2053,(R Z6378 u101 101),Z2053,Z2053⟩,⟨(R u121 Z3048 121),(R Z7250 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z774,Z4703,Z774,Z774⟩,⟨Z1461,Z5519,Z1461,Z1461⟩,⟨Z2256,(R Z6721 u28 28),Z2256,Z2256⟩,⟨Z3428,Z7463,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3517,(R Z7557 u108 108),(R u65 Z21 65)⟩,⟨Z802,(R Z4784 u12 12),Z802,Z802⟩,⟨(R u63 Z1562 63),Z5579,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u63 Z2415 63),Z6771,(R u63 Z2415 63),(R u63 Z2415 63)⟩⟩,⟨⟨Z268,(R Z4010 u12 12),(R (R Z7744 u28 28) u108 108),Z268⟩,⟨(R u84 Z997 84),(R Z4891 u12 12),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1743,Z5750,Z1743,Z1743⟩,⟨(R u116 Z2649 116),(R (R Z6895 u74 74) u101 101),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z369 71),Z4283,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1146 7),Z5269,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z6110 u74 74),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R Z7068 u74 74),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z644,Z4505,Z644,Z644⟩,⟨(R (R Z1337 u74 74) u94 94),Z5433,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2079,Z6474,Z2079,Z2079⟩,⟨(R u126 Z3301 126),Z7312,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3641,(R Z7601 u108 108),(R u1 Z37 1)⟩,⟨(R u65 Z843 65),(R Z4807 u12 12),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1605 u127 127),Z5612,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6813,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z298,Z4056,(R Z7772 u108 108),Z298⟩,⟨(R u116 (R u84 Z1015 84) 116),Z4983,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1764,Z5818,Z1764,Z1764⟩,⟨(R u116 Z2704 116),(R Z6928 u108 108),(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨Z446,Z4339,Z446,Z446⟩,⟨Z1191,Z5310,Z1191,Z1191⟩,⟨(R u7 Z1986 7),(R Z6218 u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2945 57),(R Z7119 u74 74),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),Z4581,(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨Z1386,Z5462,Z1386,Z1386⟩,⟨(R u121 Z2128 121),(R Z6558 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3328,(R Z7366 u108 108),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z88,Z3696,(R Z7667 u101 101),Z88⟩,⟨(R Z886 u20 20),(R Z4830 u12 12),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R Z1653 u94 94),Z5645,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u57 Z2516 57),(R Z6847 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4103,Z7811,(R u71 Z320 71)⟩,⟨(R u117 Z1062 117),Z5033,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1822,Z5860,Z1822,Z1822⟩,⟨(R (R u117 (R Z2770 u101 101) 117) u125 125),(R Z6992 u28 28),(R (R u117 (R Z2770 u101 101) 117) u125 125),(R (R u117 (R Z2770 u101 101) 117) u125 125)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z4391,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R u84 Z1220 84),Z5352,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2032,(R Z6326 u101 101),Z2032,Z2032⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7167 u74 74) u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z736 71),Z4665,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1430,Z5494,Z1430,Z1430⟩,⟨(R u107 Z2232 107),Z6642,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3386,(R Z7444 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3898,Z7713,(R u84 Z183 84)⟩,⟨Z915,(R Z4856 u12 12),Z915,Z915⟩,⟨Z1712,Z5688,Z1712,Z1712⟩,⟨(R u116 Z2589 116),(R (R Z6870 u101 101) u108 108),(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u7 Z337 7),Z4224,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1114,Z5214,Z1114,Z1114⟩,⟨(R u116 Z1856 116),(R Z6014 u108 108),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u63 Z2842 63),(R Z7022 u101 101),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R Z597 u108 108),Z4441,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u121 Z1265 121),Z5394,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2058,Z6398,Z2058,Z2058⟩,⟨Z3071,(R Z7272 u101 101),Z3071,Z3071⟩⟩,⟨⟨(R Z781 u12 12),Z4724,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5527,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2267 u12 12) u43 43),(R Z6734 u74 74),(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3445,(R Z7491 u28 28),Z3445,Z3445⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38952 ok38952)
