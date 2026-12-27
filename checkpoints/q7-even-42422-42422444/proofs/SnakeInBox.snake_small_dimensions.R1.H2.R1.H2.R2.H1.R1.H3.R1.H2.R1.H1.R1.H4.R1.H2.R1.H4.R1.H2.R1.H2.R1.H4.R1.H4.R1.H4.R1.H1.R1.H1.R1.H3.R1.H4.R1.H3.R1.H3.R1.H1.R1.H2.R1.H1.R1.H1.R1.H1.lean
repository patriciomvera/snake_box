import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s31205 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 83572212629528) (lf 155653) (lf 155653)) (node (lf 99517413499043) (lf 85769021243420) (lf 99517413499043) (lf 99517413499043)) (node (lf 127007083520195) (lf 1026938369496318038) (lf 127007083520195) (lf 127007083520195)) (node (lf 132507057856721) (lf 999903577189629972) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 352267) (lf 125353654517818) (lf 352267) (lf 352267)) (node (lf 97318390292645) (lf 1116987273641672748) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966989007) (lf 137999715434516) (lf 14966989007) (lf 14966989007)) (node (lf 210014640521278) (lf 15570599972) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 5570256915) (lf 6641602569237720039448) (lf 5570256915) (lf 5570256915)) (node (lf 12282405043) (lf 100062001053750) (lf 12282405043) (lf 12282405043)) (node (lf 2040009) (lf 1130517866820010022) (lf 2040009) (lf 2040009)) (lf 3227943)) (node (node (lf 103914654638235) (lf 8855464059666025971736) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738356162593) (lf 126450683035706) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407277777123) (lf 6494019600652427411464) (lf 131407277777123) (lf 131407277777123)) (lf 3277151))) (node (node (node (lf 1335431) (lf 1026906486276390940) (lf 1335431) (lf 1335431)) (node (lf 10846928735012479320070) (lf 7896017206044386557996) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1477224663142137864) (lf 125351439925338) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 679987) (lf 114359276273686) (lf 679987) (lf 679987))) (node (node (lf 11610988677) (lf 963880280480464968) (lf 11610988677) (lf 11610988677)) (node (lf 4228259887) (lf 819754094670823476) (lf 4228259887) (lf 4228259887)) (node (lf 12396716465226540187664) (lf 1130500273559961622) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3326211) (lf 107763548586026) (lf 3326211) (lf 3326211))) (node (node (lf 1237015) (lf 8486313005409049673752) (lf 1237015) (lf 1237015)) (node (lf 12617949348) (lf 900819987475267638) (lf 12617949348) (lf 12617949348)) (node (lf 53332690034775) (lf 1130512369932877872) (lf 53332690034775) (lf 53332690034775)) (lf 3473717)) (node (node (lf 6375596055) (lf 7084360458003596869660) (lf 6375596055) (lf 6375596055)) (node (lf 1153027620096835744) (lf 8486403099391829803072) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 136904835916005) (lf 6272568601973985820684) (lf 136904835916005) (lf 136904835916005)) (lf 3441003))) (node (node (node (lf 2483200005) (lf 1116987274916986924) (lf 2483200005) (lf 2483200005)) (node (lf 15637815463) (lf 8855256905078282829868) (lf 15637815463) (lf 15637815463)) (node (lf 15638012041) (lf 8855473108646722584676) (lf 15638012041) (lf 15638012041)) (node (lf 8121147479) (lf 91269800181786) (lf 8121147479) (lf 8121147479))) (node (node (lf 1433735) (lf 1117010364392734806) (lf 1433735) (lf 1433735)) (node (lf 35737416622125) (lf 8412580087702768582708) (lf 35737416622125) (lf 35737416622125)) (node (lf 1761491) (lf 1130512368456482842) (lf 1761491) (lf 1761491)) (node (lf 3260685) (lf 111063425695806) (lf 3260685) (lf 3260685))) (node (node (lf 18143619768341) (lf 83569326637080) (lf 18143619768341) (lf 18143619768341)) (node (lf 1107989974220161174) (lf 1116992771199811638) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6913040483) (lf 1130525565012131902) (lf 6913040483) (lf 6913040483)) (lf 3473729)) (node (node (lf 88521156264080) (lf 819740901202378780) (lf 88521156264080) (lf 88521156264080)) (node (lf 15235375299) (lf 105560230592576) (lf 15235375299) (lf 15235375299)) (node (lf 16175145161) (lf 7305703363693911605260) (lf 16175145161) (lf 16175145161)) (lf 3449251))) (node (node (node (lf 1237127) (lf 100064887046198) (lf 1237127) (lf 1237127)) (node (lf 58827831861283) (lf 900814489917128748) (lf 58827831861283) (lf 58827831861283)) (node (lf 15906513037) (lf 1130525561388253192) (lf 15906513037) (lf 15906513037)) (node (lf 25233924214) (lf 111061412429856) (lf 25233924214) (lf 25233924214))) (node (node (lf 10805715085) (lf 1117018060974129252) (lf 10805715085) (lf 10805715085)) (node (lf 12953460909) (lf 98963160776756) (lf 12953460909) (lf 12953460909)) (node (lf 14430134423) (lf 138004279853088) (lf 14430134423) (lf 14430134423)) (node (lf 3293463) (lf 15570960464) (lf 3293463) (lf 3293463))) (node (node (lf 85232590831888008332066826) (lf 8412679151501408124952) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356244535) (lf 1026926274868150330) (lf 35738356244535) (lf 35738356244535)) (node (lf 195719848542244) (lf 138004683014238) (lf 195719848542244) (lf 195719848542244)) (lf 3244363)) (node (node (lf 15235080355) (lf 864776897476165660) (lf 15235080355) (lf 15235080355)) (node (lf 13490495621) (lf 1117002666804461640) (lf 13490495621) (lf 13490495621)) (node (lf 131957436235982) (lf 891800691847462932) (lf 131957436235982) (lf 131957436235982)) (lf 117656804573195)))) (node (node (node (node (lf 155659) (lf 83571944275992) (lf 155659) (lf 155659)) (node (lf 11611185285) (lf 1035913683048071196) (lf 11611185285) (lf 11611185285)) (node (lf 7896134315035445444742) (lf 1117010363385905238) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 141303419314353) (lf 7305604289999667413014) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1400971) (lf 136348770959418) (lf 1400971) (lf 1400971)) (node (lf 97318390243469) (lf 1080958476085887020) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714443) (lf 2056212) (lf 16040714443) (lf 16040714443)) (node (lf 17248952513) (lf 104464745218086) (lf 17248952513) (lf 17248952513))) (node (node (lf 12013756563) (lf 774702704831594520) (lf 12013756563) (lf 12013756563)) (node (lf 12282388627) (lf 1080963973643714614) (lf 12282388627) (lf 12282388627)) (node (lf 136353804779672) (lf 1130500274902138922) (lf 136353804779672) (lf 136353804779672)) (lf 3162411)) (node (node (lf 103364831715482) (lf 774704901707366428) (lf 103364831715482) (lf 103364831715482)) (node (lf 106115691421873) (lf 125351037239354) (lf 106115691421873) (lf 106115691421873)) (node (lf 131407277777095) (lf 107761266884616) (lf 131407277777095) (lf 131407277777095)) (lf 3514795))) (node (node (node (lf 1597579) (lf 1116978478555529244) (lf 1597579) (lf 1597579)) (node (lf 12282290339) (lf 8486313016404165951532) (lf 12282290339) (lf 12282290339)) (node (lf 14027399367) (lf 1080990361923141722) (lf 14027399367) (lf 14027399367)) (node (lf 2023635) (lf 1044939577221431318) (lf 2023635) (lf 2023635))) (node (node (lf 647185) (lf 1026930675263766600) (lf 647185) (lf 647185)) (node (lf 11879702699) (lf 900818886352912436) (lf 11879702699) (lf 11879702699)) (node (lf 132505178595529) (lf 1130514567211335702) (lf 132505178595529) (lf 132505178595529)) (node (lf 3514795) (lf 15570649130) (lf 3514795) (lf 3514795))) (node (node (lf 47832447049751) (lf 7084369463003828371480) (lf 47832447049751) (lf 47832447049751)) (node (lf 11437512784544503578662) (lf 9150485880549023481910) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 105784551419033653416149022) (lf 138004279984176) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3424567)) (node (node (lf 53330676293663) (lf 810733701276532764) (lf 53330676293663) (lf 53330676293663)) (node (lf 5570601027) (lf 963875879816708160) (lf 5570601027) (lf 5570601027)) (node (lf 132506789404873) (lf 6272586616372495335436) (lf 132506789404873) (lf 132506789404873)) (lf 3408241))) (node (node (node (lf 11074084997) (lf 98962086723595) (lf 11074084997) (lf 11074084997)) (node (lf 15637717129) (lf 94564040261676) (lf 15637717129) (lf 15637717129)) (node (lf 58829979607107) (lf 1130485978969063432) (lf 58829979607107) (lf 58829979607107)) (node (lf 974903) (lf 104463939911706) (lf 974903) (lf 974903))) (node (node (lf 1187857) (lf 125351037190155) (lf 1187857) (lf 1187857)) (node (lf 62126769446929) (lf 900818887963639860) (lf 62126769446929) (lf 62126769446929)) (node (lf 14430134419) (lf 138004279803930) (lf 14430134419) (lf 14430134419)) (node (lf 3244303) (lf 108864805060676) (lf 3244303) (lf 3244303))) (node (node (lf 1261025489527685140) (lf 864774697379168280) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 34638576050203) (lf 1080963973644025910) (lf 34638576050203) (lf 34638576050203)) (node (lf 6913024067) (lf 1130517868967493702) (lf 6913024067) (lf 6913024067)) (lf 3195205)) (node (node (lf 1335331) (lf 963856087936090140) (lf 1335331) (lf 1335331)) (node (lf 1459205866317692932) (lf 1026926275271098432) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 199018786078794) (lf 122055186694156) (lf 199018786078794) (lf 199018786078794)) (lf 3187075))) (node (node (node (lf 9739988966106397196292) (lf 1080963975187660854) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 783720904639398026) (lf 963864884297777196) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 129756332376204) (lf 1130493675819008012) (lf 129756332376204) (lf 129756332376204)) (node (lf 16712130793) (lf 15973220384) (lf 16712130793) (lf 16712130793))) (node (node (lf 11879456905) (lf 6346382606463792283672) (lf 11879456905) (lf 11879456905)) (node (lf 132504104607917) (lf 1035926877187604532) (lf 132504104607917) (lf 132504104607917)) (node (lf 16577650887) (lf 1130500274499485732) (lf 16577650887) (lf 16577650887)) (node (lf 3162395) (lf 1044946177512521798) (lf 3162395) (lf 3162395))) (node (node (lf 85772310036618) (lf 1026904284635807768) (lf 85772310036618) (lf 85772310036618)) (node (lf 4362592311) (lf 109957203165242) (lf 4362592311) (lf 4362592311)) (node (lf 125909316706469) (lf 6493884492663606050824) (lf 125909316706469) (lf 125909316706469)) (lf 3178833)) (node (node (lf 1351717) (lf 8486403079600620503068) (lf 1351717) (lf 1351717)) (node (lf 15369543813) (lf 1080973869248675912) (lf 15369543813) (lf 15369543813)) (node (lf 1080995317645164718) (lf 11006148628) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 810731504870522904)))) (node (node (node (node (lf 548899) (lf 819740903416971292) (lf 548899) (lf 548899)) (node (lf 15369281669) (lf 8486529180390187106332) (lf 15369281669) (lf 15369281669)) (node (lf 8486466157489704943750) (lf 8855473100950141190230) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9445818464107210014896) (lf 90170020102166) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 9887580933094851559428) (lf 105562445135936) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8707709976289488486564) (lf 1035922479409578028) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781650092566125297862) (lf 138002668584980) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3195139) (lf 114360350015526) (lf 3195139) (lf 3195139))) (node (node (lf 29138736029715) (lf 774702705905336344) (lf 29138736029715) (lf 29138736029715)) (node (lf 169328347856932) (lf 864791190053584950) (lf 169328347856932) (lf 169328347856932)) (node (lf 6107521051) (lf 1130512369530224682) (lf 6107521051) (lf 6107521051)) (lf 3522861)) (node (node (lf 2214846491) (lf 774704903854850076) (lf 2214846491) (lf 2214846491)) (node (lf 141300197744801) (lf 136347495694394) (lf 141300197744801) (lf 141300197744801)) (node (lf 135805726941351) (lf 122054918258696) (lf 135805726941351) (lf 135805726941351)) (lf 3457381))) (node (node (node (lf 7158066364012550996100) (lf 900814492802809900) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15503646887) (lf 7084369473998944649260) (lf 15503646887) (lf 15503646887)) (node (lf 14027399365) (lf 1117024657037197402) (lf 14027399365) (lf 14027399365)) (node (lf 2056371) (lf 8191246163922941165590) (lf 2056371) (lf 2056371))) (node (node (lf 647215) (lf 1117002667811340360) (lf 647215) (lf 647215)) (node (lf 11745452199) (lf 1026919677798334516) (lf 11745452199) (lf 11745452199)) (node (lf 132505178546321) (lf 138004682424342) (lf 132505178546321) (lf 132505178546321)) (node (lf 3211529) (lf 107763951239216) (lf 3211529) (lf 3211529))) (node (node (lf 100615582834835) (lf 819738701508034584) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015642841239) (lf 8486466144289054965814) (lf 105015642841239) (lf 105015642841239)) (node (lf 14967029966) (lf 16845979722) (lf 14967029966) (lf 14967029966)) (lf 3391803)) (node (node (lf 35736342700049) (lf 819740897981153308) (lf 35736342700049) (lf 35736342700049)) (node (lf 13356277955) (lf 105559559454784) (lf 13356277955) (lf 13356277955)) (node (lf 15638257865) (lf 87970325725196) (lf 15638257865) (lf 15638257865)) (lf 3539313))) (node (node (node (lf 13221798021) (lf 1116991672695062580) (lf 13221798021) (lf 13221798021)) (node (lf 1044931881714614408) (lf 1116987273641410604) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 113263322349706) (lf 1130494775062216712) (lf 113263322349706) (lf 113263322349706)) (node (lf 16712130791) (lf 15570518042) (lf 16712130791) (lf 16712130791))) (node (node (lf 5435957261) (lf 9329000538) (lf 5435957261) (lf 5435957261)) (node (lf 91882494649641645491191824) (lf 963869282746941492) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 52232641470535) (lf 1130496975696117792) (lf 52232641470535) (lf 52232641470535)) (node (lf 3178773) (lf 111063962566726) (lf 3178773) (lf 3178773))) (node (node (lf 10268893321) (lf 864774698452910104) (lf 10268893321) (lf 10268893321)) (node (lf 1414162721943142426) (lf 8855464076158700388406) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15369789635) (lf 1130517869235929162) (lf 15369789635) (lf 15369789635)) (lf 3227975)) (node (node (lf 2886000675) (lf 85769020981276) (lf 2886000675) (lf 2886000675)) (node (lf 125907571876035) (lf 9150666030031676768320) (lf 125907571876035) (lf 125907571876035)) (node (lf 16175177957) (lf 1044939576550342668) (lf 16175177957) (lf 16175177957)) (lf 3383707))) (node (node (node (lf 9740205143287027277830) (lf 109960491499578) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1417261) (lf 963864885371519020) (lf 1417261) (lf 1417261)) (node (lf 5436465227) (lf 1130507969470382092) (lf 5436465227) (lf 5436465227)) (node (lf 2056429) (lf 1071978767843049504) (lf 2056429) (lf 2056429))) (node (node (lf 14027202705) (lf 7379400274593406222360) (lf 14027202705) (lf 14027202705)) (node (lf 16174686353) (lf 8486529193584326639668) (lf 16174686353) (lf 16174686353)) (node (lf 122609976533143) (lf 1130525563267301412) (lf 122609976533143) (lf 122609976533143)) (lf 3326235)) (node (node (lf 18143888236557) (lf 1116976278525394968) (lf 18143888236557) (lf 18143888236557)) (node (lf 4228309039) (lf 1080973869248479290) (lf 4228309039) (lf 4228309039)) (node (lf 1062977070778040484) (lf 7305586267904576503816) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3293521)) (node (node (lf 29140078338053) (lf 963856088607408156) (lf 29140078338053) (lf 29140078338053)) (node (lf 47834058006599) (lf 1080973869248757832) (lf 47834058006599) (lf 47834058006599)) (node (lf 24696987696) (lf 11811553300) (lf 24696987696) (lf 24696987696)) (lf 864774700399067160)))) (node (node (node (node (lf 1204357) (lf 85768349646855) (lf 1204357) (lf 1204357)) (node (lf 8412526040113556504708) (lf 6715425585324827770924) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120453641) (lf 7114326106) (lf 44535120453641) (lf 44535120453641)) (node (lf 9445818463007429755056) (lf 7305703369191469744150) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10537279629) (lf 105560230330379) (lf 10537279629) (lf 10537279629)) (node (lf 8707709976289488437388) (lf 7084369478396991160372) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62128917192777) (lf 1130491477466808342) (lf 62128917192777) (lf 62128917192777)) (node (lf 3260675) (lf 1044943976341749798) (lf 3260675) (lf 3260675))) (node (node (lf 83417800140907063963435012) (lf 7379508360984463310872) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103366241173668) (lf 864791191127326774) (lf 103366241173668) (lf 103366241173668)) (node (lf 745501) (lf 138004279935018) (lf 745501) (lf 745501)) (lf 3309873)) (node (node (lf 2080595991) (lf 774704904928591900) (lf 2080595991) (lf 2080595991)) (node (lf 1153027620231151792) (lf 126450951569466) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 9076843046387410583718) (lf 9395404812) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3408231))) (node (node (node (lf 4630585349) (lf 94564442800135) (lf 4630585349) (lf 4630585349)) (node (lf 11879637157) (lf 819749696624312364) (lf 11879637157) (lf 11879637157)) (node (lf 128106595131529) (lf 1117018059967332448) (lf 128106595131529) (lf 128106595131529)) (node (lf 1126035161941164210) (lf 7010483408616565243930) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1433745) (lf 1026938372113596502) (lf 1433745) (lf 1433745)) (node (lf 16040452263) (lf 7379562419573154644020) (lf 16040452263) (lf 16040452263)) (node (lf 5839151171) (lf 1130500273828397082) (lf 5839151171) (lf 5839151171)) (node (lf 3326217) (lf 7305793455477668479024) (lf 3326217) (lf 3326217))) (node (node (lf 7896026202252887867526) (lf 8855256894083166552088) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802505322647) (lf 1026920777310224438) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332689952801) (lf 2056430) (lf 53332689952801) (lf 53332689952801)) (lf 3350935)) (node (node (lf 87046200935750735069642768) (lf 819740900128636956) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13624729795) (lf 1080969471202115648) (lf 13624729795) (lf 13624729795)) (node (lf 16712016101) (lf 91268860657676) (lf 16712016101) (lf 16712016101)) (lf 3252619))) (node (node (node (lf 188423) (lf 900819990092513334) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 8412580083304722071596) (lf 1400875) (lf 1400875)) (node (lf 13624713357) (lf 1130507969201946632) (lf 13624713357) (lf 13624713357)) (node (lf 16577781943) (lf 91270202834976) (lf 16577781943) (lf 16577781943))) (node (node (lf 3288604689) (lf 126450683084811) (lf 3288604689) (lf 3288604689)) (node (lf 106114751783085) (lf 9150548929844295155764) (lf 106114751783085) (lf 106114751783085)) (node (lf 12618104422856248672278) (lf 1130512368859136032) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3162391) (lf 15973531718) (lf 3162391) (lf 3162391))) (node (node (lf 32437673631771) (lf 900803495471939608) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685058221) (lf 900825483422728250) (lf 12685058221) (lf 12685058221)) (node (lf 1035953273856082082) (lf 1130525566220091472) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3457353)) (node (node (lf 12013838499) (lf 864776896402423836) (lf 12013838499) (lf 12013838499)) (node (lf 1646789) (lf 109957605965896) (lf 1646789) (lf 1646789)) (node (lf 15906676909) (lf 855768595756695572) (lf 15906676909) (lf 15906676909)) (lf 3506559))) (node (node (node (lf 13490135177) (lf 6442926087) (lf 13490135177) (lf 13490135177)) (node (lf 26941055082509) (lf 1026915279752085548) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 138004279689228) (lf 6375989323) (lf 6375989323)) (node (lf 1941693) (lf 7305703376888051138596) (lf 1941693) (lf 1941693))) (node (node (lf 5570207763) (lf 8412417942723020161048) (lf 5570207763) (lf 5570207763)) (node (lf 3691421747) (lf 864791188308705334) (lf 3691421747) (lf 3691421747)) (node (lf 1761433) (lf 16845684774) (lf 1761433) (lf 1761433)) (lf 3277089)) (node (node (lf 2214830101) (lf 1080947480969609240) (lf 2214830101) (lf 2214830101)) (node (lf 12886466734) (lf 1035945568885194810) (lf 12886466734) (lf 12886466734)) (node (lf 1892455) (lf 6272631650169745866760) (lf 1892455) (lf 1892455)) (lf 3490135)) (node (node (lf 10773348923200854310916) (lf 8855401011470265925660) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 56630687948871) (lf 1035945568885227606) (lf 56630687948871) (lf 56630687948871)) (node (lf 132507192074417) (lf 13959299092) (lf 132507192074417) (lf 132507192074417)) (lf 83572212580376))))) (node (node (node (node (node (lf 286725) (lf 1026904286984699928) (lf 286725) (lf 286725)) (node (lf 125905692565667) (lf 1080949679992815644) (lf 125905692565667) (lf 125905692565667)) (node (lf 127008023060679) (lf 1035945568885276758) (lf 127008023060679) (lf 127008023060679)) (node (lf 132507057856689) (lf 127556100014100) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 614411) (lf 9060565050) (lf 614411) (lf 614411)) (node (lf 97318390292621) (lf 1026915279752134700) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040730831) (lf 137999849668628) (lf 16040730831) (lf 16040730831)) (node (lf 210014640521278) (lf 93469628776486) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 10403111059) (lf 6715389545532692463640) (lf 10403111059) (lf 10403111059)) (node (lf 12148170915) (lf 1026920777309962294) (lf 12148170915) (lf 12148170915)) (node (lf 1646745) (lf 1130525563401519142) (lf 1646745) (lf 1646745)) (lf 3260711)) (node (node (lf 103914386186381) (lf 1035911484293300248) (lf 103914386186381) (lf 103914386186381)) (node (lf 175926223028272) (lf 7114276922) (lf 175926223028272) (lf 175926223028272)) (node (lf 128108608643271) (lf 93467615510536) (lf 128108608643271) (lf 128108608643271)) (lf 3318163))) (node (node (node (lf 1597575) (lf 1035913685262712860) (lf 1597575) (lf 1597575)) (node (lf 10847144907794593103878) (lf 810742496966901804) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912455614661) (lf 1080989262411497562) (lf 114912455614661) (lf 114912455614661)) (node (lf 1666396739890462770) (lf 122055857782806) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 11611119757) (lf 109960223211592) (lf 11611119757) (lf 11611119757)) (node (lf 3154468903) (lf 8412535051706494795828) (lf 3154468903) (lf 3154468903)) (node (lf 12396716473473078771728) (lf 16845553686) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 3350935) (lf 108863060230186) (lf 3350935) (lf 3350935))) (node (node (lf 30238650343447) (lf 8855247886883911794712) (lf 30238650343447) (lf 30238650343447)) (node (lf 1499191) (lf 8486403093894271664182) (lf 1499191) (lf 1499191)) (node (lf 6510338139) (lf 1130514568956166192) (lf 6510338139) (lf 6510338139)) (lf 3522869)) (node (node (lf 6375858207) (lf 7379508363183486566428) (lf 6375858207) (lf 6375858207)) (node (lf 1597507) (lf 900825485704495168) (lf 1597507) (lf 1597507)) (node (lf 128108608659657) (lf 6493929530858903093260) (lf 128108608659657) (lf 128108608659657)) (lf 3457387))) (node (node (node (lf 4630683653) (lf 864790088797028359) (lf 4630683653) (lf 4630683653)) (node (lf 15637733513) (lf 864785690750566444) (lf 15637733513) (lf 15637733513)) (node (lf 8560226109437932765320) (lf 1080989262411546724) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8121147447) (lf 7305658335394219212826) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695879) (lf 6443188231) (lf 1695879) (lf 1695879)) (node (lf 62126769446959) (lf 8486367063997741006900) (lf 62126769446959) (lf 62126769446959)) (node (lf 1728707) (lf 1130514567479771162) (lf 1728707) (lf 1728707)) (node (lf 3326221) (lf 122058542137406) (lf 3326221) (lf 3326221))) (node (node (lf 13745439023113) (lf 1026904284635545624) (lf 13745439023113) (lf 13745439023113)) (node (lf 1107986125593821334) (lf 1026920777310273590) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 7181475939) (lf 138004280098878) (lf 7181475939) (lf 7181475939)) (lf 3522881)) (node (node (lf 105563922071704) (lf 8855256896282189807644) (lf 105563922071704) (lf 105563922071704)) (node (lf 1613893) (lf 1080969471202164800) (lf 1613893) (lf 1613893)) (node (lf 16712016073) (lf 108861046964236) (lf 16712016073) (lf 16712016073)) (lf 3473785))) (node (node (node (lf 1368199) (lf 1026920779659116598) (lf 1368199) (lf 1368199)) (node (lf 90067113590792198824411146) (lf 8486403088396713525292) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15906414733) (lf 138004279656456) (lf 15906414733) (lf 15906414733)) (node (lf 25233924214) (lf 114359947362336) (lf 25233924214) (lf 25233924214))) (node (node (lf 11879456909) (lf 1117019160485757030) (lf 11879456909) (lf 11879456909)) (node (lf 11879686289) (lf 1080962874132348980) (lf 11879686289) (lf 11879686289)) (node (lf 14967038151) (lf 138004682506272) (lf 14967038151) (lf 14967038151)) (node (lf 3326231) (lf 15571075166) (lf 3326231) (lf 3326231))) (node (node (lf 85232590957989897477251082) (lf 8486466127796380549144) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738356244527) (lf 1035933474257109050) (lf 35738356244527) (lf 35738356244527)) (node (lf 1603336999258325028) (lf 16846274792) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3260747)) (node (node (lf 12013887651) (lf 8855301932278463594524) (lf 12013887651) (lf 12013887651)) (node (lf 125907571875973) (lf 1026930672914923592) (lf 125907571875973) (lf 125907571875973)) (node (lf 131957436235950) (lf 127554086502420) (lf 131957436235950) (lf 131957436235950)) (lf 702645113813434392)))) (node (node (node (node (lf 548875) (lf 1080947482513244184) (lf 548875) (lf 548875)) (node (lf 15369347237) (lf 85769021292572) (lf 15369347237) (lf 15369347237)) (node (lf 8486430125394151096454) (lf 8486529212276024311894) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789224625) (lf 87970996813846) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1663115) (lf 900825487919087680) (lf 1663115) (lf 1663115)) (node (lf 103915728511117) (lf 1116987273641721900) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966972615) (lf 138001460477972) (lf 14966972615) (lf 14966972615)) (node (lf 141303889133760) (lf 107763280150566) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 14161240211) (lf 774702705234247704) (lf 14161240211) (lf 14161240211)) (node (lf 819754100241744018) (lf 1116992771199549494) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 6376087627) (lf 16845717546) (lf 6376087627) (lf 6376087627)) (lf 3195179)) (node (node (lf 846764701413228684) (lf 7084324429206577840156) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115691421857) (lf 126450683084858) (lf 106115691421857) (lf 106115691421857)) (node (lf 131407277777063) (lf 108860778528776) (lf 131407277777063) (lf 131407277777063)) (lf 3375461))) (node (node (node (lf 1335443) (lf 1116978478823964700) (lf 1335443) (lf 1335443)) (node (lf 15503515811) (lf 8855247897879028072492) (lf 15503515811) (lf 15503515811)) (node (lf 114912455614601) (lf 1117019159478976602) (lf 114912455614601) (lf 114912455614601)) (node (lf 2023603) (lf 7305793441184017317910) (lf 2023603) (lf 2023603))) (node (node (lf 385035) (lf 1035937874518523976) (lf 385035) (lf 385035)) (node (lf 11879702695) (lf 963869282075623476) (lf 11879702695) (lf 11879702695)) (node (lf 16174948553) (lf 1130517865746268182) (lf 16174948553) (lf 16174948553)) (node (lf 3547567) (lf 7305766430581369323562) (lf 3547567) (lf 3547567))) (node (node (lf 84022336846697872777953286) (lf 7379517368183718068248) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11437512784544503578646) (lf 963870381855916086) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14967029966) (lf 138004682637360) (lf 14967029966) (lf 14967029966)) (lf 3506487)) (node (node (lf 35736342732825) (lf 8412526031313100505116) (lf 35736342732825) (lf 35736342732825)) (node (lf 5033746499) (lf 8412679173491640680512) (lf 5033746499) (lf 5033746499)) (node (lf 16175145191) (lf 84671790792716) (lf 16175145191) (lf 16175145191)) (lf 3441009))) (node (node (node (lf 13221568645) (lf 98965375369268) (lf 13221568645) (lf 13221568645)) (node (lf 15637815433) (lf 94564442914860) (lf 15637815433) (lf 15637815433)) (node (lf 12175256455500754599946) (lf 1130488177992351752) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7986798679) (lf 108861986488346) (lf 7986798679) (lf 7986798679))) (node (node (lf 1140957193) (lf 125353654517850) (lf 1140957193) (lf 1140957193)) (node (lf 11215908654132681342992) (lf 8486403092794760036404) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1728709) (lf 138004682457114) (lf 1728709) (lf 1728709)) (node (lf 3260687) (lf 114362363281476) (lf 3260687) (lf 3260687))) (node (node (lf 1261025489527668744) (lf 864774697781821464) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1414164371814629418) (lf 1116992771199860790) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6913024035) (lf 1130525565549002822) (lf 6913024035) (lf 6913024035)) (lf 3227973)) (node (node (lf 2617548835) (lf 85767947239452) (lf 2617548835) (lf 2617548835)) (node (lf 11953940559313576148996) (lf 8855464081656258527296) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 199018786078762) (lf 15570403340) (lf 199018786078762) (lf 199018786078762)) (lf 3219847))) (node (node (node (lf 79791760533807327459983364) (lf 1116992772206690358) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 95669055742090) (lf 963864884700430380) (lf 95669055742090) (lf 95669055742090)) (node (lf 129755929673868) (lf 1130494775330652172) (lf 129755929673868) (lf 129755929673868)) (node (lf 17249018089) (lf 8191210140623480274976) (lf 17249018089) (lf 17249018089))) (node (node (lf 14026940553) (lf 6641530511643681980440) (lf 14026940553) (lf 14026940553)) (node (lf 132503030833297) (lf 98963160825908) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430036119) (lf 16845668388) (lf 14430036119) (lf 14430036119)) (node (lf 3195163) (lf 130857454583878) (lf 3195163) (lf 3195163))) (node (node (lf 10403070090) (lf 1035911484024766488) (lf 10403070090) (lf 10403070090)) (node (lf 4228341815) (lf 109957605818426) (lf 4228341815) (lf 4228341815)) (node (lf 130307766132933) (lf 76974940848136) (lf 130307766132933) (lf 130307766132933)) (lf 3211601)) (node (node (lf 29140078338083) (lf 900805694495195164) (lf 29140078338083) (lf 29140078338083)) (node (lf 15369543813) (lf 1117002666804510792) (lf 15369543813) (lf 15369543813)) (node (lf 131407076245678) (lf 11140382740) (lf 131407076245678) (lf 131407076245678)) (lf 810731499300257803)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900805696441352220) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 8855464061865049227292) (lf 99517413499013) (lf 99517413499013)) (node (lf 1646665) (lf 9150621006130030886998) (lf 1646665) (lf 1646665)) (node (lf 8892402629997261095088) (lf 91269531746326) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 9887652990688889487364) (lf 105562176749632) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8707655931444491223180) (lf 1080958476085968940) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1712209) (lf 138003608223764) (lf 1712209) (lf 1712209)) (node (lf 3219847) (lf 122056931524646) (lf 3219847) (lf 3219847))) (node (node (lf 29139004465171) (lf 8855211858086892765208) (lf 29139004465171) (lf 29139004465171)) (node (lf 169328347856916) (lf 864791190456238134) (lf 169328347856916) (lf 169328347856916)) (node (lf 52232909840411) (lf 1130514568553513002) (lf 52232909840411) (lf 52232909840411)) (lf 3178801)) (node (node (lf 2214846487) (lf 774704904257503260) (lf 2214846487) (lf 2214846487)) (node (lf 106115557105825) (lf 1035953265466703930) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407143297191) (lf 15570370568) (lf 131407143297191) (lf 131407143297191)) (lf 3506533))) (node (node (node (lf 872488965) (lf 963864884028997639) (lf 872488965) (lf 872488965)) (node (lf 127005875298467) (lf 7379517379178834346028) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912455598217) (lf 1035953265466703968) (lf 114912455598217) (lf 114912455598217)) (node (lf 1859795) (lf 1044943975268007958) (lf 1859795) (lf 1859795))) (node (node (lf 81605370723245044590002182) (lf 117656804606038) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226795) (lf 1035926877187293236) (lf 12819226795) (lf 12819226795)) (node (lf 1080978823360086160) (lf 1130491477735243802) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3227913) (lf 108863462883376) (lf 3227913) (lf 3227913))) (node (node (lf 118209782145171) (lf 8412535036313332006936) (lf 118209782145171) (lf 118209782145171)) (node (lf 100617327796375) (lf 963870382929657910) (lf 100617327796375) (lf 100617327796375)) (node (lf 14967029966) (lf 16846028880) (lf 14967029966) (lf 14967029966)) (lf 3473723)) (node (node (lf 53328528744465) (lf 7084369465202851627036) (lf 53328528744465) (lf 53328528744465)) (node (lf 13624713411) (lf 1026926274868363328) (lf 13624713411) (lf 13624713411)) (node (lf 136905372803301) (lf 7010483400919983849484) (lf 136905372803301) (lf 136905372803301)) (lf 3359091))) (node (node (node (lf 882795696314450053) (lf 864791188308672519) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 127554490237064) (lf 7379562415175108132908) (lf 127554490237064) (lf 127554490237064)) (node (lf 14027415749) (lf 1130496974085505032) (lf 14027415749) (lf 14027415749)) (node (lf 16712130775) (lf 7305793443383040573466) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214731785) (lf 131950724382810) (lf 2214731785) (lf 2214731785)) (node (lf 11216124835161333678096) (lf 8412679166894570913844) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 52232641470487) (lf 1130500274231050272) (lf 52232641470487) (lf 52232641470487)) (node (lf 3195157) (lf 114362497499206) (lf 3195157) (lf 3195157))) (node (node (lf 10805780617) (lf 8855301930079440338968) (lf 10805780617) (lf 10805780617)) (node (lf 12953559221) (lf 1035927976967716918) (lf 12953559221) (lf 12953559221)) (node (lf 15369789603) (lf 1130525565817438282) (lf 15369789603) (lf 15369789603)) (lf 3260743)) (node (node (lf 3422871587) (lf 1080949679992553500) (lf 3422871587) (lf 3422871587)) (node (lf 1614019) (lf 963880277460566088) (lf 1614019) (lf 1614019)) (node (lf 1974509) (lf 1044943974596919308) (lf 1974509) (lf 1974509)) (lf 3408255))) (node (node (node (lf 9731907717) (lf 9060433978) (lf 9731907717) (lf 9731907717)) (node (lf 26941055131685) (lf 8855401020266358947884) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465223) (lf 1130512367516958732) (lf 5436465223) (lf 5436465223)) (node (lf 2056381) (lf 91270471270436) (lf 2056381) (lf 2056381))) (node (node (lf 1204243) (lf 7895909108658213191704) (lf 1204243) (lf 1204243)) (node (lf 132504104607889) (lf 8855473082258443518004) (lf 132504104607889) (lf 132504104607889)) (node (lf 9076798001593970114710) (lf 138004682539044) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3391773)) (node (node (lf 2214830107) (lf 1026904284635856920) (lf 2214830107) (lf 2214830107)) (node (lf 106115691372719) (lf 117653784674362) (lf 106115691372719) (lf 106115691372719)) (node (lf 1044961022799544484) (lf 84671522357256) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3342673)) (node (node (lf 55528894341157) (lf 8412679153700431380508) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630151028807) (lf 9150666034429723279432) (lf 56630151028807) (lf 56630151028807)) (node (lf 202317723467824) (lf 12751192084) (lf 202317723467824) (lf 202317723467824)) (lf 900803497418096664)))) (node (node (node (node (lf 1335429) (lf 85768349646859) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 810742494819418156) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 131948912312410) (lf 44535120437257) (lf 44535120437257)) (node (lf 974947) (lf 104463671476246) (lf 974947) (lf 974947))) (node (node (lf 11611021453) (lf 105562445267008) (lf 11611021453) (lf 11611021453)) (node (lf 1433647) (lf 7379517383576880857140) (lf 1433647) (lf 1433647)) (node (lf 53331750363153) (lf 1130493676490096662) (lf 53331750363153) (lf 53331750363153)) (node (lf 3285391) (lf 1071965574105972774) (lf 3285391) (lf 3285391))) (node (node (lf 10182728842672787832836) (lf 7896017195049270280216) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12617949362) (lf 8855301946572114755638) (lf 12617949362) (lf 12617949362)) (node (lf 794653) (lf 138004682588202) (lf 794653) (lf 794653)) (lf 3375413)) (node (node (lf 4228112411) (lf 8855211860285916020764) (lf 4228112411) (lf 4228112411)) (node (lf 1153027620231151776) (lf 1117024657037197370) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 9076870068535266164902) (lf 855760899175251980) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424615))) (node (node (node (lf 1409392645) (lf 94567328907308) (lf 1409392645) (lf 1409392645)) (node (lf 11208532105) (lf 8412535047308448284716) (lf 11208532105) (lf 11208532105)) (node (lf 15638077641) (lf 1117019159478976608) (lf 15638077641) (lf 15638077641)) (node (lf 2023543) (lf 7305631313796454940698) (lf 2023543) (lf 2023543))) (node (node (lf 1695889) (lf 1035945571099918422) (lf 1695889) (lf 1695889)) (node (lf 16040583343) (lf 7896071253637961613364) (lf 16040583343) (lf 16040583343)) (node (lf 5839151123) (lf 16845586458) (lf 5839151123) (lf 5839151123)) (node (lf 3178765) (lf 7453376415266868084784) (lf 3178765) (lf 3178765))) (node (node (lf 963870386017198214) (lf 864774695634288664) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 135801968320663) (lf 1035927976699183158) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510223393) (lf 1130512370872401982) (lf 6510223393) (lf 6510223393)) (lf 3375425)) (node (node (lf 87046201075363972919787536) (lf 819740900531290140) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14161600707) (lf 1116998268757950528) (lf 14161600707) (lf 14161600707)) (node (lf 15638241481) (lf 7453232280287582666764) (lf 15638241481) (lf 15638241481)) (lf 3375481))) (node (node (node (lf 319495) (lf 963870384875814966) (lf 319495) (lf 319495)) (node (lf 58827026571307) (lf 864785693569187884) (lf 58827026571307) (lf 58827026571307)) (node (lf 15906463885) (lf 1130512367248523272) (lf 15906463885) (lf 15906463885)) (node (lf 16577650871) (lf 104464342564896) (lf 16577650871) (lf 16577650871))) (node (node (lf 5436088337) (lf 136348502524000) (lf 5436088337) (lf 5436088337)) (node (lf 12953460911) (lf 98962489688116) (lf 12953460911) (lf 12953460911)) (node (lf 12618104422856248573974) (lf 1130514567882424352) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3211543) (lf 114362765934666) (lf 3211543) (lf 3211543))) (node (node (lf 50031738724379) (lf 8855337958876459368472) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685058205) (lf 963875879145439290) (lf 12685058205) (lf 12685058205)) (node (lf 1876069) (lf 138004280246352) (lf 1876069) (lf 1876069)) (lf 3490121)) (node (node (lf 15235063971) (lf 864776896805077020) (lf 15235063971) (lf 15235063971)) (node (lf 15369576645) (lf 1026930672914874440) (lf 15369576645) (lf 15369576645)) (node (lf 1941677) (lf 891797393312530452) (lf 1941677) (lf 1941677)) (lf 3539327))) (node (node (node (lf 7379382255801213173892) (lf 9060483130) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1351106279510458404) (lf 1035922479141044268) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6375989319) (lf 138004682342412) (lf 6375989319) (lf 6375989319)) (node (lf 140754267504828) (lf 104464611000356) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 1812127763) (lf 8486204919017992585240) (lf 1812127763) (lf 1812127763)) (node (lf 3959857203) (lf 900819985864540214) (lf 3959857203) (lf 3959857203)) (node (lf 16711868617) (lf 1130507971215212582) (lf 16711868617) (lf 16711868617)) (lf 3309861)) (node (node (lf 2214830093) (lf 1116976278525444120) (lf 2214830093) (lf 2214830093)) (node (lf 105565935550638) (lf 117654858416186) (lf 105565935550638) (lf 105565935550638)) (node (lf 1612353544697692230) (lf 6493992579054663139336) (lf 1612353544697692230) (lf 1612353544697692230)) (lf 3490139)) (node (node (lf 11611185315) (lf 85768350154780) (lf 11611185315) (lf 11611185315)) (node (lf 98530627489893313900199942) (lf 117654858448982) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 141303419363537) (lf 14898937876) (lf 141303419363537) (lf 141303419363537)) (lf 83569326358535))))) (node (node (node (node (node (lf 548869) (lf 1026904287253135384) (lf 548869) (lf 548869)) (node (lf 125906229436579) (lf 1116978477548650524) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023044291) (lf 117654858498134) (lf 127008023044291) (lf 127008023044291)) (node (lf 132507057660081) (lf 130856782643220) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1155211) (lf 7114014731) (lf 1155211) (lf 1155211)) (node (lf 95119232770189) (lf 1035922479141093420) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198023) (lf 138000118136852) (lf 13893198023) (lf 13893198023)) (node (lf 17249018097) (lf 96768163708966) (lf 17249018097) (lf 17249018097))) (node (node (lf 12013723795) (lf 774702702684110872) (lf 12013723795) (lf 12013723795)) (node (lf 12148170899) (lf 1035927976698921014) (lf 12148170899) (lf 12148170899)) (node (lf 2039961) (lf 138004279902246) (lf 2039961) (lf 2039961)) (lf 3309863)) (node (node (lf 103914654638221) (lf 8855473066865280729112) (lf 103914654638221) (lf 103914654638221)) (node (lf 175926223028256) (lf 131948912263226) (lf 175926223028256) (lf 175926223028256)) (node (lf 128108608643239) (lf 96766150443016) (lf 128108608643239) (lf 128108608643239)) (lf 3408225))) (node (node (node (lf 1204363) (lf 85771235967004) (lf 1204363) (lf 1204363)) (node (lf 10847144912193109417990) (lf 810742497369554988) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13490512069) (lf 1117018059967332442) (lf 13490512069) (lf 13490512069)) (node (lf 2056439) (lf 15570485270) (lf 2056439) (lf 2056439))) (node (node (lf 6346382602072256233604) (lf 109960223260744) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243499) (lf 8855256909476329340980) (lf 4228243499) (lf 4228243499)) (node (lf 101553901350691461298454544) (lf 1130507970141470742) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3449251) (lf 111062083518506) (lf 3449251) (lf 3449251))) (node (node (lf 47830836387863) (lf 9150395792063801491480) (lf 47830836387863) (lf 47830836387863)) (node (lf 34638307680295) (lf 900819988146356278) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510338135) (lf 1130517867491098672) (lf 6510338135) (lf 6510338135)) (lf 3359031)) (node (node (lf 1318945) (lf 7896017197248293535772) (lf 1318945) (lf 1318945)) (node (lf 4765294659) (lf 8855337980866691924032) (lf 4765294659) (lf 4765294659)) (node (lf 15638257893) (lf 82472767504396) (lf 15638257893) (lf 15638257893)) (lf 3285391))) (node (node (node (lf 4630814725) (lf 900818886352863239) (lf 4630814725) (lf 4630814725)) (node (lf 11879620745) (lf 900814488306401324) (lf 11879620745) (lf 11879620745)) (node (lf 1663051) (lf 1130480481410842632) (lf 1663051) (lf 1663051)) (node (lf 974951) (lf 93468823470106) (lf 974951) (lf 974951))) (node (node (lf 1695919) (lf 6443188235) (lf 1695919) (lf 1695919)) (node (lf 62126769446957) (lf 8855301945472603127860) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728659) (lf 1130517866014703642) (lf 1728659) (lf 1728659)) (node (lf 3162383) (lf 15570812990) (lf 3162383) (lf 3162383))) (node (node (lf 18143619768329) (lf 83569997725720) (lf 18143619768329) (lf 18143619768329)) (node (lf 1107989974220062870) (lf 1035927976699232310) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6778806339) (lf 138004682752062) (lf 6778806339) (lf 6778806339)) (lf 3547567)) (node (node (lf 105563922071696) (lf 864776894657544220) (lf 105563922071696) (lf 105563922071696)) (node (lf 55530236715075) (lf 1116998268757999680) (lf 55530236715075) (lf 55530236715075)) (node (lf 9150666052579048063176) (lf 111060070252556) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3506553))) (node (node (node (lf 1630343) (lf 1026920777309929483) (lf 1630343) (lf 1630343)) (node (lf 90068884478223274941366282) (lf 900814490588217388) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129756332376260) (lf 138004682309640) (lf 129756332376260) (lf 129756332376260)) (node (lf 25233924214) (lf 122056528871456) (lf 25233924214) (lf 25233924214))) (node (node (lf 14026940557) (lf 136348770959466) (lf 14026940557) (lf 14026940557)) (node (lf 16174686381) (lf 1116991671688183860) (lf 16174686381) (lf 16174686381)) (node (lf 16577716439) (lf 1130494776941264932) (lf 16577716439) (lf 16577716439)) (node (lf 3408153) (lf 15973728350) (lf 3408153) (lf 3408153))) (node (node (lf 85232590957989897410068490) (lf 8855401009271242670104) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356244511) (lf 105560230330426) (lf 35738356244511) (lf 35738356244511)) (node (lf 195719848296484) (lf 6051162634893771505672) (lf 195719848296484) (lf 195719848296484)) (lf 3293515)) (node (node (lf 15235113123) (lf 900805693421453340) (lf 15235113123) (lf 15235113123)) (node (lf 1876165) (lf 1035937872303882312) (lf 1876165) (lf 1876165)) (node (lf 1080995317645164718) (lf 765702099425329172) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 774702707851493400)))) (node (node (node (node (lf 286739) (lf 1116976279532273688) (lf 286739) (lf 286739)) (node (lf 12148056197) (lf 1080949679992864796) (lf 12148056197) (lf 12148056197)) (node (lf 8486466154191170060422) (lf 8855464093750886432854) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 141303419117745) (lf 6272631657866327261206) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1155085) (lf 963875882433953856) (lf 1155085) (lf 1155085)) (node (lf 103915460010125) (lf 1026915280154820652) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714439) (lf 138001997414420) (lf 16040714439) (lf 16040714439)) (node (lf 3162371) (lf 108862791794726) (lf 3162371) (lf 3162371))) (node (node (lf 945853788618670227) (lf 8412490000317058220056) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1482805) (lf 7379562420672666271798) (lf 1482805) (lf 1482805)) (node (lf 6376087579) (lf 1130507971483648042) (lf 6376087579) (lf 6376087579)) (lf 3244331)) (node (node (lf 103364630364300) (lf 7379472334386467536924) (lf 103364630364300) (lf 103364630364300)) (node (lf 106115691323553) (lf 7114326074) (lf 106115691323553) (lf 106115691323553)) (node (lf 135805324288199) (lf 111059801817096) (lf 135805324288199) (lf 135805324288199)) (lf 3391845))) (node (node (node (lf 1597587) (lf 94567328596012) (lf 1597587) (lf 1597587)) (node (lf 12282355879) (lf 9150395803058917769260) (lf 12282355879) (lf 12282355879)) (node (lf 15638012103) (lf 131948912394330) (lf 15638012103) (lf 15638012103)) (node (lf 2056419) (lf 7453376400973216923670) (lf 2056419) (lf 2056419))) (node (node (lf 253959) (lf 1035937874786959432) (lf 253959) (lf 253959)) (node (lf 12819243183) (lf 98962086772788) (lf 12819243183) (lf 12819243183)) (node (lf 14027399313) (lf 1130525562327777302) (lf 14027399313) (lf 14027399313)) (node (lf 3383707) (lf 1071961176327831594) (lf 3383707) (lf 3383707))) (node (node (lf 84023517438318590189256710) (lf 7896026202248525037592) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11437512780695877238806) (lf 963870382258569270) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1827030) (lf 16845881406) (lf 1827030) (lf 1827030)) (lf 3522871)) (node (node (lf 53328528777241) (lf 8486313007608072929308) (lf 53328528777241) (lf 53328528777241)) (node (lf 6644359235) (lf 8486466149786613104704) (lf 6644359235) (lf 6644359235)) (node (lf 136904835915977) (lf 7010456379322219577356) (lf 136904835915977) (lf 136904835915977)) (lf 3457393))) (node (node (node (lf 11074117765) (lf 98965375418420) (lf 11074117765) (lf 11074117765)) (node (lf 96768164659336) (lf 94565114003500) (lf 96768164659336) (lf 96768164659336)) (node (lf 12175328519692063694858) (lf 1130491476527284232) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 7986798647) (lf 114359544709146) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214731789) (lf 126450683035659) (lf 2214731789) (lf 2214731789)) (node (lf 11216124835161333678124) (lf 8855337974269622157364) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1720516) (lf 1130493677161185312) (lf 1720516) (lf 1720516)) (node (lf 3293455) (lf 15570862148) (lf 3293455) (lf 3293455))) (node (node (lf 88520954929289) (lf 8412580072309605793816) (lf 88520954929289) (lf 88520954929289)) (node (lf 1414164371814629402) (lf 8486529194683838267446) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 7181459523) (lf 138004280164422) (lf 7181459523) (lf 7181459523)) (lf 3162439)) (node (node (lf 2885984291) (lf 85768349892636) (lf 2885984291) (lf 2885984291)) (node (lf 13490495683) (lf 1035933474525855808) (lf 13490495683) (lf 13490495683)) (node (lf 199018785882154) (lf 7305766414088694906892) (lf 199018785882154) (lf 199018785882154)) (lf 3416479))) (node (node (node (lf 9740205138888510980100) (lf 109955995090951) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 94569476931722) (lf 8412679162496524402732) (lf 94569476931722) (lf 94569476931722)) (node (lf 129756332327052) (lf 1130496974353940492) (lf 129756332327052) (lf 129756332327052)) (node (lf 140754200477928) (lf 1044939577892519968) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 11879587985) (lf 6715317487938654404632) (lf 11879587985) (lf 11879587985)) (node (lf 12953460881) (lf 1080962874132398132) (lf 12953460881) (lf 12953460881)) (node (lf 16577650839) (lf 1130507971080994852) (lf 16577650839) (lf 16577650839)) (node (lf 3244315) (lf 1071978771064275024) (lf 3244315) (lf 3244315))) (node (node (lf 1286173) (lf 83569997987864) (lf 1286173) (lf 1286173)) (node (lf 4228341807) (lf 1035937872303685690) (lf 4228341807) (lf 4228341807)) (node (lf 128108474179749) (lf 9126969352) (lf 128108474179749) (lf 128108474179749)) (lf 3244369)) (node (node (lf 55528357404707) (lf 8855337961075482624028) (lf 55528357404707) (lf 55528357404707)) (node (lf 1630279) (lf 8855464086054305038408) (lf 1630279) (lf 1630279)) (node (lf 1974385) (lf 792726996127137812) (lf 1974385) (lf 1974385)) (lf 819738704125280280)))) (node (node (node (node (lf 1106053) (lf 963856091224653852) (lf 1106053) (lf 1106053)) (node (lf 125906229502117) (lf 1035913683316555804) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120453701) (lf 125351037239386) (lf 44535120453701) (lf 44535120453701)) (node (lf 9445818464107209818288) (lf 6494019608349008805910) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 9887652997285959254020) (lf 1026926274868150283) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 8707709976289488486540) (lf 9150666019036560490540) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53331750412361) (lf 16846274580) (lf 53331750412361) (lf 53331750412361)) (node (lf 3227907) (lf 15570616358) (lf 3227907) (lf 3227907))) (node (node (lf 29139004497941) (lf 810731499703140376) (lf 29139004497941) (lf 29139004497941)) (node (lf 169328347742228) (lf 8412580088802280210486) (lf 169328347742228) (lf 169328347742228)) (node (lf 12765570287405265141786) (lf 1130517867088445482) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3211569)) (node (node (lf 4228128799) (lf 8412490002516081475612) (lf 4228128799) (lf 4228128799)) (node (lf 141300197630113) (lf 125351439925306) (lf 141300197630113) (lf 141300197630113)) (node (lf 9076870068535266394278) (lf 15973023752) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3539301))) (node (node (node (lf 1409359877) (lf 94564040146951) (lf 1409359877) (lf 1409359877)) (node (lf 127005875364007) (lf 7896026213243641315372) (lf 127005875364007) (lf 127005875364007)) (node (lf 15638012101) (lf 125351439925344) (lf 15638012101) (lf 15638012101)) (node (lf 1859763) (lf 8191264178321450680342) (lf 1859763) (lf 1859763))) (node (node (lf 1187979) (lf 117654187327499) (lf 1187979) (lf 1187979)) (node (lf 16040452267) (lf 1080962874132086836) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 1130494776270176282) (lf 1728595) (lf 1728595)) (node (lf 3260681) (lf 114361021104176) (lf 3260681) (lf 3260681))) (node (node (lf 819738705199775878) (lf 8486322012608304431128) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015642742935) (lf 9150548930943806783542) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510338129) (lf 16846143582) (lf 6510338129) (lf 6510338129)) (lf 3506491)) (node (node (lf 53330676293657) (lf 7379517370382741323804) (lf 53330676293657) (lf 53330676293657)) (node (lf 14161584323) (lf 1035933474257322048) (lf 14161584323) (lf 14161584323)) (node (lf 132506789388489) (lf 7305631306099873546252) (lf 132506789388489) (lf 132506789388489)) (lf 3391859))) (node (node (node (lf 1105927) (lf 864791188308672523) (lf 1105927) (lf 1105927)) (node (lf 127555161342088) (lf 864785692495446060) (lf 127555161342088) (lf 127555161342088)) (node (lf 14027415693) (lf 1130500272620437512) (lf 14027415693) (lf 14027415693)) (node (lf 16712130743) (lf 7453376403172240179226) (lf 16712130743) (lf 16712130743))) (node (node (lf 3288473609) (lf 136348770959450) (lf 3288473609) (lf 3288473609)) (node (lf 11216124835161333661712) (lf 8486466143189543338036) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 52232641372183) (lf 16845635616) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227925) (lf 122059079008326) (lf 3227925) (lf 3227925))) (node (node (lf 87971199107208) (lf 900803494398197784) (lf 87971199107208) (lf 87971199107208)) (node (lf 12953559213) (lf 9150620988537844842550) (lf 12953559213) (lf 12953559213)) (node (lf 15504007363) (lf 138004280197194) (lf 15504007363) (lf 15504007363)) (lf 3293511)) (node (node (lf 11208532131) (lf 7379562406379015110684) (lf 11208532131) (lf 11208532131)) (node (lf 15369543875) (lf 963880277863219272) (lf 15369543875) (lf 15369543875)) (node (lf 16175177901) (lf 10066509844) (lf 16175177901) (lf 16175177901)) (lf 3441023))) (node (node (node (lf 10268778629) (lf 6040272907) (lf 10268778629) (lf 10268778629)) (node (lf 26941055131661) (lf 9150548925446248644652) (lf 26941055131661) (lf 26941055131661)) (node (lf 6376005711) (lf 1130517865075179532) (lf 6376005711) (lf 6376005711)) (node (lf 2105581) (lf 93469494558756) (lf 2105581) (lf 2105581))) (node (node (lf 1543675923) (lf 702645110793535512) (lf 1543675923) (lf 1543675923)) (node (lf 8855301943827497320592) (lf 1116991671688314932) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1761481) (lf 1130496976098770982) (lf 1761481) (lf 1761481)) (lf 3178785)) (node (node (lf 15944730714125) (lf 1035911484024815640) (lf 15944730714125) (lf 15944730714125)) (node (lf 105565935550638) (lf 117654187327546) (lf 105565935550638) (lf 105565935550638)) (node (lf 1062975421309026468) (lf 87970057289736) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3359063)) (node (node (lf 55528357404677) (lf 8486466129995403804700) (lf 55528357404677) (lf 55528357404677)) (node (lf 56630687899719) (lf 117654187360342) (lf 56630687899719) (lf 56630687899719)) (node (lf 132507192107241) (lf 13153894420) (lf 132507192107241) (lf 132507192107241)) (lf 963853892201398296)))) (node (node (node (node (lf 1597573) (lf 85771235885084) (lf 1597573) (lf 1597573)) (node (lf 30239724199971) (lf 7084360466799689891884) (lf 30239724199971) (lf 30239724199971)) (node (lf 12101424440460528091144) (lf 136347495694426) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 974899) (lf 107762206408726) (lf 974899) (lf 974899))) (node (node (lf 95118293049477) (lf 1080969472745799744) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719403) (lf 7896026217641687826484) (lf 3288719403) (lf 3288719403)) (node (lf 62128917192721) (lf 1130494776001740822) (lf 62128917192721) (lf 62128917192721)) (node (lf 3293443) (lf 96768432144426) (lf 3293443) (lf 3293443))) (node (node (lf 10182836929063844724740) (lf 810731502253277208) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12148162724) (lf 9150449851752004452406) (lf 12148162724) (lf 12148162724)) (node (lf 191321466421276) (lf 16845766704) (lf 191321466421276) (lf 191321466421276)) (lf 3391797)) (node (node (lf 6375596059) (lf 6715425576528734748700) (lf 6375596059) (lf 6375596059)) (node (lf 9445602264933595480224) (lf 900825484630753344) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9076870067985174806694) (lf 891789696731086860) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457383))) (node (node (node (lf 2483134469) (lf 94565113888779) (lf 2483134469) (lf 2483134469)) (node (lf 15637733541) (lf 8486322023603420708908) (lf 15637733541) (lf 15637733541)) (node (lf 14027399305) (lf 131948912394336) (lf 14027399305) (lf 14027399305)) (node (lf 991351) (lf 1044923084815204378) (lf 991351) (lf 991351))) (node (node (lf 1433739) (lf 1035945571368353878) (lf 1433739) (lf 1433739)) (node (lf 8781505959783715651750) (lf 864790090541957172) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107586627) (lf 1130507970409906202) (lf 6107586627) (lf 6107586627)) (node (lf 3195149) (lf 107764890763326) (lf 3195149) (lf 3195149))) (node (node (lf 963870385950048390) (lf 900803493190123544) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 855784546461073558) (lf 100062672404534) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1585320401457250336) (lf 1130514569895690302) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3408193)) (node (node (lf 106113677893785) (lf 8412535038512355262492) (lf 106113677893785) (lf 106113677893785)) (node (lf 15235342531) (lf 1026926274868412480) (lf 15235342531) (lf 15235342531)) (node (lf 136905372803273) (lf 93467883945996) (lf 136905372803273) (lf 136905372803273)) (lf 3408249))) (node (node (node (lf 581639) (lf 100062001020935) (lf 581639) (lf 581639)) (node (lf 58827831877675) (lf 9150449846254446313516) (lf 58827831877675) (lf 58827831877675)) (node (lf 15906513093) (lf 1130514566271811592) (lf 15906513093) (lf 15906513093)) (node (lf 1117028512710705334) (lf 107762877497376) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 5436219409) (lf 136347495694347) (lf 5436219409) (lf 5436219409)) (node (lf 16174686383) (lf 1026919677798596660) (lf 16174686383) (lf 16174686383)) (node (lf 14967038163) (lf 1130517866417356832) (lf 14967038163) (lf 14967038163)) (node (lf 3227927) (lf 15570911306) (lf 3227927) (lf 3227927))) (node (node (lf 50031738707987) (lf 963853889181499416) (lf 50031738707987) (lf 50031738707987)) (node (lf 12684992669) (lf 105559156588602) (lf 12684992669) (lf 12684992669)) (node (lf 55531981545509) (lf 138004682899536) (lf 55531981545509) (lf 55531981545509)) (lf 3162443)) (node (node (lf 11476983971) (lf 8412580074508629049372) (lf 11476983971) (lf 11476983971)) (node (lf 13490495621) (lf 109958277054536) (lf 13490495621) (lf 13490495621)) (node (lf 132507192058063) (lf 10737680404) (lf 132507192058063) (lf 132507192058063)) (lf 83571943604235))) (node (node (node (lf 106507) (lf 6442926091) (lf 106507) (lf 106507)) (node (lf 1351106279510458380) (lf 94565114265644) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14027448523) (lf 137998775795732) (lf 14027448523) (lf 14027448523)) (node (lf 25636552798) (lf 108862657576996) (lf 25636552798) (lf 25636552798))) (node (node (lf 5570224147) (lf 702645111867277336) (lf 5570224147) (lf 5570224147)) (node (lf 3557187603) (lf 963870381587251254) (lf 3557187603) (lf 3557187603)) (node (lf 14430052505) (lf 1130512369261789222) (lf 14430052505) (lf 14430052505)) (lf 3162407)) (node (node (lf 10477894764999764770828) (lf 8486529178191163850776) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12819284142) (lf 6443188282) (lf 12819284142) (lf 12819284142)) (node (lf 1612353544697692198) (lf 90169080578056) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3178845)) (node (node (lf 12148056227) (lf 1026906483659063324) (lf 12148056227) (lf 12148056227)) (node (lf 98531217785703672605851654) (lf 1080981565830021206) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 141303419363505) (lf 1900564) (lf 141303419363505) (lf 141303419363505)) (lf 83571944194072))))) (node (node (node (node (node (lf 548871) (lf 1035911486239457304) (lf 548871) (lf 548871)) (node (lf 12148121765) (lf 1026906483659112476) (lf 12148121765) (lf 12148121765)) (node (lf 127008023109831) (lf 1080981565830070358) (lf 127008023109831) (lf 127008023109831)) (node (lf 141303419314385) (lf 84672461881366) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1269899) (lf 9329000506) (lf 1269899) (lf 1269899)) (node (lf 103915460059277) (lf 94565114314796) (lf 103915460059277) (lf 103915460059277)) (node (lf 14966972619) (lf 138000520839188) (lf 14966972619) (lf 14966972619)) (node (lf 17249018049) (lf 7305703377987562766374) (lf 17249018049) (lf 17249018049))) (node (node (lf 14161207443) (lf 7379472332187444281368) (lf 14161207443) (lf 14161207443)) (node (lf 12282388643) (lf 100062672142390) (lf 12282388643) (lf 12282388643)) (node (lf 16711753881) (lf 138004682555430) (lf 16711753881) (lf 16711753881)) (lf 3326247)) (node (node (lf 87971467575436) (lf 6715389547731715719196) (lf 87971467575436) (lf 87971467575436)) (node (lf 175926222913568) (lf 136347495645242) (lf 175926222913568) (lf 175926222913568)) (node (lf 135805726957799) (lf 104462731952136) (lf 135805726957799) (lf 135805726957799)) (lf 3490145))) (node (node (node (lf 1335435) (lf 1080949681536499740) (lf 1335435) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 8412526040109193527340) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128106595147973) (lf 126450951569498) (lf 128106595147973) (lf 128106595147973)) (node (lf 2023651) (lf 15973138454) (lf 2023651) (lf 2023651))) (node (node (lf 253969) (lf 109960491696200) (lf 253969) (lf 253969)) (node (lf 4228243495) (lf 864790088797077556) (lf 4228243495) (lf 4228243495)) (node (lf 16174948559) (lf 1130512368188047382) (lf 16174948559) (lf 16174948559)) (node (lf 3482023) (lf 114360618450986) (lf 3482023) (lf 3482023))) (node (node (lf 47832447000599) (lf 819738698957897752) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638307581975) (lf 8855337975369133785142) (lf 34638307581975) (lf 34638307581975)) (node (lf 6376087639) (lf 1130525564072607792) (lf 6376087639) (lf 6376087639)) (lf 3408183)) (node (node (lf 53328528793625) (lf 810733700873879580) (lf 53328528793625) (lf 53328528793625)) (node (lf 5033730115) (lf 963875879414054976) (lf 5033730115) (lf 5033730115)) (node (lf 136905372803303) (lf 7305586270103599759372) (lf 136905372803303) (lf 136905372803303)) (lf 3375473))) (node (node (node (lf 9463472261) (lf 900818890580885556) (lf 9463472261) (lf 9463472261)) (node (lf 15637815461) (lf 963864884029112364) (lf 15637815461) (lf 15637815461)) (node (lf 58829979639883) (lf 137997836255240) (lf 58829979639883) (lf 58829979639883)) (node (lf 974935) (lf 7305676349792728727578) (lf 974935) (lf 974935))) (node (node (lf 927837190414745734) (lf 9328918618) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 62125695672337) (lf 9150449850652492824628) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430134467) (lf 1130525562596212762) (lf 14430134467) (lf 14430134467)) (node (lf 3211535) (lf 15973466174) (lf 3211535) (lf 3211535))) (node (node (lf 18143619751945) (lf 7896071238244798824472) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653868811560468630) (lf 100062672453686) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7181492323) (lf 1130514570432561222) (lf 7181492323) (lf 7181492323)) (lf 3178821)) (node (node (lf 105563922038928) (lf 900805692213379100) (lf 105563922038928) (lf 105563922038928)) (node (lf 55530236715013) (lf 8486529200181396406336) (lf 55530236715013) (lf 55530236715013)) (node (lf 58830516477995) (lf 114358605185036) (lf 58830516477995) (lf 58830516477995)) (lf 3539321))) (node (node (node (lf 1122313) (lf 1035927978913873974) (lf 1122313) (lf 1122313)) (node (lf 90068884532267569981440010) (lf 8855337969871575646252) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114362766885004) (lf 137998104690700) (lf 114362766885004) (lf 114362766885004)) (node (lf 3080313) (lf 15570567200) (lf 3080313) (lf 3080313))) (node (node (lf 10805715081) (lf 1117024658043895920) (lf 10805715081) (lf 10805715081)) (node (lf 106114751766673) (lf 1026919677798645812) (lf 106114751766673) (lf 106114751766673)) (node (lf 14967038103) (lf 1130496975964553252) (lf 14967038103) (lf 14967038103)) (node (lf 3490073) (lf 1949928) (lf 3490073) (lf 3490073))) (node (node (lf 10470252682) (lf 83569326899224) (lf 10470252682) (lf 10470252682)) (node (lf 4362592315) (lf 1116998268757737530) (lf 4362592315) (lf 4362592315)) (node (lf 128108474425541) (lf 6272523563778688778248) (lf 128108474425541) (lf 128108474425541)) (lf 3342667)) (node (node (lf 8338730055520019054755) (lf 900805693824106524) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1613957) (lf 109958277103688) (lf 1613957) (lf 1613957)) (node (lf 131957436039342) (lf 792723697592205332) (lf 131957436039342) (lf 131957436039342)) (lf 810731499300257799)))) (node (node (node (node (lf 548883) (lf 810733704162213916) (lf 548883) (lf 548883)) (node (lf 15369412773) (lf 1116978477548699676) (lf 15369412773) (lf 15369412773)) (node (lf 8486466157489772093574) (lf 1035945569153761366) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9445818464107210014928) (lf 6493992586751244533782) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 80999653353768227677749252) (lf 105562176700480) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 6936768500368374268044) (lf 8855464070661142249516) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040845519) (lf 138002265882644) (lf 16040845519) (lf 16040845519)) (node (lf 3187075) (lf 111061815083046) (lf 3187075) (lf 3187075))) (node (node (lf 15944596496403) (lf 8486276976612030644248) (lf 15944596496403) (lf 15944596496403)) (node (lf 29140480991253) (lf 7896071254737473241142) (lf 29140480991253) (lf 29140480991253)) (node (lf 6107586587) (lf 1130511270018580522) (lf 6107586587) (lf 6107586587)) (lf 3391789)) (node (node (lf 103364831715468) (lf 7895981168451274506268) (lf 103364831715468) (lf 103364831715468)) (node (lf 141300197744817) (lf 131948912312378) (lf 141300197744817) (lf 141300197744817)) (node (lf 131407143526567) (lf 114358336749576) (lf 131407143526567) (lf 131407143526567)) (lf 3424613))) (node (node (node (lf 1597603) (lf 900814488306286599) (lf 1597603) (lf 1597603)) (node (lf 15503581351) (lf 819749694074175532) (lf 15503581351) (lf 15503581351)) (node (lf 13490512009) (lf 136347495776346) (lf 13490512009) (lf 13490512009)) (node (lf 2056403) (lf 7674737329858134196246) (lf 2056403) (lf 2056403))) (node (node (lf 385055) (lf 1080973870792310856) (lf 385055) (lf 385055)) (node (lf 16040468655) (lf 98962489425972) (lf 16040468655) (lf 16040468655)) (node (lf 16174948497) (lf 138004279771158) (lf 16174948497) (lf 16174948497)) (node (lf 3178761) (lf 1044943976610185258) (lf 3178761) (lf 3178761))) (node (node (lf 84023517546408279781031942) (lf 819738701105381400) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015642841255) (lf 8412679167994082541622) (lf 105015642841255) (lf 105015642841255)) (node (lf 1827022) (lf 16845946950) (lf 1827022) (lf 1827022)) (lf 3359035)) (node (node (lf 53330676293661) (lf 8855247889082935050268) (lf 53330676293661) (lf 53330676293661)) (node (lf 5570650179) (lf 963875880487796800) (lf 5570650179) (lf 5570650179)) (node (lf 16712016103) (lf 7305604284502109274124) (lf 16712016103) (lf 16712016103)) (lf 3482023))) (node (node (node (lf 13221601413) (lf 1026919680415924276) (lf 13221601413) (lf 13221601413)) (node (lf 127555161342116) (lf 1080958476085575724) (lf 127555161342116) (lf 127555161342116)) (node (lf 99740291233317385788735498) (lf 1130493675550572552) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986667575) (lf 122056126218266) (lf 7986667575) (lf 7986667575))) (node (node (lf 3288473613) (lf 7114276875) (lf 3288473613) (lf 3288473613)) (node (lf 11216124826914795126800) (lf 963869282344288308) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1761367) (lf 1130494776672829472) (lf 1761367) (lf 1761367)) (node (lf 3326223) (lf 15973515332) (lf 3326223) (lf 3326223))) (node (node (lf 10805780631) (lf 8486367048604578218008) (lf 10805780631) (lf 10805780631)) (node (lf 1414164371814563866) (lf 1026920777712959542) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15504023779) (lf 138004682817606) (lf 15504023779) (lf 15504023779)) (lf 3211591)) (node (node (lf 6644080675) (lf 1026906483658801180) (lf 6644080675) (lf 6644080675)) (node (lf 13490495683) (lf 1080969471202246720) (lf 13490495683) (lf 13490495683)) (node (lf 1630361895557480490) (lf 8191210129628363997196) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3359103))) (node (node (node (lf 9740205143286557491204) (lf 109960223064122) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 95668988559498) (lf 8486466138791496826924) (lf 95668988559498) (lf 95668988559498)) (node (lf 1695823) (lf 1130500272888872972) (lf 1695823) (lf 1695823)) (node (lf 2105595) (lf 8191246169420499304480) (lf 2105595) (lf 2105595))) (node (node (lf 14027071633) (lf 702645108646051864) (lf 14027071633) (lf 14027071633)) (node (lf 16174817457) (lf 1116991671688233012) (lf 16174817457) (lf 16174817457)) (node (lf 118211661586583) (lf 1130514568150859812) (lf 118211661586583) (lf 118211661586583)) (node (lf 3277083) (lf 130857454780510) (lf 3277083) (lf 3277083))) (node (node (lf 18143888236565) (lf 1080947480969560088) (lf 18143888236565) (lf 18143888236565)) (node (lf 4228341791) (lf 109958276907066) (lf 4228341791) (lf 4228341791)) (node (lf 1062977070778040516) (lf 82472499068936) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3260753)) (node (node (lf 55528894275619) (lf 963856088204754972) (lf 55528894275619) (lf 55528894275619)) (node (lf 47833655337027) (lf 1035937872572366920) (lf 47833655337027) (lf 47833655337027)) (node (lf 24696987728) (lf 11408850964) (lf 24696987728) (lf 24696987728)) (lf 83571943882776)))) (node (node (node (node (lf 1138821) (lf 85771235835932) (lf 1138821) (lf 1138821)) (node (lf 125906229436549) (lf 1080949679992946716) (lf 125906229436549) (lf 125906229436549)) (node (lf 40136939708425) (lf 126450683084890) (lf 40136939708425) (lf 40136939708425)) (node (lf 9445818464106941382832) (lf 96767089967126) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 9731940485) (lf 1035933474257108999) (lf 9731940485) (lf 9731940485)) (node (lf 8707709974640019669132) (lf 819754092120686644) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843434569) (lf 1130488178931875862) (lf 62127843434569) (lf 62127843434569)) (node (lf 3252619) (lf 15973269542) (lf 3252619) (lf 3252619))) (node (node (lf 29139004465157) (lf 7084360455804573614104) (lf 29139004465157) (lf 29139004465157)) (node (lf 103915996995749) (lf 8486367065097252634678) (lf 103915996995749) (lf 103915996995749)) (node (lf 794715) (lf 1130525563669954602) (lf 794715) (lf 794715)) (lf 3244337)) (node (node (lf 6375612447) (lf 8486276978811053899804) (lf 6375612447) (lf 6375612447)) (node (lf 869299194305052832) (lf 1080989262411497530) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 8781695141208057757862) (lf 8191246156226359771144) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3359079))) (node (node (node (lf 2483101701) (lf 94567328858156) (lf 2483101701) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 819749696221659180) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490495625) (lf 1080989262411497568) (lf 13490495625) (lf 13490495625)) (node (lf 1728691) (lf 87971265249306) (lf 1728691) (lf 1728691))) (node (node (lf 1187975) (lf 1026938371845161046) (lf 1187975) (lf 1187975)) (node (lf 12819226791) (lf 1116991671687921716) (lf 12819226791) (lf 12819226791)) (node (lf 6107619411) (lf 1130496975293464602) (lf 6107619411) (lf 6107619411)) (node (lf 3293449) (lf 15570698288) (lf 3293449) (lf 3293449))) (node (node (lf 963853893275631750) (lf 819738702179123224) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 135802505322663) (lf 100062001315894) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510338081) (lf 2056424) (lf 6510338081) (lf 6510338081)) (lf 3522875)) (node (node (lf 87045020344130017658339344) (lf 7896026204447548293148) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15235326147) (lf 105560230543424) (lf 15235326147) (lf 15235326147)) (node (lf 16175145189) (lf 90169349013516) (lf 16175145189) (lf 16175145189)) (lf 3424627))) (node (node (node (lf 73735) (lf 864791193341919286) (lf 73735) (lf 73735)) (node (lf 127555161325704) (lf 864785692898099244) (lf 127555161325704) (lf 127555161325704)) (node (lf 15906463941) (lf 16845438984) (lf 15906463941) (lf 15906463941)) (node (lf 16577781975) (lf 90170691190816) (lf 16577781975) (lf 16577781975))) (node (node (lf 5435957257) (lf 125351037239303) (lf 5435957257) (lf 5435957257)) (node (lf 11879702701) (lf 8855401024664405458996) (lf 11879702701) (lf 11879702701)) (node (lf 12618104422856248672326) (lf 1130507970812559392) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3277077) (lf 15570878534) (lf 3277077) (lf 3277077))) (node (node (lf 1269787) (lf 900803494800850968) (lf 1269787) (lf 1269787)) (node (lf 12953559197) (lf 1080963973644107830) (lf 12953559197) (lf 12953559197)) (node (lf 15504007331) (lf 138004682850378) (lf 15504007331) (lf 15504007331)) (lf 3342663)) (node (node (lf 11476967587) (lf 7896071240443822080028) (lf 11476967587) (lf 11476967587)) (node (lf 15369543875) (lf 8486466154184659615816) (lf 15369543875) (lf 15369543875)) (node (lf 1941733) (lf 10334978068) (lf 1941733) (lf 1941733)) (lf 3473791))) (node (node (node (lf 13490004101) (lf 9328869434) (lf 13490004101) (lf 13490004101)) (node (lf 24741897609229) (lf 94564443177004) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 1130525561656688652) (lf 5302214727) (lf 5302214727)) (node (lf 2105533) (lf 96768029491236) (lf 2105533) (lf 2105533))) (node (node (lf 1812111379) (lf 702645111196188696) (lf 1812111379) (lf 1812111379)) (node (lf 1466419) (lf 9150666023434607001652) (lf 1466419) (lf 1466419)) (node (lf 2040023) (lf 1130500274633703462) (lf 2040023) (lf 2040023)) (lf 3244321)) (node (node (lf 18143888187405) (lf 83569998037016) (lf 18143888187405) (lf 18143888187405)) (node (lf 12886466742) (lf 1026938369496236090) (lf 12886466742) (lf 12886466742)) (node (lf 1062977070777794724) (lf 7674566185375712411656) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3424599)) (node (node (lf 55528894275589) (lf 963856089278496796) (lf 55528894275589) (lf 55528894275589)) (node (lf 56630687883331) (lf 1026938369496268886) (lf 56630687883331) (lf 56630687883331)) (node (lf 132507192074449) (lf 13288128532) (lf 132507192074449) (lf 132507192074449)) (lf 83571944144920)))) (node (node (node (node (lf 1204359) (lf 1026906486007955484) (lf 1204359) (lf 1204359)) (node (lf 56628540203047) (lf 7379508371979579588652) (lf 56628540203047) (lf 56628540203047)) (node (lf 1477220814650114056) (lf 1035953265466703962) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 811059) (lf 108861718052886) (lf 811059) (lf 811059))) (node (node (lf 10537246853) (lf 1116998269764829248) (lf 10537246853) (lf 10537246853)) (node (lf 3288719399) (lf 819754094268170292) (lf 3288719399) (lf 3288719399)) (node (lf 12396644407632502259728) (lf 1130496975025029142) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3318163) (lf 7010555475006696325162) (lf 3318163) (lf 3318163))) (node (node (lf 10182836931262867980292) (lf 8412526029114077249560) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 103366241173668) (lf 900819987072614454) (lf 103366241173668) (lf 103366241173668)) (node (lf 1826911) (lf 1130507971886301232) (lf 1826911) (lf 1826911)) (lf 3424565)) (node (node (lf 4228112407) (lf 810733698726395932) (lf 4228112407) (lf 4228112407)) (node (lf 1153027620231053472) (lf 900825485033406528) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 132506789404901) (lf 6051207673089068548108) (lf 132506789404901) (lf 132506789404901)) (lf 3391851))) (node (node (node (lf 4630618117) (lf 1080958477897957420) (lf 4630618117) (lf 4630618117)) (node (lf 11879637129) (lf 819749697295401004) (lf 11879637129) (lf 11879637129)) (node (lf 128107132035209) (lf 136347495776352) (lf 128107132035209) (lf 128107132035209)) (node (lf 8121147495) (lf 7305649328194964455450) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695883) (lf 1080981567373705302) (lf 1695883) (lf 1695883)) (node (lf 1450033) (lf 864790090944610356) (lf 1450033) (lf 1450033)) (node (lf 6107586579) (lf 1130511268944838682) (lf 6107586579) (lf 6107586579)) (node (lf 3244301) (lf 108864402407486) (lf 3244301) (lf 3244301))) (node (node (lf 1253401) (lf 83568923983896) (lf 1253401) (lf 1253401)) (node (lf 1107989974220161190) (lf 1080963973643976758) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1859683) (lf 1130517868430622782) (lf 1859683) (lf 1859683)) (lf 3440961)) (node (node (lf 106113677893777) (lf 8486322014807327686684) (lf 106113677893777) (lf 106113677893777)) (node (lf 14161633475) (lf 1035933474257371200) (lf 14161633475) (lf 14161633475)) (node (lf 16712081641) (lf 96766418878476) (lf 16712081641) (lf 16712081641)) (lf 3424633))) (node (node (node (lf 1122439) (lf 100064618610742) (lf 1122439) (lf 1122439)) (node (lf 58827831894059) (lf 900814489514475564) (lf 58827831894059) (lf 58827831894059)) (node (lf 14027366541) (lf 1130517864806744072) (lf 14027366541) (lf 14027366541)) (node (lf 2039929) (lf 108862389141536) (lf 2039929) (lf 2039929))) (node (node (lf 9731940489) (lf 1080989263955099748) (lf 9731940489) (lf 9731940489)) (node (lf 132504104607919) (lf 1035926877187555380) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430134471) (lf 1130525562998865952) (lf 14430134471) (lf 14430134471)) (node (lf 3277079) (lf 122059750096976) (lf 3277079) (lf 3277079))) (node (node (lf 85231410240267290920763402) (lf 963853889584152600) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564735) (lf 105559559241786) (lf 1564735) (lf 1564735)) (node (lf 195719848542276) (lf 138004280361054) (lf 195719848542276) (lf 195719848542276)) (lf 3195211)) (node (node (lf 12013854883) (lf 8486367050803601473564) (lf 12013854883) (lf 12013854883)) (node (lf 15369576645) (lf 1080973869248626760) (lf 15369576645) (lf 15369576645)) (node (lf 132507192058031) (lf 855771894291628052) (lf 132507192058031) (lf 132507192058031)) (lf 100064618266635))) (node (node (node (lf 221195) (lf 9328918586) (lf 221195) (lf 221195)) (node (lf 1351106279510409228) (lf 1080958476085837868) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14027448519) (lf 137999446966292) (lf 14027448519) (lf 14027448519)) (node (lf 25636552766) (lf 114360215797796) (lf 25636552766) (lf 25636552766))) (node (node (lf 3422773267) (lf 8855139800492854706200) (lf 3422773267) (lf 3422773267)) (node (lf 3959873587) (lf 100061598400566) (lf 3959873587) (lf 3959873587)) (node (lf 16711868569) (lf 1130514568285077542) (lf 16711868569) (lf 16711868569)) (lf 3211559)) (node (node (lf 88521223397517) (lf 1026904285038542872) (lf 88521223397517) (lf 88521223397517)) (node (lf 1581121) (lf 125351037190202) (lf 1581121) (lf 1581121)) (node (lf 13208400238163494748198) (lf 91268592222216) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3211615)) (node (node (lf 15369281699) (lf 1035913683048022044) (lf 15369281699) (lf 15369281699)) (node (lf 98531217821735768159698950) (lf 1117010363385856086) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132507191877809) (lf 1949716) (lf 132507191877809) (lf 132507191877809)) (lf 83569326358539))))))
set_option maxRecDepth 524288 in
private def p31205 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17ac2f385ab0b3131b66368d15010a3fa624180c699cf0a7414f8cf4907f40047ca82cb0e2e1ee4380883f19ce3e5c67c4ce7a00233d411081cb1a320924673483f85961c5c3dc87010d6640047e482bf04aa20fc1128f97044215e46298d110006178c03685f70832345241fd001196a33f441f85ed0bce11bc2478f91033a340a41fcfe91a0203bc2fb8483107e031a7f4c4731f1e06746818fd1891e14ba7e3cd3905763ddc1bf837d064608c419a85e30bd617b439685f7091a123c11e82431f8e413416a87170f721a5436e8fbd053a3f427dec0591a2e34447f481a11f793f4602c82bb0bd6123c246848901020b447e881a11ef2352c6308cf11aa603cc0e680370756004a826cfc7193e0a741668cab194e1c5c64d8c49083201743dc80370d6601b2820c47b08f240ea805c0df20153206640814119350b462f185eb0bda11bc1684fb585f63ed2817d02f192e064464c4c69a08231a4636504b9a263cdc688469781120acc135826f04e2072434b4fd59faa3e5a824c7b90e01411e64f8c8518a641160a1812aa08703540678c44a08309e413a8ce6a07f1bdc81ec7b90d6540ae02d902aa07733fc79b8cfca07301640598fd7025d40de26784d50a66340a81ac0dd01653ed61888f5506991c261d9846c8d2701f413c80928d1f074402d82650e121c2c34786930e261bfc7da82caa0670c44818cf6b0cc540be0c98199196540b62978d3498d309cc634502b806a01a2814c6310c4a0d0c1be50278f961af27c7cf8f059d40961918f96a0473bf43c550219a9240446ac501f81ca407602680a4a037004422550198102016c0e88ff904ca405e37f90158f961c2a809c42b00f53f567ea8700a023122c7f7500f832205c40598091201b1b143e486baa017021402380a4a013265c4d681f31421401e0308673200e01ec0a68188a00f19cc7e6c04703191a8e3ab80b30d461b3a34fc6fd0e0a1a3c34f86af0eaa3f32802c6c901653f367e6806ca0071ee43a8500180b6017467e4fff890e14ca7fec2231ff707241374ff983a2088a7fbc3ab09aa0ffa7fac02b04dd3fce02d82211f2e072468482b304dd3fc67d98cd29fdf13c42994fed81de071a7f5cf371a953fa607980fb1ef232da7f3ccc11e6e330a7f2c069000204aa168c2d101653f8e04782cb1fc31af47efc7cb0e293f760458fdb88fa031a7e9cfd301653f663dc86dc9faf1b747eac7b90d913f4e365858d02550b4636682d10e331a7c38c4fd19f9e331c0d08c969f9f06640ce8cac9f9b00141fe4fcb847a318a7e4c07f010232da7e3c0dd01aa317a7e2cceb04e6342a7e1c7c90db13f060348fbf81663e2e7c586ae9f7b135409746ef8f4a1bba7c0c6730cde03847c04fbb83ba09ba7dcc32306fe3ec27dbcf3305951a5e14f805b01663e44364837f0d2e0ddc380832304413ed67cb837f06460dda7d0cfa10df93ece0bf8fa69f630b2c79982209f5f1f2c3754fad8ce619c414a829901120acc3b1c1d704dd1a6e3e4874c800f058437586ef0d261a6c36387630166001c2254fab855a0e341bc4f838ce619bc7c14fa986f2031c1bf846f036e02cc7c586f49f4f021c0b34f858c621894030806306863e127d2c68f0d5e01a2381c2210dbe1e943814fa3825601a436c8fa18f921aba7cfc7cb0da53e660448f989f3b1f4c3cfc7cd0f3d3e6e38280b30d3e1b327ccc2b304d53e560438f94815b02bc0568f9783a208827cac10302d53e4e2dd856e9f230b2c7c7c0b31f1b1c4c7c5c7c90d893e2623d84791f0f353c79b8d569f0b03041be47ad81720df2353c6a70f593e0e05c80e91f030e841bc4f7f87ca15ba7bec49308c93dee1078f349ef3021c0b54eff8c7a3bfa7bbc2bb06f11cb6338866f06e60bbc3088619090617aa355c6ab0e593d567aa872e83bf077c0f086389eeb1ab47af47cf8c7a3dbc356c6ad0f9d3dce04c846c9ee318fc3304f6f8c7a1a027a8cf510e5d3db633283131ed71ef438ec7cd0e391a963df86a50e7e0e0a3bac7750d5b1ab43dd86649ed30c0418d4f678d0a3d962df866c9ec718f43324f618d5a1cea7afc6490d013d760da83849eb70e141958f598e761c963e887248e3f1c7c1c286a50e7d3d5e3e78f558fa21c6a7a9c2f906251ede093832a8dcf1edc31146a98d521b9a7a8c7d10f753d3e352872906553d363e887749e973d1c31c4f498f821c7a16fc2f305be031a7a3c02b005a15627a2c64f1e87049c26c4f41856209a279fc5d707ca119225fc4bf0e8f0f2400987470f921a3279ec67d0bde1f3c3e887a69e7719241b483289e730acc1344f37811612141dc84509e6b0d4c18c4f338dfa1f243894f3181760702797c7530b1b1e9436f45838b06163431c4f2d817e030c0184f2b83b2076c31c4f2980ca12142044f2780be03bc0a9843d00f53c9624780c69e4712042954f2188e2128a78fc0e7029a070278ec0e700be054c21b807a9e373c347884f19816e071278bc0ed05e93c563e487689e270abc2f44f1198ba144c6304f0f88fe019421183b108153c36240852e8867017c075843300f53c2e23f842b08113c263178f0786ae19ea782c6630ac23c0e3de878d8f9a1e32780c5db0cf53bfe331867f0f763bf63e887ce9df719043324ef98c86199277bc4c3098a00c277ac2c50be53bce17f836106953bc60ee82b1046d) (ReplayFast.packedGroup 6 0x33be1f68d1321ce33ba887c50d1a69422e154908aa1e7022c879510d81c611b2879c47d01e243cc228510b8066024a884c0571f2d441e045848908a2008c87bd0f70bcd441628685111aa53cce1698f331f2d0ff6238805707560ff2881c5eb0af211c406b807f00ae0a9405986c70d921f2c3dc86eb0e161d4438082672202352c2c98ff91a05440602b83fd88320ff234fcf970dfa1a7c87fc7c90af21c4c87a85e299e3015c158826f1a06075c15390d519e143f606a80cb18dd43ee29c887ea1f33e1416f50ef811209bc01090eea1ef022c87850ef8ce619c4044826b04de031c0eb90eea1eb17b416950f38046031a878c4af018d43be0728298a1db022415a826f005e122422850eb8bd643a62bc8f9a99df015c6898d5101120ac415a80d719dd439e241862d0c4a022415882b50bce17ac2fb859899df09bc20c8cff03ae0a9c67790d5816600dc86a50e596e614945be50e38bce164c69085ff1a9143866b084d51961437e8428d0a8d9f1b3c05950dd995a144c65450db8f721a5286ccd3b1a823cdc2898d3ca1af02cc86ac6c50f921abc03650d399a205bc64250d1828604b2867c057028a04b2866c2411a6d432e26a8ca8a1930a9468d50c78eda1dcc3dc87390ea21b3c1fe80b307460eac15284511a253c5629c8f14a18b1f24861c7690941430681e876c84cf0a941a4800f002205942248266a17f135481c506b828a41aa85ecd4f08ee355a85dc6c5016542e685282a11a193e367c680b2a16f3f2465b81d11f353f9e23c847b1fcd3e367c682d29a5334a42c48d20a16711e423d8d3d1e6e34ea6a2cd07054e35127f5cfeb1aa53e6e7cd8222844b42cc11250b58bf23322859cf3305a542c63e687b58f6a188a84dc369213542be588836b16b942a602b90a8a15b015c03850ab899e14b2854c03700d142062bc85ea99e7346c8408cf2a14f015c7e050a5854a0a7468f50a38a7213545ba4fa580ae3e922c9c5930bd5428601a8c82a13f0e04169509d8a7212927d1c0571fca1e0c3828221001a000c7d14fe580ae1adc3708fe499c333842fc8ce2a1370d9c57f4fa59f4a1b1284ccd1f064e328284bc2ad06f942566748d090ec702243b1508183ae4202849c0c50965424603084e7026d1d2e3dc874aa11f075c14a508d8e721d5a845c085050609aa806d00d0165422636380b29e2b02cc2528f150d89421e68483491a3d421604482b0a107419c1c3508181120a04136507fa07e06da83dc057019641ea83ec143191141ee047806b20f340f435f50778692098a83ac2ad06f141ce0408262a0e30d9c1c1506f9f2a0552836c7d30e631f34398506b80ae034c0c981b702563f6437b41678ce6021c0b3818f011a3e546338c7d028e326280ec7390d850a2604280e305124072834cfab1971419e3df873e85630774158826ea0cb1e0c34e506388323e2e0598f8b00d5416600c80472027063c0b44ffb8bfe179a3dfc7c10f7d3f1e65e8f9519493eee7d58fac9f03328c7b0cf9519751f663bc87890fb12cf60a08312910f0bec189468f967a1a3c4438cba98d316ac30c48879a5a3e54339866f110e31a431886250681221e318862506820dfc7b0888698d30e647b08b649107016c7cb82211ff632da347d04f06f22cf44418c6919723eec65a829f00b602a47d680851a72413c1bf8f851f020df406383230912120c6618cc50106037434782cb196e1c5c13787b903921c041104fbb81523eb4042904f1f763f1a634d04f0c6218940438f9520b23de4015834304de3f1c68e4b3d910618c43128b3d18d218c43129013197a419417090631ec141968098cbd18d218c4312836b147e418e19f824119913d861b5836716311cbe1c18f610e5d404e7ca8c690c6218941a0901305c2418c51f50138c6218941a08c6920262c64831c36b1a59404e63483671a5931a63188625149a0b8416b8b6506f232ec7ca834120c9220e318862518d2220c59ed04f19763e5482c837906860bbc809488398d22cf44418cba910f0da458348838c6218947ca8341160e220c8318b649107220c4438b830ce619bc338839b05b60bb47d980c7171a148c69a8481090e11a2634cb3d18d2419c65d505583d241527b5cf6b0621419e7ca86730c621894337839906822d94832cb0720c70da4696506185a617b42f0505f8bda178a634ccbb04e23e643968d1c967b09c43188625167a3e6465d8f9520b21cb41a18d1d20b208c4827837905de31a282ec6470a4a1a0259ecb3d1a59416e17d8310a0af021c82b5059a09e0df282bc26d00563de259eccbb06d62cf282ac3110e461d143e38ef8967b0d7c7ca86310c4a0d0459e8517168d414e2a08f04834f036c05981a7093d414601a8c8aa09f0aec69c5013846231a62f18d388e5b3e5433986310c4a19bc15f8d3905760df41bc834304620e842f18fb30e5a08f46344f8385fe0dac1a64c67828a050c63f8fb318cd3c4615d84830bee179a636c0e71f0520fe7888c4a8ecb19bc3388f0d091e18642f340a99a720aec1be8f991f8e0afc69c82bb1f0a19cc31886250cde19c4191834306f20dfc1d080a9091a17ac2f3858904aa093c30c80e7029a012480940a99f2a3f246739001107e032405480cf01ba31b482684890906123c6808cc51ab235446a48f970756144c38287830eca112a826c62d0c4a)) (q (ReplayFast.packedGroup 6 0x44155837d066a18941f6848f09e63eac1af902f210a443c03f805722c6459405990e504be30642928bfaa2cb12248a3801105560df419a835f1f5640bc02b86c90f721b748b28cdb1952051407d84d50259459636387cb0ebe443c03f9160a2c718bc31283ed09e6334464f853909aa2fd28a3d1471a7145861d5844aa2bf0594000806ca28f0044842910f00fe015c2478489091a456c8a38d3b1a22351c152915d81661b1c3e586eb0e161d7c133515b833606746a0514780fe015c8a380b322ae0a946965157a1be004280ec5392039451e20c8489091e004415586c507461f242bc87690bc617b42528d35091210646968525229d440666b82a519a140765be8c1904be0db468643a38d921ee43a886c70f961bac1fe9101229634f2008c6310c4a0e8c156837d0686004423791471a72449c808901ca28f11bc23991471fd5455669c8ffb1a65004600883a3055a0de469c82ef0bcd454e697847f1a6543ae7d58cd4802334e42418d3307463eac24790eb091a004469750eb833a064466f401199f2123c0088d3499e70a8c7cb40118746122405f82ad06f201fc00882a321d634c41d58cf307f943ae2bc85e30bf20ba41358d1899e7443c03f915280231064156837d0646015c05986c50d921f243dc87690ea21c0467991010022089a679cfab055a15e42f18ce10bda42721d1c3a319e634fc8758d391ff70abc7fd50eb874633cc69f84831a7133ce1d18cf3226240747c48d60a03b11bc89382af0bce3cdc2ff8d5908f23542679ccf30746448a679c19b00fe015c1d1901d21d6351405986c70f961bac0cd910f00fe33cc1a4816501ee3252875d127055e179c03285ff05d6340468a82a703a243aa80ec3a3203a35140cd807f00ae02cc36387cb0ebe1c2c375910f1aba33cc23e8d3104cf099c225501d818a030c0cd83a3221e01fc02b86310c4a1224241848d1aa235646808d4907560a9c05986c70d921f2c3dc86eb0ea244ac7fb83ff1956133c869814f203944ae2bc85e321d317e46ad43a3874644dc2974d058e9e31ce3e5875e8eaf0d2443b43a3a21e01fc02b875718e63fac6828d4119f634ec0ce80651e6e34f48aa8d4501661b1436387c90f961abc3af844b07460044895841321d1455615791550bcd3fae23a84711fd534166398d051a7143a6874840a9a0b449c15785e70bd63cdc2fc857922ae34140cd910f00fe015c15380b30d8e1f2c3af844b1aa9456602b80b30d8a1f24357806d00063e6a8abd1571a090bae044826b05d6031a8abc011033601fc02b82a71f3531ce3ab8c731a76123469c4c7388de1d5c887807f00ae066c6398d4501661b1c3e5870b0dd6066c03f8f8719e6099c36387cb0ebe11bc887807f08963e1a639c19b08de031405f807f091212346a38cfd054e02cc36286c70f921f2c35d86eb0e161d7c225800504ce3444845826b18e609c4049475787da1d5c8938d388eaf1d5c69c80c508e6443c03f84891a7a0eac8a983fd0af2178c8aac5f91a85454e3a7914d8f961d7c2254757883211cc03f805703361d5c6a280b30d8a1f24357914d099e43848a9813f00d600d464a514d8d921ee43a886c70f961bac0cd841908e6443c03f805707f6003c0b2834919e51d5e0cd80c5018602fc239807f00ae45343ab84cf22aa02cc15282a71a0633d426a826f193a00ac0a78136a2ab1d5c267914d0912031423986c70d921f2c3dc86eb0ea2452c88085790bc617e4657814f22a7030c8a8c6310c4a407619f813a8eaf12240cd80c5017e1064239807f00ae453c05982a5054e33bc67a83ab211609ac1fd8c6b04e21d5c80e910aa29f015c36386c90f961ee4375875122960fea8a6c489033611cc249807f00ae19c48a680b3054a0a9c67a908b08d1453624480c5083211cc88780570d8e1b243e587b90dd61d448a583fb2202133c2bc85e30bf2434c657cd5f09aa32ba869c0c30c621894869833f0279434e0cd80c5017e01fc01580f304de05940b0834921a5452e0cd910f00fe003c1d58165069233ba8a4c5931a5d451e29986310c4a0ab41be84e7068534a60598fd70259089602b866f0ce20aec1bc837d0bce17ac1bf83230bda18642bc85891a52089467e5139810a11a2887d10f227214ba8a2c62d0c4a0a6c2f385eb0b3217dc680829f1a49450e7868d3ea05f055c0c8902f19ae450619a837ca27f3c347d58d3ea27b022c2284f859f0a031a89dc769093d44e68879137891e34e2855c0330756024435f87b90ea242aa89ac0630556031a63acc7521163452893c62d0c4a449a894c2b92252179a899c41b093d443604584510766008c33882ab21e6443406345938572164a892c62d0c4a0abc2f385eb223a4492898c46f0a5d353615585930bce17e46a6512fa04232aa896c05721d143ae02b90eaa257015c002806ca25317ac2c58618a24f0abc2f385eb224b17e42cc51238a5e4486240848f1ab942ae02b90aaa23f121c29750ab883242ac1fd511d8916446e271853299e71b243dc87010d8a1f243578d1b01120ac4683835f1a8a015c67982a9039642a41378221027e00840158323064e04d465851198bd6162c68c5117a22a351c688847121ce352288ac3ed08ee11cc68990e71aa1444e15082a719ed44463378671056a179c2f5858921de18627fec05719fa344404482b51ff9) (ReplayFast.packedGroup 6 0x342207fc07109260044887807f00ae04bc07f908502b242e42478489091a456c6a38d3b22ba344207fc071025e0b4407f819b0332456c69d8fef194903fe038812f05a20044887807f00ae03fc69d8cfb1e6e444414f8d3d1a1a02cc0e886c7225a1f2c2f585e10dd61d7c05e80b90bda3e3c138827504e631c4676804d014a05b4226825d02c503fe2498071025e0044887807f00ae19bc33882a101661b1c3e586eb074618642d4834917060594006810101fe171c5c085470c8a15ec85887988b8f16248968cfc8b53004433784930ce20e8c30c807f00ae01c409782a101661b243dc870105a2113c688800300ca1624209841b08160ec4687444f856a44442f585791ff90e8e03f805700e204bc15080b30d8e1f2c3af86eb05a2443c2f083a306920594007800d225a112c81d43a380e204bc16885e10af2179c15a807f00ae02cc36487b90e023ff42c48d1885a3443c03f8057017e0314247848d22b633f469d82a701661b1436487c90f721c4c38082d10af2178c2f68f8f05a609c484d826b06463e5c68842d199fa015c7fc8ffc825f0044887807f00ae347c690819b1e6e12348888d230b2634248438cf7222607445c1912d0166171c5c086c70c8a1f2c2bd86eb0f3205943e6810101fe1ed2038cd39025e10642498011221e19bc338807106be0aec2f385eb0c3216a42d38eff17c101c60088493025e0564038852f22b505663378671225101c60978419002201fc02b82d1214a02cc36286c70d921f243e587b90d5e1bac3a8870102b20d2467d91591f2e01b403885790646001409f85eb07f60304267812702763292168c01105a20e8c889829f19f50e8e168812f083201fc02b80b3000643b415a90810745000e03f805701661b243dc87010d8e1f2c37586c50f921c4c357910f19ea34348ac806d0af2000400185e102ca08842f6836105a50b460088d1f1a1243b415a8fd121c6349a097c12f1a710566887807f00ae457a097c159018a123c097915b22823f3a097c489091e056484280c508320fb4008910f00ae1894317844f06f20df41bf8323066a13cc34f812f053a1d345fd825f16e504be20c801100fe015c05986c90f721d4436e812f0e9a34d416890ca8e9b349c26a8ca08d3f0fb468b8d13193e0eac7de84d50dc642341fd444f8912031420c801100fe015c817848902b24214008910f00fe015c6868d091a260a841d588d082b334e406284190022015c2478159015e06748ad8d031a4e0de41be837f06460b5434f8d1685ab031405f826f04d607241388fb082b3123c062801100fe015c0ac837d06460b546818d27053e02cc7ea8ff285ab004416a8259089e339c359c2a319ed113e16a80c502b20df4191837906fe1224008807f00ae02cc36487b90e023474168910919fd0b4603f805701661b243dc87510d8e1f2c3af8419221e0eac1fe844f07f615e426782d104ba439216ac0c502b20de41bf8489017e1064008807f00ae33c4137826b0392075c1388ff3212a0a7c67f8ce5006e01b435786b30f921ee43a6871707fa0b542bc905ea12b0314008807f00ae348c84a83ab006e01b435787c90d1a004c07b8c869fe7031405f841906f20dfc678826b04e2015c05986c90f721c047c880c506fa0c8c05f8ff319ed33c602b8d0919ea0a7c059915921fe1b120acc48f018a02fc20c910f00fe05646818d41054e33c48ac8d170af20d242f18d5f0b822da20acc489018a02fc20c801100fe015c863815904de075c8718cfb1a3e33b414f90d4a1c71064008807f00ae444c05986c50746453c3e485790ed2178c2f685250949431e24480c50832004403f8057205f429405986c507461f242bc87690bc617b42504159802201fc02b8d091a1a0a8405986c50f921abc03680351909004615f8011055605642378d4d218e353423782ab07da11dc81790f31ff642f2817d10d1aa13536237847308e23e1c2c9910d1a8d056600882ab02b235340cd902f1f5644fc8ad4d4d9a9a056400882ab057e454c863d0e31a7140b6241848d1a9135360ac91551a9a0044155837d066a0c8c0ac9085221e34e41f6807f0c4a18bc2478483203a13cc68a8cab21ca03ec26a8bfb04be40e26a6c15900220aac6a6902d1a7142762978d60a05b179c7fd90e8a03b123c2418d589a9b05640089085221e015c69c807f0912120c6a88d3f1a2a0eac15288d181664534363415980220aac031910f00fe451c468819b033240bc7d580ed22b63294063853309e2021404588771a7631c469e8159215523468a3801111a2452469c48d1a28e40b46a6915707da0044155837d066a0de48a3910f0c4a18bc28f84f31a7243942f390f905d2234412e88369a9b407469c91471a9a004280ed147203a34e420c83ed00220aac84285e70bf214bc6a08493221e019c68b91030692431c6a9501d9a7210648a3849300220aac8428063221e01fc02b86710bce17b484e901d19ae03b40639101810a022c234501da03a3c5284ec0110556451c2f585790bce17e42f6908500c6443c03f8057213a03b4063808b10ee0e8c1b680b2a13b10641f68493221e01fc02b8067213a440466880b306920e8c863c87716d211441e68442a13b14e484e88c7218d451e8a38d3922c712346975147a28e34e2097c3fb001e0eac0978ca8a28f123c69a862f228e))) (q (q (ReplayFast.packedGroup 6 0xc3398c690b5231de6628bfb810e3e9c0b5801f11a3234406345a98d3e003463480030ce631dc2d485931982021c5fd8fa68b531a7c0068c690ce2449c79b91390d3e003463491271e6e019463b82af0bce17e42d482a50102000c02b9125018e0b447f580ed01661b143e487691aaa17e42f6869f001a3c846af853919c131de157869f001a31a42f385ed0b520a94040800300ae11cc20c852f05a202cc86286c498d3000c24782d1091a122423780bf0b520a94040869f055e015c05986c50d921f243dc86af0dba31d46348cc5203a3e540b58cab01e613548688c9098eb000c02b8cc11f2a329c6468c6b806a050c0344c698006015c1318cc31aa63e540b58ca901e613548688c8e90e73e540b58ca901e61a8e19390be8b531a7c15780030ce61a8c2d490851a2a32dc6a680871f4e21cc5fdd13511a3038c076818e90e7000c65b8f95193e021c6428143006a1a3c02b8489091e12342278d1705aa1ed622487b18832135403583fb0e9b1a6c357469f89063fea2d4c2af0b52449c2f585e700ca16241758d188b531a8c1578003017e1224247848d0b520b5422782d1054e1a7a351c0cb01ae31d234fc08308de0abc001805701661b243dc875104c6331480e912b1f2a3fdc65542d58006330416a8d108b53000c65a82d519e9113e0018cc31a260b567fa816a85a3067c0d18cad1f2a331a131c0830832015c00880b30af21b142f187c90bda430a008c05701061a8c1fe40038006032406a80d70022098c87e8d25010a34e4158c2bb09063e12131c0110006034c87540b18f6201c63a28743070d004669c801109063fec00180d5221e347c339866f0b5200442418ffb0006035c06a82631a3e0d2488780c921fa021443980c705721a7a008c003001b035c69940039a720b44001846f00e2004415d837906fa17ac2f3837f064617b400682b1220e08c40588f0d05aa0e8c8208d028747015c79942d59a4611e469342b18022000c168846f0576179c2f5866f0ce231a2006c2bb08de098c158800d220e344c23c8f0d1a2d0b4600182d11f120e8c7868d6085a30b54001846f089e0b4403185930572441c3a68d3b08ee34f23a6c46f0bce443c1a4887721e10b46001846f05a21d348598d41223634ea3a6d10f00221ace339866f0b521a7e3188625067d16a61cc844c85a3113c16882d5000611bc23d85a90a5e35022d4c00308f611dc008910f069244c412c86730ce2354c22a829518ee09d4524444f85aa000c23780710022443c31886251a7e05641a48d01089e352479b8d5108f244bc8108327068e2bfa227c00300e211dc23d8d51223e3562226d09b215d0b56001846f05aa3e2484e43a380063e2403891311ab10b56001801105620b5482584791fa2345a16ac47b222a447c68b42b188de43b4888911684c7349468482b521dd000e0018d3882c73cdc2ce40ff80ae0b52006cd1505660032001c00305a201c400882bb06fa03fc14e816304c6120c2f5823100060aec008807106fa0b4407f829d02c6098c24185e70bda0de41bf807f00ae3c34681819d1f19098e191807f1a020cd40ac8cab205a407407d8199217d058e16880ff053a000c15d837d06460de41bf807100fe015c7cb87050dfa1e0c3e486cd0e2602cc169819d0bda40742f340ff80060aec1688071002200342418f1107463462006c37d06460de41bf80571a2a02241588f9904de340413881c9053e3ec2001cd3900e203fc03f805705a200440019085217202cc36387cb0e161bac15c8163001a34fc24185eb0b16350a006c2b900c601c4887807f069221dc0b2800d01ee098c13a8c91090617ac063858b01ca31e20b1c2b9210a34542419118800734e403880ff002201fc001902d089a4294227816319f6074489685e10bee350a0b1c07f00ae02cc36387cb0e161bac038902d05a2443c1a4887702ca058c006816d04c609c413a82730b52171e02b80b30d921ee438086c50f921c4c7cb912d06d24182227c07101fe01fc02b8011089a429405986c90f721c0436287c90e26000c81682d1221e340469f81d11f2e44b419185e1213643d2226c07101fe000c8168011089a34ec8888d0c889b01c407f8003205a0b44008910f00fe015c3188625054202cc36286c90f921ee43898701089e412c67a844d0bda0b4c19f909a889b01fc02b80b30d8e1f2c3af8071205a443c2f0901b225903fe0cd914322b5000e00180ff00224294168910f00fe015c05986c70f961bac385844d19f60d2443b816502c600340b6826304e209d413985a998d6407c672444d8d921ee438086c50f921c4c24180571f2e3fe419185790bc217b42fb82d32136350a07fc01100e2443c33986310c4a19bc69f8349067e0e6484d8b5c80070fb416880710022443c03f805701fe120c87391451a1a066c05980030d8e105c3e58d0f0dd61d7c229914b089633ba07fc2d100e2340468a8d3f054e022415a826f04d6066c0e4827101fd0e8e15990ee85a3004468e407180e211cc2388feb1fa23e1a112c349064e2bfa038c0711a7103fe03f805701661b243dc8701221e3e441108323213501c60388493002203fc112916302b10896008812f05a20894673829f222233f2168c2bb06fa0c8c03f8057091e123467e8d4b053e067434b80b31faa3442097cd21091a44442c982250d66) (ReplayFast.packedGroup 6 0x35403686af0f921b1437e80b31ff211cc2bc8cc50bc217dc664426384c60bac7ca8c7504c6162c84282eb05aa31dc7ca90c90b8e015c36f8d471952323c6898035028602047d280b308de3e2488d8d528dbf098c2c5908505d60b5463b8f952192015c04186df016611bc85e84792236358236fccb10d8a1f24357805718d632522c5c263000619c41758f950b16067c0ca82d119323c347d984688b170b541318d4505d631dc7ca8ce304c6351416a82eb010e3e5463b816b005603cc2c586df08f2427236fc083010e05ac0798c771f2a015c3d845c784c60b542e3908505d63e5463b8d2b18ea0bac7ca90c907da42f402b87b50dbe344c6548c8f010200d40a180b30d8a1f24357806b0832448a36fc52f2192015c04180b30d8a1f2437a8f9519623e9c0b691212156319c36f8381036d1ed6175808702d603cc7ca83ed217a015c3da808301661b243dc86dd196243848688c948f6b015c6898ca9191e354c040814309aa34a22e3c263000612842e382d118fa234489045c785aa098c6a284a1010e05ac079802b1f2a31dc2c5852f04c6351425085c707da42f463d45c78106355a2c5c0c504de1ed2250c0031975098e16a800304c612842c5806302b20ae42c98cc1010e3e9c43980c68b17098c63e82630a5e0b5413184a10b16021c7ca8fa718ee05ac00f8cab056a444c02b85c719ea428464e8c831a0602040a190411f81171e16a82630942162c0438f951f4e31dc0b5801f19560ad401691130b8e32346728c9319c133962f0866f0ce2102c21684290c31324e0e8808100ae15e48968ff908f21c146568c930f060c9c0a18fe49957444c33786710bd6179c06388730c32162467e8c7d191b329c6558c8c90e719cc43945c7990a32ac64f458ba226000c6618cc1196a446c0018cc1222232dc0e88083197203541688cc71fce171a250c26305aa19cc25080871f4e05ac00f858b02b20ae4063887381de03940c7458b84c612847ca8c7d05aa31dc8898873056a162c671ccff19c332a46478cab864e050c7d14c7d800614bc1684c7781a603547f890fc8b170eac23b80832226021c0b580f31f2a015c05986c50d8e1b243e487cb0f721abc34886dd0e02162c63b8c9d190640dc8684c77810e05ac0798f9500ae0744009803518fa0c9c7cb458b9f2a321464f8ce319e9128613180031986128415c85eb0b163322250c2d5000632e42978003196a21cc15a8cb703a211dc04182a101aa015c16880b31f361b1466485790f9217843b485ed0bee331420c84a090e70fb4826426385aa000c02b80bf018a11bc241848f091a00341688ce11f2a05ac015826f18f2098c6a38ca7191a020c01a81431f81098e16a80c5017e33840b5802b04de31e47ca8003091e0b4424180c304c621cc2bc858b18ed31e685290b91a1131de63b8d5a84c7031405f82d519c205ac015826f01e63e54001848f05a2120c006846f00ae444c63c808101661b143e486af1956098c67f8ca919c6323a655c00d1a0232ac6488ce3828640aa131c46f05aa444c001848f05a2120c00680c504c53386001848f05a2120c006848d08de031465c8cc3198a3304150826285ab0b5469c4c7b810e05ac0798f9500060b4465890e11a0e0c9c63d903897f719cc5fd4caf993e41ac6684c7b81a6032c36f47b588de015c3da8c7988de031405f805700ce113c67a8c9f01060c9c0598fd7208d31de20c80d708de031405f80570022113c6548c8f010200d40a18f8a91a3031405f816b005609bc0798f9511a231d60cf8cb091a3432406b846f00ae346c3dac0810f6302cc36487b90dba341c02b8cb1192a0c9c82246df99c63ecc63d45a98a4a2fe2175c00319950b560018673055e1a7c00682d5197a34fc0438fa702d6007c46880031f8e322c0a1905100ae11bc244848f091a34f46a08d3b07561ec216ac69f055e000c33982d518ee0b5434f87510f6a16a489382eb223a3faa2d4c2af0dbe179a175c2af05aa179c2f585790b521a7c006800300ae18c4312912700ca447417582df05a211341a38f95196a0a9c85b47b5855e179c1f686df224d1d4633891008dbf0bc489a42d58b521a7c00680030c4a18bc05f846f0912123c24682d105aa1b7c662901d1aa23e540b58083195613cc07984d516e60db43a842d58006123c168848d08de02fc34f800d055e015c16a8081054a02cc36287c90d5e31d236fc003091e0b44246848908de02fc2d4869f001a0abc312862f0dbe113c6618d5301020a947ca816b195213cc07984d516e61d461b590388dbf1d448428003091e0b4423780c3017e1a7c00682af00ae1ed47ca816b005603cc439857907fa00443a982a50f4a345c64f8c850dbe135486848738c6218941a082368f6b1d448428003091e0b44237869f001a0abc65b82a504c51d46001848f05a2122423780bf0d3e0034157875119fe113c6618d53054e020443947518006123c168846f017e0abc3da8f9502d600ac1378751054a31a61538cf48ea30eac04184190d3e00341578057002202cc2bc86c90bc61ee42fc8751195e0fea3dac003091e0b44237869f001a0abc65a82a7002215e485a85e28b531a7c00682af000619cc2d48cbd1a7e021c7d3816b003e23440018fc71916050c828868f00ae11bc244848f091a34f46a087b51a7516a634f800d055e)) (q (ReplayFast.packedGroup 6 0x1b1c36487cb0f721bac36e815f035a04aa112c6310c4a0d1c0018c511892316441f822485631a7c15786310c4a0d1c001867118a634346898cf5193e017c07483270562123416ad139018d0ac664f86250c5e02ac68884f31a2e13542898b2a84c70b6c06341678496358a006c00d1a7103fe0018c64801b342c0308003055e003407680ff224e17ac0639011002e098c0b38c4a84c703b4030814d04c6100c03d4167800620fc3ab8c5881ff003407682af000618b4312848d01fe312c0b3824b056103fe2478d3101fe34d20b3c14d038d03fe246900108de003407682af1a1602a47e4862d0c4a03fc3e586c70e9e1bfc3bf80b302ce053478f81c7200e1104158c2ef055b16642f14263829a01848a841678a261234800846f0d3e01840018c5118be316c1d581670a52133c0a790250275059e292826281ff144c246846f0ebe03fc8b08d3a81ff11bc07f400d8d3e0abc03080a90006059c6258cc5196603a406d800d03671d4406341678d3e0abc68580a91f92059c89385eb202215e40d98d031aa6337c6ac805b03a211c406d8f9a83671a7c80883ed055e018400181b3107e436428980e90692354466d90fb018d06ce34f82af00c2000c0d9834918b234fc66b80e90a72231c06341b389d643920b3c69f1a1602a47e4846f091e1234006816704ce06cc66f80db2039099e6a880db19b506ce1a480af2002144c07f8b7d0f9614943a78151127e06cc66c8cdd0756098e24d83fa82cf34fc06d8cd681ff1d7c38586eb0a26099a057c003189a036c62f40a981520a941518cfa815331a4686400d891a4004247846f0d3e3f24059800d015202bc65d848f000603fc0accc59025f092c6a140ff8646441422640af88de123480080b30d921ee438080bf055e02bc4418cb4815f11bc246900101661b243dc8701091e18c4312833f1f2e33ec67f8d030a261132054c66f0ce60e6a006c6cb0f4a1e0436387cb0dd611bc6868d13196e345468b8cd10a2614e429484cf21a5000e1318003056e0de484286730cde128405783a11f663eb4054800304c602bc69c84a1010e0adc0318fa706f219bc339837d074206fc063848f066a003465081a11a4d02be250826300060adc1be832306f20dfc7d58bfb226e04ba056c48f02b1000e13180ad0116000c7ca816b005a11440629028800702b404582ad001a029c0578263000632d465c8167196e0acc1bc837d04de0dfc191802f01fe11420b3c2ad000632e465a80ad1a72003405380af04c60aec244837906fa179c1bf83230bda0e8a056c0ad02ce34e212dc7a50dad059e1318f95057640a2097c08702d603cc7d3816d1f2a0034097906b0342337a097cc99032e32b2056c2ad001a029c05782630006015c65a8cb9015a02247cc82b304de09c41bc837d03923ee2056c0031986003405380af04c60bac65b82bb06f20df41bf8323074602b42f687050bce178c3c18483091a15e43aa8cc507fa3302055c48f224d003600680ab025e1bf469c412f84c6003405582b7094214cc5fd40ab801a022c055816b005a114406285c6815700341568003196a32e414f858b1a710036055800d0d2e31dc34f8d388157098c16a82b706fa0cd41bc90850ce619bc22786d9010e3e9c0b681671a720e847d981bf1f5a0ac436f80ab01531cb405440ab8156098c001868f190e3424637812f1a4a00d40a1825b083241ea36fcca1053a327a0b3c6d9010e05ac0798fa702da098c1be832306f20dfc001868f00ce19cc7d5816720de32bc0c7825f04b6028c48246d984c60de4001868f05d632dc14e825f04b632e47d5869f0db2179c87c82e910591b666628cb3192e1894317848f091a331c27990a31981113e13182d5056e0de403180570ce619bc25080871f4e05ac07986d9074206fc063846f0dbe02cc0408083089d1b7e13182b706fa0c8c02b86c90f721b7436f907d02551b7e0018f808db3021c0b580f31f4e05b413182b706fa0cd4191837906fe421403180571f562fec0b38caf017611bc0408fa9016631fc01a8fa485ab098c318862505aa1a5c7ca8c770686425a34bc0d501a6098c001906919650b5613186310c4a0b5414d837d09423e541a142d584c60b5482785c79f2a40a413142d5855a000c65c8cc3196a0b5423c8471198e3c3466242d58006330c041826300ae02cc34b86c905d632dc3dc82bb0e0240941be42ad84c6000c3188625055a0df47b0834284c7000c1318cbd010e05ac01682d51a7a1144299c4891a710b5600182631f8e32f4645814305aa31dc82880830a6633ec8428c791a72171c85381a11a82123c78681588b8f11bc23b85931a7514ce041800304c63f1c65e8c8b02863e9c0b682d518ee414481586b10f961af4299819319ae3ecc0488c708a670b541318d1f00063f1c65e808702d6322c0a18c7720561abc3e486d90d8a0a7c04180f300ae02cc096846f08f2133c2998d4084c70b5400182630b8e421463c86fd0dbe11147c3808b0f620bac0b58c77005a1144237847d00ae346c6588c951aba020401a814320c51ec60018f9519951bf60318489057243dc0ac45c784c6000c2e386df85a2121c63e45c785aa098c889858b0116171c0b5802d08a2234423e8d5c8b8f444c175858b9e6e000c02b848921da44f401683b31ef232fc65c8cc1196a3f2465b8039082e) (q (ReplayFast.packedGroup 6 0x1a2037c05700dd01ae02b806a8443016c110409380fa024a04ac07d01290996040826482c301fc0b0416580fe05921fdc05d07f50ffe02e83fe825b0164096412b80b204aa225c0830895024603e80908dcf1f04373470f8f821e6a385c7c10eed1c163e087288e071f043c747018f9a1c3a379c7cd0de51a563dc86948dab1ee436a46fd8f9242ea346c7c90d191bee3e4875c8df31d143a146eb8e8a1cda374c7450e451b863a287108dbf1e243c346dd8f121dea36cc7890ef11b5e3c4875a8da71ebc3d146cd8f5e1e72365c7af0eb11b263d787908c471f4431146c78fa21e5a362c7390ee51af63c186fa8d671e9437c46918f961a42350c7cb0e91188e3d986228a3b1df428e40138d42004a34ec69d00251a6634c80128d2b1a5400946918d22004a346c68d0025111e0698057088d1a8e02d8cf28d3f02247a0469781123ce22e3c0651e1508de031823684df02241374269811209a2135c08904d509b6044826c88170194205413580c204d209dc061027504f6030813c80f7017c03d40a5810a029209cc061027104de030813682d3021c0b4440d80ca1032207c065081d102603284088b270ee4794458b80963c72299c0631de1000e0018c608a53000c62d44a18006314a228c0031899113e0018c58889b0aec7f4441181b203dc0a3816f006a1042224c5d70cf5111e83f806888671a2c33d4411a0560f3635887cb0da6046a1d1c0d520550e7e1aa8290872f05b40e042d18bb60a42133c355073106ce7ef870a834f176c232416b80ca10420b3c39f0cee0e5a0acc52514d102ce39c8766815f12ac23240a98f921ba2006c00d1a61023e7cb825d1f6d0036696800d015202bc047808702d600647d981b2815f34b400680a9015a020c0ab86310c4a3e541a0868f0cde19cc1cc844d088e02bc842823b18f202cc63c8d1d19aa067c02c80d907023f147c840b381063e541688266815f003431886251f2a0d0433780a90ce60e6405680b304923e540ab868f22260564057844d088e069c02f80870ce618c431686711f4e05ac01580f3031e0c6c06f80a3043215bc22f83db00f604fc651819f02563f5c0b340b38cde19cc1ce8f950c6218941a3808302ae1a3c226844708923e54057911304ce021c0b580f30166333c6668c7f064e072c02082210737004c832870481673e9c0b6819f22263e54057839b01b20e040598f910d8a09c43e490570dea06dc0a08c8104e632121cdc0af19ee321c674909903961c0c11342679f2a32646508c9b032a03641c08f9104e209cc82b8c9e811f020c7d3816d1f663e540018c551892410c6228c47054201640cf803b0736023c35e87cb0d8e099c0598c5f08f23c34630439b800609c413a905718a50b4602e8ca7074632c20b3c08302ce02cc69280d919b9089e07a8141025502a600180a9047e315a054c00d0152021c0b580191f6602b40d9cf27036505661138ca2815b000c62b40a98006056400680870ce602a484582a904de00ac80940a9801a02b412280e9015219cc3178fa7031e117c26641a7810e19cc82c40a98ce619bc1cd800d1f2a18c43128347015234c4316863103ce113402f8f95015e055c34780870ce2020c22384491a16328c0cf822708d211940238cf903a23e5c38287830d9a1a743b882d1027e01ec20983cd006203cc00981a718fe010466641a7834e34ca168c6cd0dc202cc09580f518fe036c6484227864e33e2057c05900b63272056cf95010e000c6288c5d189a31241538195064e3194041805b00060abc34f8c5f015e11c405986c90f721c040568227039207441378c52815b0abc00185790bc617e4631400d997634b400690850ce619c4219844f015a090c11d82911a620b4469c82b90ec90b461a48d1d1a6a144c524827319d502b6227834908660034842800301fe02b47e5800318aa19cc3388c4f05220b42056c003107e3c6c056444fa1be0032219d0cd0019100e0018c62874712342c9400d801a32ea175c04b086500360068d2c85ab0ad42f5400d801a34c2168c2731491003600685110d65088e02d8222855b1234241862d0c4a19bc338861905590ac636580b284cf11c481a416788e202cc06e80db19a504be066900e801b32ec0018159001a0224154826f0042422c09781b301e211fc063412f801a0224154826f0042422c33882d10562355c0068089055209ac158862502ce18c41a382d5025e099a16ac62f0c4a13cc2888b2b21c2353a168c46901e2120406341678562003404482a904de059c07f42b1801a422c338869f08d1099e170844c844b004c86d86be836719c42344167805600843188625067e054409a40aba01a024a006c00d1a72059c65e819f05a202ac64b4167833606648ad8ca501574044055412f8a2643741938d02801b0034097415f93620da44e2412f82ce03fa006c6310c4a00341a38003055e1a7c0978cbd1986312c02f80e902be12340d9415f996a325c19386250c5e02ac66084f3198e13542858b2a825f0034158812f00ca123488e869f055e19c411280e905a904be3188625068e02a47e480ab044a04bc05591270d3e0d240af867108d211940238f1c82bf18bc31284f308de400417590dd02be03ec67f8d471aa6099c35142eb95fe439468183271959057e237851321ba340c66f901d01f60c9c06d8b010166) (ReplayFast.packedGroup 6 0x2dc0e38357038136ce06180b70ba612ca6d6c0b7038e07041ab80c30c0212ca6cdc05f1b21358e6c88e23028637ea3f8c0c301821fc46b185791b3616f427d843b0bd214c47764d9b89ee1fc406185311dbe35447724d638fe2030c05b8505100e169c2d684b309ee14c476f4d6189663b7a3f8c5050fe135760328ed48fe3030c0608d5d0fda1fc468c86530a620df4761836b0fdd1fc63f680c301821fc41bd83691d86357e27b85309abb03040318061067a195468c83789ab70da47af8d598706355e37c87da9927005401085d70bb60862395c35d19251b6636c872a9aab01940318d538a9e16626a8c0c3016e340a6a7c6b50ea610641fd800500d5066e0cc819b1eb53536319863703cd352e2758151026d1de624f87790ed9011e02380df00f53526238844b07921d2c3b0440b9e5a102a6a3c48d0815351615b91409a8702ec05c85ea9a8303b41c681c48c2f0f0431c46138c2619d430b4d3f836a317662e86668e131c242344d3d80c204dc01280c69a771ef4698c78d0abd34b62608d2b8cb618e2694c5430abd168e2a785a28f43150c3d085c89a4f0c1418f4d258a8e17221f1c35d0bb6028c14a43d187a20f8c0184d2386d20e12690c399057e17c268fcecf1b2a105c76c4d1d9afe3a2c20b8e8c8e071c0c3d54d1b8ca23466343866c9a2f150c2b08c8199021e52689cd131049345604280890bb2085414b4d13810a02241708207051d34461038320904b209443f851710ed343e7548dcb04ea3ada2d1c5a30add343613c8dbc8f2f06443cb4d0b8ca219b2684c1271c45340e2fb84b299ff170c33648378a32231a412c83719fe209428c8d03118d209640b808b0112021c412825d1c8a14447524d079dfa19fa681c51b19fe340628b881699ff02140438357031933f6177861899f7083c2b8483b9bba375c0b88d98906f20dc28b883a99ef1ef438e888699eb1584679c6c90e4133c61aa808501120ba46714cef85f204541894ced810a021c0c64ce986d63bfa673c7bd0e3a416a672c5430ac11ede32787b68b03160431c4ce38baa0a52670c6d30e65215e1b5836710ad335e042808719ab335466b4cdd8c86337266accd51bbe05d46d94cdf9e9e1f5266bccd71c71337619586650d561f1a66dc4b308d133660428087031504f6012813509f204f2646c3551919335e6ec81771b5933560b781711b350796291887683c7078c0f2863899a7016c0e5868c8f730ec43dc4cd1810611e437e4ccf854e068c8024ccd8c8a19fa665c0ed018d3326246840e998f372c01d8dfc998b012403d4cc38a863c12660c565197f3c0c3314cbd8be232ee35387c29973317477c4cb78a82151c5a7474d8e9a0fea65ac513089532ce37786c10121327e01e8c9e99631d4435f47598eb21afa657c5d70add32b604482b3018d32ae34886b0995301646944ca780a200c2652c0e702a601ea651c5550cb218e2650c3a7074a3aea0d9c29d059606cc8394c9f84f2024c7f082ce993b138c245840e990f12146434c9b86020d6c18d4c999e921cfa64bc25d1d5932561b58f749927028c0c74c918a821582647c57d0d8e1e2a646c2e107412366343867a919b23644664c8b8d0a1e8a643c3b908151e862af87030f413216342867a9907174430c4c818dd20c4263fc7bd1ec51456293851498fb0f942664c7b8cb60d0263cc68905de184263bc35318eb083c1904c7185f20da41954c6f86020c72635c353063531a61f2857498cf19e433b860e98cb1a2417783a098c71a843b54c618d1219ea62fc5530aa200c246cc51711b1173604180810b993176833838484fb0b1413e4c5b85f60d4262cc1d704d1315e0418081189d31563308c538f7e1e82628c2e10731313e2a185ce989b0acc1be4c4b810a03840634c498762109420447098e1244f2623d0270e9d31167e186ba8e9b1d340354bfb8bb611aa4e2c10902d11e1e0cf8327025513c61d884f10f0d26c6068803f01252346357806c9107028c0c548738ab218e21dec3bd077618e241fc35b06310e4e1ca83930cf51f4623f840a8f9b10a420747cb839642a47d082208f93189c33647c186020c623dcc42708151ed623a86fc8f6700cc20d87b18e9201aa2fec2af05ea174c2fe867a8c1b018406346058c1a181433d47af819600cc03447a58c1612ca3d1c5d30cf51e761d283fa889b0184226479b826e00b42044797806605c4223479186720cc431c478f85763c923c4d03f03711e1e24584088f0702a40b047818e9201a23bfc2fb06951df623f84088c0f0c4438e873d0705180630386010cf51a6605c837884b7046c12d869886eb0c8c1ba477b9e5608623bcd03d00d91dde13880a50ee705b408d47718ada09521d4c2bb0bd10a4e1d4855e851f0a4c33c828e8ecf0134070828d0ecb0614052475f8056041418d82188ebb0dfc1ba475ba07a42b23acd03d00d11d5e0c8816f006a111a3aac035079b0f3403447518daa046a1dbc6f907090ed61db83b50c711d0e067803d04f21d0a3a4c6b1204e02423a2c137068b196c19f433d867a18ac1a2408f80b6023a003c083000d1d0e03e8fe2815701f405544bf80b63e6a25ec4bd097d004623b80108e73020483b473781ae44ca396c2a1213d089e0c98226855b031415647298326433a391c07d22151c46151901880db015c036406980ae))))) (q (q (q (ReplayFast.packedGroup 6 0x382c7e28da48937017c71d806102aa1f743578fc3030603d424d8e650a53068426a812c893738ec07a86af1f861ac401a818300c60154394822703260fbc26a83f10d223a4c223c21d0df90f360c1841708323b2c209806500be0e8e6a88d1e8307019476b8f7500ca104c71d80611c3e050c2238ed301ae03d40318e8d00be0154010849b1daa068423a852903063acc14f83a30d5e1bf4040807d1d46370c12682850d2d060e7ba8e3b00c2019470f814301ea104c01a8183088e3b4c06b849b1daa068423a8529016e0e341e681c48a5301840328e1f00c63a3402a833d1d7e0a9c19387df1fa5135e833866689373dd471d806100ca387c0a18413088e3b4c28f849b0ffa030c27c8530888f01946a88ed8882314340b042cf858a0e1a146c1850cf5060e0328e5f059e3dd40698e3b006a019403081831f9e0a3470f43758326111a0c1c2cf03063dd471d806100ca38bc07a814701a61d52167c01f02da38ec0b4816f00ca392a146c1930f1106de320877509ad060e03280610306064c70f41838306030c05b8413096636cc032805f0a5219ec30085fb1dd5060e20980c3016e12cc7ba8e3b00ca018c0c181b71d1a182c2f6814701a600d4060806500c2015403486af0d621adc7e190270e323f146d38dc1044e1cb414f82d306461d746e641b783063dd471d814701a600d40328dd30eb23f120c1c0c3016e104c2598f751c76051c069803500ca030403080150042117c22a8e0900d21abc35886b50d6e3e7c3598719036e060c14680a506b609a410c85b7059e38ac07a811a859f00d4032806300c2015474c8e331dd23abc07a8fca830701940c185ff0c163baa0c1c5ed006a0194031805f04a217dc2088e9b01a6030405b801500420a7c1678271014a060c13483748823019475d808319410dd61bf814701a601941c0829f059e0dd42088e3e86eb0a7c060806504e61f2c1ba8eaa9943019403180611d0e386475c8e7901ea32846694e09816e05b400a80a502de051c069803500ca018c0308055003e0a1c14681691caa38fc7238e531c8638241d390a901ea3f1c3584fcf8a72126a7e5c3a71f8d3f160bb8fc49f9302dc00a828501493f1e04081d10d213f1606680909f831b543764181803e06040b44db5807603346da4fbd87ca15bc7dcc63309993ede2848fb3898213327d8c1691ae53eae33a846c9f4b0a7c7d24fa9997617ba7d2c2a31b013e8e78484cc8f1305143c480689f43153c2b74f9b839608827cbc25d1de53e361b48ccc9f0335b47c08df69f1707cc18a8f8999e615927c3c64320623d4a7c2ce630832397a7bac06500be362a71dce3b00ca37da71dcdfd1eea104c71d8f81883237e27bac05f1ad93dbe33086230f7500263a990030b1a4014004812c9ec3199c4064f5b8a9e15c2097c07f025d20a628d88288b3736f463081c68b2f166c31385969c7735446ff4d419d9a105c76b48e79da61dde20b8eca8ee718043028254893701940098df700ca004c02f8d8b00c2387c0318e8d093612640a1803501ea38ec35786b10d6e3f0c8138f9f0e321e1c75f8f5b1b861ddc47381550ee63502473c01300be01946c580611c3e050c2098d5d11ce14223bbc06100ca387c07a805f1b1600d40a180631d1a02dc00a8eb3053e1ddc1674f5b80be01946c5803500420244391816d02ee09c472f86971a823a8c13a8eb29c77017c0328d8b006a018470f814300d136d60bb8cb0879b05b41e64daf9b5e38ec0ba8db49b5f05dc0b78dae9e9f150c69d4cf78c42187426b4c7d9a76199a473c41b1aba203433388098f7a1e3440448df898231f2449c63d0cf9202626084cd07ca200c2af85431011209e2ed80a308d9004e20c805f0026364a3f0c3671edd17e61d5844a892b1c7418843ff8a82157a1d6ccf70ccd073e0f985648027105420c8495093602dc031806100be015400f8015015a35fc6b78d891ada3d243f080130d1217e42e9867b06aa0d5c05281691ad635cc01d81750122066480640138832105402f8d891e921f840308d6f1ada03d424a84990826357402a88e70cce0f943de85c511be1e342bc88270a12133c2af8565039e0eb40208013211a0ffa413c06100be05540de851b104d1f8602f80611ade35b407a8d9100c635fc24a849b0932357402a8f410fc2239c449880b0cce05543e381a50df20e140cf8327054e3f4a3f0cf4100c6017c6bf85f900be01846b78d6d01ea02dc7a784cf09f21f840e381931ae93d3e0618530996332c40484f4980be01f40418d6b08b236323f0cca90fc213e43ee45f9853e36542fc8d84913b3c6c6c5486990d2217a449c893093222727a0c0b7027e071c71c4f398e3e221a799c05f1b253ca62e8856e9e4b0d5417483a09e3f017c6c44e3980c2017c71c4d5d8fe2030c27b85010a6235744528517114535766ae805f0832364278ece1f028637da434c49910d13c6e20c841b1d913c46357869b07f53c3632a8d189e17106476a4ef18bb219ea776c7fd0932202a303c2f90c0d32066408c909abf0d7c1a347f18186357c3f84e399bbe38e46b6806100be3a960a08d6e9c7301846ef805f1ae9377e6ef8145028e37526efcddd0286382a659ccb302c1366e0a18e208fe3017c00185010fe204fc06180b700c23b7c2598db30d0a19ec6de8d9b1c4637660a28e649b7b) (ReplayFast.packedGroup 6 0x236270cc3611971382600988b09ba70da465c4dcd805600b413780c5227937060ab8c5a8ccb420c3324dbd8c920da433f4dbb82ae06326d6c5470c7e3dba6d3cf550efd366e1b38f631ea21dfa62ac63f18aa34922d1c3db0b45354608181689a9f03bc2594d4b8e3e3d4a3dfc7bf0ccd35262dc87fc9a8316847d04d3b8f3e34563d485ee999f191433e4ca182a6070226bc4d7070d325626486389927149c60143a3894e12241d14c8f98b63d5482d4c6385c20a62473c5a50ae112b6028846c87bb12b41ee846c90d31b4c3eb867e908f16dc2b8481386ce3ed2404c013108d1ff610585768fe318f478247638ec60a623efc1ad12991f7600988128f9712642f947b3836a23aa171c2e305311e961b58f8320da19fa3bcc0d70ef11e263248c948f0f19142bd477581ae353a3b9c3a71a911d9e02d8cce8023035c008459b810a166a349c03d0d251d9606880908a2b12dc28a475d81a21eca3abc1470ead1ce615287388e5b0364396433388e20cca3acc03b1f891d563448f248e47040c6a5471986d23d7a35ec0cb0e45008e06080610046030c89e80632052003235bc3591a291ab602682188d3f1704221469780fe020462d460b8916138c62446098f5217c2301c0e10ec917ee31a85988bc717cc65d86668bc318dc1a1459b80be037c3c7451f83960a9c11044578c720ed4223c5570061047631e811c88733acc75a83cd87621df21d1c6890c290cce1d3844a856316246a3428b81d610fc03d41dd83ba1a7a085c10b1ef10a06045806106760ccc0ef8639078200c20eac1d5046d09a62f080c50bc5089e33f87d50e0a1c3c194861f0af908962a08c8f1921087602780a483070f24631849e8303012c21c807a825718fc2a08d3b0cc50476356867c81271bfc110405582f206e200fc07d010636ea009ce3b002638e409f805f015a060c2098061003e35bc20c811d1b35007e71d80130286007c02f80131c7204fc056818308263c7c6c984151b5a363a00fc0131e82018c02f80131c76050c6bf8413015a04fc71c811d1b1e024c6be81cb0256004c71d81431e9203d471c813f030602dc02f8055038205b400f846308ae35ac6c680d101220eac112411d818602dc6d9859b0965024e0098f41002638ec0a18f3300be04746b580d1030604ac0318d7f01ea0304010837f003e176c22b82691b1a091c6c18fa50756024c6c282750e2a0b2a00fc05f002638e409f80ad1b7a3184031805f002638ec0a18d7f1c7204fc05680611b7a19ec1c8801e823b018c02f80131c76050c6bf8e39027e02b405b8061023904ae031805f002638ec0a18d7f1c7204fc05680b700c200ec02180411ad636246be811d8ece117c231867b1b1e071c1c88689003f0cf46c3832710d1004e0c18e3b00c2017c08e8d6f01ea04ac6c7841508e63ccc6c48013034213541138d850302017c08e8e3b00c235bc07a812b1b1e060c23984151b12004c0d084d5044e361410e86db1f3e007c02f80611ade03d40318d7f016e046c0b681c503820e3427c833d1b0e0c9c42d422780be01846b780631afe0a7c06e8f491951004e08e805f030604ac6c7806300c2004c6ae88db044e217c19e835f0f9d089e6ae88db00be01846b780631afe0c9c3e7421d823a017c0c1812b1b1e38ec0308d6f01ea018c6bf87870a52004c6ae87cf11b5007e08e805f0256363c799818308e638ec0308d6f01ea018c6bf80c100aa05546ba87dd0326036c7e7801f1fb21e1c113812d1b0e0c8c1f7821d05621acc3ae81ba843b1f7402f80611ade03d40318d7f00aa0a7c10e8d850d2a060602082471af9007e02f80611ade064c00f86f7037205b40b78fb08257017c032812b023a364c20983a2825738ec02f8061023a35bc07a80631afe02b40c18413018602dc02a845f1ad600ec2298d8d08ee0eac259812b1aea024c36d828b033235cc0c08772812701f4031805f1afe030402a8021204e1a447e381cb1b0635f413482710502024c0678d848517047402f8e3b00c235bc0c180f5018604b426784d50a623642095c03b00fa03d40c98fc5019a1afc35d8fd90d2a1bf410e812a823b060c0328419023a032c1458d411dc2117c6e5428b823a035406581830832105c1458eb51d62117c6df428b8826030c05b87a5023a034c06581830832017c05680b700ca00546e38f85079a180c304867b05161d921e6c06503061064473811d0196371c0698f8500be02b406080b708c60e4c17a80a31e3107e635e81f8823b38ec01a80690306106471d803501820194031806100aa00843589027023a350474a8e251dc203d4229845f1dba372c1d580931f8e09c41348ea8823b1ac41e68447023a38ec0c18419204e00d400f84591b8e02440b6817502d2393208ece3b030610640308e2101ea018c74886b11f3e1abc01a80551db6020c1d58cd31f8e39fc753811b023a05b41868fc9192611a2223c3cd088e104c030851f1aa2389a28fc4130d623e7c02f80ad018602dc259860b0c0238ec07a803500c6017c00a802107ca046c08e816d061a3c641aa849b84320932223c49b00be38ec03081550fba1abc7e186b10306106401a806300aa398c7108e91044e064c07a812d07de0fc422386908937017c71d806102aa104c35890270306106420b803508be17ec24d851f0fe23d8440485088bf7)) (q (ReplayFast.packedGroup 6 0x1662876c3eb21d944a62a982030ae1449e1938e26a24b02e40e3512386123de25ffcfdf17fe3072835c65b20d5328e1808ca284f7097413d51219d02372c13b8ea89d4b377c6ba8ea51ad944761f2846c869f09640ab834ea23709cc1c1511987ae130c266511784e61dfa73ac677031d343674e8d0d1ce944260459108a22b19dc308511386d20d9c51742a9855209aa888c25d0695443e1af8efe8ecb00fc3b2510d83ae09b2885c103026944261d98030a20f0aec1be510581ea04b2881c2e9053143fe159826e95eb2bd451650fda27a003287dc13706851c7e38f8310a1f30aec2f54c718c9231c27c2c367070934ae1808d2a8e8b1d1419e4d479f0a35d23e8c7d11a8e184a6d3c25d1b4d2c7632c90e90c712c2e5858b1ca1ef0d9c57d50f5806a01aa879c34321e3041c31c4af5956e097457a44dd89ba13947954c958cb63252877c303060a00c2876c35b07ae349a874c30721d1436603180c121b143ae27684e10c7143a6184803096cf17ac3094b1d96ce0dac58e4bff8a4a2ffa693cd27063e0c0c01844c98cb613241848638a1cf028c2344afd86ce0da457e50e586ce0d2a4aec95d12ce149c4af4b0b86d20d9c58550e38e0a1f5286fc65521bd438605d81c6a1bf0c2419f4da7a0b60d9c6d350dd85f60be45804ce799ce3d8a86dc367199943660308379067943561af867ea1a70da477f4f899f120c42868cb1912a2049c5d74aeb83e62baa2e7c259088a173a867c0b906f54336231818ca19708a41a150c987621032863c5430b91431612a8cc5049d048632381209e87149c7a150c38cb2165285fd0a906313d0e25b8f4295ef0f0c0954a95952a07cc57b4d158f1a345285ec64921070da485e47d98c8e1f6433e427fa10609fa85ec2c51ab142ee6ab867ea1730da41db8dbca16f31cc3b550b58d120b7c1d0505f8cae18e4223c555088d02be2e983d9015d3f862ab905e9abf130c85544d99fc200c2090cf4d1dfa12dc29384d90d0204846af50b38c8e049c38c87d98fb21362857c2a101ba3e4267ec5d3095633f278cc6891e311efe82e87bf0fa93bd61628ef50a760e1a855c3d3099942a60fe820d0061100632c82310aaa10042cc50a785760adc2cb44c7898e328a852c0dd0365428e37d86ba9e073c0c3334f658c863d92781cf0319c9419e1c290671df5169e32885a71a31428668387a69dd30da4774509f86d22cda84ec09f031d41ee0f9907aa137055c0c450998b7e346284ad02319c9415e162905697fb148c2928bfc8163126405841598a460562845c7191eae185a4aec5230a4a2572434c869210f150c2e550838dc21e52840c1f31a2d02c605885f2a0ff1d041c1507d8a2e2af2372c71d0dc90efe24483bf227941ee17c8c80a0ef0ef40b547418d4e1d02837c1b5121141b6247852a9efb11147be506b898e18e2834c44507861192832c525199d3d1625b85211e892f5e3228bd6a0c70b142f850618b723462363c6c70f4d01c603887daa0bf08ac2cc4e998ba23a6282cc5d10aed415e0da8386a0ab175c00e809f07d238fa113c649044d414617c86430651336e042808b016a02fc66d504da27a11a2825c0130fe5411e2578468a08b03bc7b949718a2e25c2821c137067941062a385caa07f190c3208a9ca07714942918ace99b302d40e38cd8a06f02ec295503589323bd2818c189031a03840e34e3f9c7e11aa817c0e5096540b61088572a05719043218b2ca0533d5c1895025834a059a810c6590462153c2d28594a03f12d42664c858ba2321280ec2f920a935666ac867ea037149c4494cbd997a3d8a80cc5990b2a404e2468408a023175c2d14fa99f523d8a807c5250239403611d8596a00f149c33e500187ca35027fec5af0cd93fee2d78d1a9ff3402c2214ff7822a0c527fac3f50f0d3fce24c8ff18c8a149479e4fef83e6306631e8aea8c0f0b140f9860695d73d8c78287bd0c3e1252500caeb0a362802575cc190a32282a570cae10a2e2baa7f5c51b13813f9e0f98a7a9c77148c71d4fe586d241727f1c51b14c1352e08a81ab1a953f8632c85570c7130e6612851718713f7e293852318113f5e7eb8c1d0a32283a7ebc5170a3628127eac09f07ce11b27e9cadd0a2e2b9a7e5cfcb1f9f26a428c8ada9f97145c4d3c51b134d3f265a18517167127664ec851713b53f1e2938c009f8b1c3c2bd4fb58aa607fc2b84fb18ba2153c2cf856e9f4b0f0c2664fa19342146c55f4f9d86d23be46e987bb0a6e3bf47af4f75835e348a7b7c05109993dae2df82ef049d3d866928f9d199933f63448cfc8d4b1a943314cbf997e34a2765c2bf1d9516f62de8f609403145c5004f6585f23dba7b0c2ef0c253d56292867c9e931b1c3dd4f338a8218fc7824f2585f219343114f1f85e2186278cc2ef07313bae2db86189dd335646de4edd8cb20d0a72ace551df13ae63428eb89d9706941c34ebb835e06ac48e4eb98caa3d92758c1f30c2f0be418843bf877e185a757c01310b13a6e17c8e9a9a970da46a54eab8782156274dc1e906213a662a7859f0ae13a1e23e84890c290ede1db87da9cf3082c14848a58026229272ac2f91ed5394e23e84b29c8f221c18982f91605390e0d781ab12e5318e1aa8c629c7f44f423e846c8fbf1f7c4ee48fd835e23f271dc52517ed38ce0d58dd29c5f0f9c2664e2b86aa) (ReplayFast.packedGroup 6 0x27c426983109a433244811878d06be1ea46904f358cf216fc789cd190c560c6a751c35f22a1347e23a81a3215d206e1af821b067d206636687d68f830d4c3e0457f8a82191436486cd0d4e157c3c3857d0bde105410d89e70823170c12743ed93b60fb43de87c30f761e3438e86cd0d4e3bf42088ffb0d0e28243228819140e150440d857f141a333464885f106be0afc1cc835522c515fe7fd8a090d0e0bbc2df8f6b0c32346410d8ea30ca615fc4f383f513e1206e1f687bd0e3a20645038ffb14121e340f48c90903316e47868d19137618ac3138f7b0ae23a6c4d4441188222732341c68905de16dc3084411941e3bfc4ed8683140e0fb43de871d06d626ec68f89a920b607a421c8a0d05f6283c1d6836d06de1eec77e87c30d4e206c40c8893082217bc7c88cbc88231cc42f78cbd08ea0b1c139908906a23ebc07b84109a3f0d4c10787c08d07276c507863d0d06264c57589a906a627346748f6913751a0e4ed83ed0f860d54170910914150dc60d183711f21107617783550d12443c1cc426785de1a2413343ed9f8a264c20e83ed22da346431586271e6a15c44d48a0703e63a021f6c683141a3d8c5078ffb0b72170c5048a0713ce15048b882bf049617c43d487ab0f1a1c3c2af878707860fb420b84151a3e363c2418f12a2e33d8c5078ffb141216e450385411f8a10748b191790ac20d4c3ca89cd13521ba482d5163932607cc4d4912186a60c82341c6830b7e45b2341c41d05de3f143414ea3887a095a341c9931ec6283c8b182572016448221cc2ef0d123a642db86190c22120c2f582b9049d10767e2917b22e228348b682ef0d1228240f489930b7e3ae468c86191376189c329849313e21a0c503820f0ade26a41e1843108be3c3c17c89e706220fd439084391b861b2c13a841d1d46019c29982548d0719142a0917906a627344d482fb06d6416c269c71b1dfa1c94311868309a60caa8b8d17b141207a47b18a0f0d0e45c45038c9120461e543c6835f0dd21ea42f882bf07320d4c4e6905b135145c60f4820f135216e4786917113761f4c666836b139945ee7fd916ca2e31c7482d89cc9f8b0d541709171140e3f140f4916d22f33fec3438a09073245de1af9022a2eb0aec7f45023999a408c6484fc5a2e2281c170835505320a447b18a0f1ff61a1c5048399074219142a0835f01c2070427f89f122c6170c4f38ccd07ea3f143ea51639ff6458a8b8c2e106aa082c148916b22db3d8c507516b9ff616e48b1cf0d22bf14cc127515d83e2416a8aac1bd02cd3e4606e84751f2144262a186c90da645542b04d3b9a76172286bc0512211337e3248cdf1ebd3f6e04380ef1fb540a602b90d6963f2c7c28b8b20a01f11dc1d583fa9a1303dc0c8816087230e441c5867a9167018402f9170913f0f6480f436386c60e0a428c89f10a2403c42f489f90be145c459485190a222c44604851913e030c29887f710be0184458916310a2388c02f81431b2122c68b68d5c9147191c66f905c90a301844288d0910d52146428806300c20cf41a1835f05ee40a482e489f9146227c42f8d5d0a0e45aa451c85f101a45a46ae488d9aae3e123fbc7f722ba3574704850311621fdc8ae88a30186133c2988d5d111a217c05b880d038e45d2451c7f722ba35748af88c0913f140c704488d90be227c6ae86530a4a22323fbc85f0a2e047442f801322ee1fdc28188a28fef148c3fb517791623d0210fc21f0af937667118dd91b2145d60da8e649163457408e88b0a2e7004c4505171837a05528b3c2fb0699457642f915d0c52004c8b79166902b146c40a516f87b21332452c5350bdd127624e88a4a2db217c2928523116545ae0099166a2d314943fa48b1a2ba217c00988b11aba14048b3c525114122c600988b122ba230442f80c3018201848b2853122c6388c281880d024e21ac32c85e91dc94596031805f05de170412a51638a4a23028b0c52510b545768ae865322bf13d4704515d8cae004c8ae84f5115545767d984f50786004c1f2812b1151456e34487a2a2b317c465dccbb0cc5334e03180610c6a189c1a148db85f6188a468c2fb203e188a452c03719a6234243dc4350999217e42f88a510f6236a42fc85f114a236c0318061221e0cf2655ccab00d9229628088a480031354000515785fe0d841945155a10e07a412c8290a2a7175434482e90c2121ee674887aa2a30afc1cc514f8bb23ee42ba514d8ba2168a28fc1e304dd0e6e0e5839b0a3d089632282248eeb11cc3ba474d82821d3289ac5ab22692fee0518bfaa2530d6c19044018b62100267ec5c119f935262ec8d4898d3175c6344693819e1a4a85ac5d92251066e0c8819a811f097c047400980b200223a6c19322091ca620d803900d500060a2877508321634394800f00021d32173c2e705b2031a30ac2df216a19e430a4fe981de3fa28a5c35d1e0145260f48564908f1744423502d85f6355608a8f6c99970abc6654cfb8a9e33ea1e8c309060e19646aa854f08020f4481690e8a28f148c7af4d5986ce35628a2c5d10b6e3ef28a1c085011611aa8a0c6770c3144fe32c8231227304cc1a14c95a1d232525f5c51717d504c60988342a26f0bec1b3871ea26b0b742ef8612a26719641189018a2630d9c554512f8452079a896cfaf0d6116462c88638924f0d9c493512b8cb2))) (q (q (ReplayFast.packedGroup 6 0x3d4a659c3bd08192c3e57e8b0e82e300fc0668171196509fe13f8560a41b130426191329eaf185c7ab8dbc9ef71a242ea82e90c31359e7bd85bb1acd482e0d58c5ca4130d740c452078cce052435487c486933b1475483491ca141fe83f85f08e1319e438452058cea19e41cc5203a3ee45ba900ce211bf2050c6c751ff97f2149460b51fd97fa306a4abc5170a320fb24aac9550a2e255a8fdc3d908d947e61f08052a3ef18a431b8340a3eb2bac2848655068147ce120839894bf298428b8a5e9f1f01f414e82751f1d134e2a084d2a3e318f48f7c4cd078632fa6aac2f91aa9413e8278378a3db0f0c2228bfaa3d70dac17f812719b947a612e917e886310c426648299052217a873c5db21cd479e31a8627067d239e2ec820b11cd24ee23a81a30df9249e15d80c68de3249c1b4836b12751bbe0bb87428bff03d4193839a873b0d5c1ce400588ea034428981610de21bbc05986c10896001404842af855e17fc17a47b581b61ed28f2c3531ed113b627084ed03bd00060698000a3c71db424f40398072106c03651e1883201b230ac6890c29477e2c485e4a39f03bc2fb8483239d472e1d891caa3bb053c09b45918b1a1ad40374221864e08822c7c58f0b21476e244913c9e2b065c78a51d980721de27f6c14f1fd9002600483faa3af007403d51d5882a1e728e9c5ff096547462148592a39f10ec25951cd81ae40a2878c10521e13c5623a8f14832b065415086fc8b8f0ee42e34ca7876a329a036c0d700d9161e0a882ea8b03161c2c051cb884e0ac271bc5d505ca42ea41dce3710752d8e58584e902562c165828b1506d62d82582c36906ce2c0a274cb6306d20d9c58244df89d2137c31c4a43a22628c41b58a429c1f075412b4da396260dac5af4d9f9b3e09dc1398da29b3f367c13a8e0ea3930eec26651c7995200248e2c00f07f5249e4938928a3872a8451c81f316852cf659e8384a3830d9c1b48b00a1ef0da487b4bd78c8e2f5a8dfc36710e146f60f98da6a37708c412a4ce3802e009c10c91b519c533ee2eb8cfa9ea3175c8dd4ef99df23d4477948378a3620da8ddc3e5228546d600b80272369338e1ae8ce2a37303740d951b786b633b26edcddb0e3146d617282189bcf19dc66c4daf84ee09d46f34ce3810a02246714d9d9cb6051470d4d7b828637ca21cc5d1087135a61f285769acf18d42b94d659b5e3672680cd671a0235941398d689a0309d413b8d7a8bf718ac2fd481d9a0220728d9c0bd06f136060b881b89af319646bc4c5186aa31426bcc2310b3218d419f4d679ace35e413c8d80a363170c8c251af805e00b418551ad840e44a28d5c3e51f7231a28d3d1a716fa46a628d89caa34f146428b89cc8f4311b423483c3088a1e824ecc9d90a3614645d842038aa6080c63450bb86b2081c148431386ce42ec7c2411385fa044c18951a5a0f21af28d1c0e719894686648857d03d2086c126461f99e220922b1c0f5034204b224ac78d092a187c2b141d38396074c188519f8c3e0c428cec6b1204e1d628cdc473093d46660cf91048e53035c3944cdf86d2337a16ec2dd045a09528cbc0e3031d46562ef8fe886a30bec12e8350a12b425433f51939d2a38941938ec4a317150c8c58662a3230afc884518f89c6164a8c6c3c3203d462e3dd8cbf078623428c4c34321e634b409b51878b4a153c2eb8f7e9997039c0e04c95992a00c2247c48f1995461632a866c9ae3015c6b84d7781aa036406e8d769ae3016402e8d708e870e041508742876743f41d9800ca2ff0dac17f834aa2c706cc8434e37a2fe38dc8b151838dfe409c34951818bae15da8bfc17722c545f618d86730c7145ee32b8fe1080a00c25b1cb6306d62c5a8bcc0cb00d945c615a826ea2db11fc207472f9de60d843974de18462093a6edcd571a4536766ce8de102e2376a8b1cdb102de36aa71bc1751c6d38f60bb81751c7932ee65d85f2a2a30aec2f350d581f604b2165c275053a0b2a2b6c56d00a142be15386fc8847108c1e64fc5806601aa1a6c2ff06993dae71c87e29b53020403f8da88ad315a402841b3839a09cc0d94f358b86011a504ca0911f606d44ef4d19923a149448d4ca193ce148c4f245718a9e16842b84aeb820604da4ebc0e7038d05ae24283b902d5251e29288f3928e06d40d788f2928f251c0d689d68d07174434148e78a9e239a4edc05900b60cb23e4c04704990e7e2ea839e8e073f6434a84b9220918260de835718c9014602882188aff19d46a04555841e155418c86790cee1f242b845558c5618d433686750ae110162aa84050b31134e2f787030abd0fb64ed83ed0cf2134c79a8aeb141e18242bf8a0c8c130bbc2df8c6504ae039c650457f941219e433a857f057e0b844c985d7140e282c7b586088aff0e641d0835f199a1f5c2bf8a070b72346412b86270b1615ca575c3ed0bae2baa751ceff1d4632f2575c9db07da134c503865f15d53cd64ed83ed09a63cd27d7cea30cfd3dae3cf908704ba273279acffb15d6175c5034aeb941e18f433c86751ec61eec77e8aeb13260b8486a839895d7283c7b187bd0e6218f457589a90f8227344dd836b1f061f3c28689fa89a7276c0f485d7140e134c5048ffb141e18f478285431415134e33c86750c8a15046908a0d05de3ccc1cc8a0f06be3cd42df8eb9135234644dd865305f2) (ReplayFast.packedGroup 6 0xf0c3f18353064207a48f2820f00262164454864319813d0628488511a571f8c890820f24f9334e450831e916722cc3f147e98fc6018c02f82e10fd122ae23983fa907f20fc450c6370999223e1b0911b1de51fd631f91588fdf0b943f6c35d0146176c14c40a7814e01aa3f4c20704991f8e45084f519a602dc0e3885f1e8222ac406888f0fea214477d830d0f7a1fa439887ed0fc60d6c0c48157069a1fba3f1cf4119a6217c28d87e299a7140c45047e980c2018c19e835f19a6178401187e91a561efc3fa506789ea21423eec51b0fb9412e1ad8d5d899a18dc18d48a1911e22ac704801300c601846ae833d06be3abc0d2904b09f22282825ceaf016e071a450d06711413abe030805f1d5d3576009885911563824447806100be35740d28eaf82aa3a948254d5d8026386443748aba1b235742df91691d5e45846ae888f00be192400988af115236f43eb86a70be20afc2d791a1115545a62dc8d5c9d5f3abc8b0c5c31abb223c06080b700c6018402f837b232613ec42f8d5d22c2141c8b481c7036a48846ce83271c15464e060837b0026464c42c528189f6214293fc35f2327018c0309192911f217c28b888ea4fb20a47d2c4f910a120a61a98c6b2242344c7b48637060a07a428284f924fa42a4459885f1052216c3308fa524fd216e320864310b53e963de878d1f4a159293fc51b103d49f6635863721551996159924e836306c433280d502953ef62eb8fbca4ef125c2f740019dc63b5c23d8ed71cce3b8471280011b25471e4fd852713e1069e0d3900aa0d74214148503b810e031a56dd03b24ee2b6a75aceb51b8e03746df4eb5819e034475a46e19b9605dc733427b8dc209ea6dbc4f900f5002e1398db68013471c00580089c6b3bdc2664c95a0d63252716ce351c5a11e47184e3588f611dc71a43cb80860f2a93dc5b9230949e633187bd0f3e456413985caa4eb2e945f98acd1b362dc2896c5c504ad35961fa8d6483a3074415182649af7342489692749a2335ec6c34c4786b234424d8d1d5188e26c293bc52715a1314e7b88c53208136be6d78d98a4eb00d4069814700d149ce040829d200949c607884b29a0b17e4682900e876f0edc666526f88d208742325215a42a16727accf59070949ae28d891ca0b341641ae84f71fad49a61b08f5ca0b349ac93483ad20b1279628b89e4a4db146460a4bd993ce14645ec526b86ba0d647e5526986b20d747e5835506ba276427c905924d231741ae926b24d2145c47a526b8a3649a61ae926912ce146447b526986ba045426084cd24d20f94503526986ba045426084cd0786199c3de878d1a52282a85ac51b155d41661ae91a69c1b082c17290590c2242d4775845f1c19499e042828e99af335c4155263a3ee0adc2f0415fa4c6057a932c1fb041200c2931c36706d626ca930c51b1365497e0508052939f146c4e7434d86c20d3292ec1b50356273292dcdf31cb6050470d525981ea36d292bc241210a0a3a8c1c1cb2306088292ace5d1cbe35d472b8e631a8e0e940228f1091fb23f45e08a0b035625da4a9c97912a606bc47f48f191e227540da89e6902707a4409525382de3e12928c36722cd493e31586310c6e147a926c36b20b9492e1b58f5e9b0306446c04c5d836a31726b3c20f1acd3bae2e88eeaa3b70f048ed4221854e08827aac6471ea90b2e06782ca8bf311dc2fc50a181e242828eac47323a90abe07882ae8ad3076c2b44fc581963f121cfc2e9073d45e60199178880b195c2024d0982de34221eec5d507b936a603e8da88aab16e42aa52498c4a18b41348599091a3cdc8a8800ca1e70c248794c9f819e327a881c673031d3d0e3238f428ebf00643af43dd86aa440a1d1c5d30745025e04b83dca3930ec48e4524797a614945ec43cd8b260f342344e0f9c1e09526c0c0cd1b0143560cc90d4856b0ad462c45e18c52178244ec89d1da523f647e81ad036a278247ec8fd12a117ce15f84930be549161b08d569e530f947dc8f289a930f946a452398a4a48e2903c127240d490e26084f2a4830d5c17681bf074148fe093923aa47b075c8b845ad8b5a346a91dc36b05fe228a91cc1af1bb548de7d2855e9aaf0bfc3db46818c8e0d9c8388d570d0148d62a78c68a457105491547fd8b761ff2919c5bb206548c63228da099730d841a6816f197131761b38c5ca45f0ae412a522d87ca3ec2915c5410af539e62ec835505c239e2914c63f02560f0c7b888d10f75474e0f98c809b3b36746c350a18906474a706d171051d20662a08ccf10321e1a68acd151a51368685085ee9b3f38346cf8da0a35f03b40e343bda35e0ef2913c36b0f6d489610d82bf049d1b9609386e4a44716e478652219cb2384c0a28d7e9fc7093415b8236931b3f8c4c64f599eb20ca290fc2ff216146862a087d30faa1e3438791a0a33f07cc2b0c78d0e3a467c2b0521d86ce3d8c3e787c70a6e1be47c2439d86ce41720c3c10b030d0b7e16f8689073939ee7398e7b064e384290dc4e715d50dd60a28374a433139c09d4f8985f63e22819c3db2301385631f90329c1b02346cf8e0d04f2385290bc08d04ea343290ac3bd0811484e2d79184a4232dac0da8b58996b11e465a4f11a3c211cc788520f816a0712670c25d2081328e2e58ce1069513661808ca309b108561ac82151a4d1b9608a81490dca)) (q (ReplayFast.packedGroup 6 0xf841e787e8a2eb395455f5129a25208348ba517b95c207cc8bbce5520b62c1a8bac35b22e71fa418d5169817207028b2c1ab1261458651881f31629457e2548612a2b30f948c051419c6e081c172915e9d3719043218b30968b3a6c3f649bf937e146c5a24e0d8baa3832562c20b0fd90816102851c956b2b845158ac5222a2ad2547cc4316a22a3c5cb91151795449e5708a2b23d22ad288fc04704a1317658a8b43126631745814a5994b22f248f48b60a23726f428d8b42a22f184411c860f0846165a88ac25d1df143c605c822f21892f6e1bb837d0bbe2f6a877c5dd080e165a876c23b068535a62ec820b1ad143662a890d8a1d302ec17a50d987aa32ba80cc54f1aa60ec480c50d7898a430a3fec5d90ff9430e10881ff006142fe5578367157d42a62468442846b19642ef82350b29282650481ab035e25d27bdc51b177d3c3e8a98f7b10b6099a257cc871e1e1f4417882e524dd129e25784a7018d030617780c0a0cf02ec0e2505f9ec61f1c37c87bd0e620d9c673911720e135366a6801289933d1c26450538a3626aa828c51b13e91a7e1f080770d3d40ee2e986189f8f3f1c60a4fe98d1248143084fdd8cf245027edc115238d12a625484b1018d3eae33c91149f4b0ec480945fb89d617ea277c63309de44aa7b5c445015d3d9629387e09e8318dc3ee83e10999136632c8231026238a426c4f3993ba14645d94ef791f214644b44131861204c264cd05b193241c2119c23322553bb621b84cc9d97145c5d94eaf86ce3bfa71ec7bf175538e627a8aea9c6b43cc87d4e29841a31ba704d1b90bdd2f765b48be097b7174c63c4b69963e2da45ed8e2906d63d8c3dd8efd228e1ef431e8e0917b938a67b1863d0f7a2f9c704c543243e12d48f74de3a48e148c2938bd497d7097443448a3824e228a5f0cbeb17c11b661b58f430db2355a6d9c1a524112f6e1b58f630f763bf45f1914717b52da65b5851716d1359e17087c918c534ae38890508f1314343c44d27a1ee2c3487b836b16b1279628d89e499ff146c5644cdd8a8248a2656c25d210d1b960d686e4994f46348584c95824e389242cc4c110b1320e5f4851b13d927564ea851b173d31de4da851b164131ae4e3851b16d5084e12e8c4e821b0434717803084030d642668cd3098a130c10982010061318631c83bf0996119262fc2fb2101312e7bc818c973b2e7c28b8b9c963b0f4c01845f38be6209a4e2c61703d222fa493c3c311c7407c7b248e183e63e22460d1c90bf522fe3958ecb0fd922ee7818ae0916f077c126427f86ba09fa458c2531162093a459c253049e012c458c0e900f522be57590309153442c818486f8c664832435c6330c6e4852176cbe30a2e2f6a131c2ed04c5004e0098e3490cf004c81d48638026325242fc01324c9216e0099174842b004c10a44478026111a42cc01320bd136600984d885bf004c16f485180263f72411c013194d207e00990d6902b004c493480d80262c72405c01318bd098e0098262900f004c8bd480380264652173c01305cd1fde0098fe88fe7004c7ed461580261852247c013091d1fa600990ee8fcb004c87647e38026349a3eec01321d11e5600990a888af004c22b478f802632b23a0c013189518ae009878e818f004c0634031802600c228ec0131ded05ee6948ce5078607a40bd41618356045479c40fb84b20afc1f140a985fe0d341b08cdd03360e1407d817302c202a428e460386ae322a2d6ceb91465155675c8afa89fb174c78344fb8bb638aa05bc0b719c90f2617087ec8633013c301427f8bb6028c14b427b8d4e46442f8417b904e2fec3f680f11ca5030e051818c816f09ec3ca40658f52418a030c013217d017e167874120c5008611990c2802b43c409b4013802600549408013002a00843f1868706a60c643158cfe8043008400ac015002613dc8b94021802a004c0f492810fc60d4c009868709f616b445d91650aaa22fc69088b6802b133c45880138026017c00a904b20cd00561ec80139c1200543f182ef00420afc009880b0fe63bb42f14013802600543f18061071a38e2031cd111c350186704806100c60cf442c8643002a1f8c17788af057e456202fc05f10be13d43ee405f90a200543f1802100c20d4c8f28321048e017c40688c110d638e4093838d24fe38a202fc0150fc60d4c190824700c6019463585fb138a07a463b91e510b6017c1c68ec524fe218c829886680bf00543f182e100420afc71c8f6b0fca200c403854104fe38f40bd8de280470e941e440219a563e9200ac05f002a10ec01087f71c11008602f87e306a6005421d87e30046030c05b84b31b66318200ac021002a10d402f40c18d12320a02fc06300be095200ac85f10de030401087e300ca018c02f8443002a22cc27e8d670b62093440a81e91166190433087bd0f1a146c40f8c91104500563f1886f06a602dc00a87e9209607040528fab074121be8338020901307a43f640c180421f8c031806100be095412691650b7616c40f488e111c60304435917706790306471805f00c609340f480c30182018440485e9224e0892404c06300be09340f490228bc3178426647f780c6017c0098809049a21bc279c1e919cd0086032806300c2017c7048f4109f2130445487f709e609541268eaf016e00840e084cd0ada447c87348a9899a) (q (ReplayFast.packedGroup 6 0x862ab80208e071a1c62840fd81fa1c0a2ffc05b0bfd0e6e02d839a9957015c6554b65819e3e3a54ec48d23bd1ade20c8f10842b1adc10a49c18c86355244ac2bf242d065606c81948f6b065c3da4005833a00121e0c3c122790f462d883d08223282c8088061153a044409c86670f761ef444a89c11f9228be3c68fef0a8634a451a8a2f0786190446849c199f63f2244ac061153a282c08881390cce1f1c37c8b4f16ca30640f489c082732a8428b8a9e8223282c80886431416018433387bd0e621e343dd87c3153a15e4088813921563e1c72a892721a62252855c061153a199c3e187bd0f1a1cc45058111215604e62d88ae1221e28841bb8ec50de22c140938d291c4a0f0c09c9129898a1332887c35d11523894421891f024e2b4a421c2e50baa4422088c8430c86199c3e386f90f7a1cc43dd8a9d0af23e1c72a81e92156249c44a88bf02223e5c8ca50ab9caa07a450586670f8e1be43de8731153a27045558a8d17923e864478b949557199c3dd87251fde2aac52d49c18b620d744548e25117e4342421c06115c2190c33387c70df21eec39287bd0f3e1cc43c68a9d0af227042a18d2919ca315c704804514422ad47bb8843122e48345534f779d76491450d9057155d3aee4808f97122938265708cfb8cce31d63de879f0f1a150c6948c3d99ca2f761e18bdb83d2173a5b2cb4f1fde28fa599c8bf03d2392244ac895129a2eac311c0410e4a0be44ed86228223243453680410f761c9417c89db0f7a1e7c08885cd0395173e13f85cf17f5270603089c09557244451f8a71248a2932503c3c50a8a157a47cc9dd11f206d45034a9d80c2282c2d881c31cce404447e89a914873fa44938a17125226cc0d68b12942f285c28d9164942f26ec0da88ec93533e843d9cebb0f6626a2505c65f0a11249e33387bd0f1a150c4938d2893832a8c8698ac0905331d441447e5938227dc7f28a0a85c746dc3f242d7845e0b5c126409b8bb6026c1714837853220dc14b49d184fe1fb441bc2d704dd207628c89d0898f45c42cb42a99ec609ec3e14061988e018212fca9d0367011c14c406180c2169467d4061836647940d9806104be0c0432c8231067e08c42d5837920ea177c89a82dd21e22aac12741b380c206cc2d5835317b63c620d9c0610b5606cc8db8837103906ce31e86610f7a1e3413081b322360aa4261c637098a130c3ca831c8553133485582a883670ddc0d989d88553464c1e19149063906ce1b48ec4812f0aa41274061812e20a4030825f012f01848f2806106021964118833f06860d7c04b904f03663da409b8e3506b6041c31e86610f7a1e348948bcb1302482c5094061898e344c03080970c7a19843de87311486146c8d089d3142e270c8f4899a898f025c31e86630f7a1cc45218517098d290e5448c3d169247a45c7459d92de145c4bc44c7985a2ee459f8b85222a29fa163d1b72322142212fcc6f0cb208c4180833f23660c0432c8231067e413c0988e2909b21e5422383bb1eee167204bc09706021964118910f067d06ce180865904620cfc827837918de02f4180865904620d0c09984c70f29025e12f8097105206cc31e86610f763bf41638b07168e2c641ce8b32812f025c32f825f0a1121864f0851b17810b1e8698bc1175e49345b241b39ec61ef43cf863d1dfe32f45828a43210e0b1c66182c504ba06ca12fc4c123de025c32f8bdd04be0dfc50091a710c23d8c70487bd130e48863cf8cac90c321847e4425f8af2276412f8987242b0b1465e51298a7e48da77cc4b308cd266631b90ab232512fe28d8998859346dc130d12907a6412a12fc6430cc21f1c37c87bb0e4a1f0c35387bd0e62469c5008ef91c320d841a6915724ee020412f82610706064416484bea41b0bfc90f84bb039547fe3ca8320a3df46dc8d0d0ab2251261e4c3851b147146565c4851716fd464e71787e89fd73fac5a35181978230149228b8c9c13190c33087c30d4e1ef43cf8cc30a863bfc65e85cb06d638227d7c7a90fa63ebc2f84097812e41ae8db9190812f025c689916f00c30d4c31b84c509860182430cce9234d025e28180970cb20c04118833f068613d482780150c6645ba04bc3d9012e19e427a86670f761c943de87310f1a276450091a702e63f2467281e919a52046408851b10c1025e2d883d909ea199c3dd87250f7a1cc43c689d91402469c0b98fc919ca07a404b802f0606155c11581e71c7e0aa48058250812f199c3e186a7228616c40098077012e41ac2218f3724dd41ae24985ee82e744541a683611c3205cc4c78d5711d1188e08881ca8447088c503851713f9088e28d926c83971c9409387b7065a072c15382230dfe1a442a684b90c4540ce33a86770521085e72a81e92301081641f84cd042e08125abcb5714820974584502b841e40ca806c51b12f13fe65a4851b13853fa627a8fe915ce2d0c503902b1aaa140c4b94fe98a2e3f1e28d89fc9d83283428c8c1a8fc724cc1b4894c840308041f083cf040e1f8a71dce3b1f8d392682d8617160537ce12785330521361e7248ec11b0e3b0c72d8df31af7144c6bd4aab8856403254ed06b04a128865708abb155628847cb8a9c9d3718fc74d4c93a3fe148c64942b98ba612ac27a83d9015e11b40b58ff883ab0bbc12b825503aa0ae415b8fe8a3230d6c825831b231b) (ReplayFast.packedGroup 6 0x171210fc0fb0c8619843e386f90f7a1c7410f825f1666247a12fcb3315ce06d470c8ab0843f190c0e5413989ea02a207dc6430cc21ef43c680a901f604e448b894d05f2150c6538d288273190c33087bd0e3a04e4100c7bd0f1a34a40bdc3c31f6504e65608cef13b903ee05484f501f6190c33087bd0e3a1e3410f80a920b219843de879f0fda05ec15f8139197a2f2a0bdc2e50baa16ac12f40fba0b2190c33087bd0e3a1e3415c820101f605ec5e342b98362087e0f48ce51c922b02100c17b179506c617285d50f91052e2db91408273330c2a18bdd197d04a61558236824b12a430c40a98152282c088c5bb1f7902a605481251fd602a40928b4f02222d4c0948e9b0cc21f1c37c87bd0f1a052c09c8ae082972bdc8254139968e24dc0da8b4f15560e1c15f8809192104960548139223604e409281290152282c0888e9b0cc21ef43c68ce50f8e1be43e186a70f3e087c4c38a1720c60e1c1398c4f088a02bc7fc4139824a41ac5054125825202a4505841302223a6c33087c70df21f1435487c30d9a1ef438e813904022a8c4de886512662cbc5a681ab241604540d8831f070e052c18a8149054200dc0929028840304e409480a91416044474d8217040226fa10bc99d0a362a82100c1c30cc21ef43c68d290786339402281e90f3e315c2a184130f8e1be40f78a43070e399c80f842d087611048588e5f1aee49546ba82fd07ee32aa09cc0a91416044474d86610f7a1eec10b8201145e04e210bce9b15462d3465b889f11b62c0a100c1111d36072e63a8660825302a40888e9b0cc21ef43c68929162e2c6458a8cb71a5204a458983c320964982094c6610f7a1e3458a8ce503d234a43cf8a9922c2453c4d9902d15f1043e2e08df28153282c0888e9b0cc21f1c37c87bb0e4a1ef439880a9021e16ec1ef82e30ffa085c5708a2102523ddc7948ab48253245c093813b1c49043e0548a0b20d604a40e58111141602a40878e9b0cc21eec5618abb04023b2c5de4201924e245c8f58aa6821f3a6c1ae8ced021e0f64330820115820fe45e342018cc21ef43cf878d0401072e09480a91416044474d86610f761ef438e8bc9179a072c52d83d9209645ea0e5c54111322ebc44d90d11782104c392835d021e22a45708e2505f23c942e0843b0882385419684bb09722f3c710849d1add04a60548a0b02223a6c33087bd0e621e3409481cb057241ac55983d90a8e1eec39287bd0e62284475d9245155e145c55642b9a29234a48b283c32095072e09480a91416044474d835d19da043c1ec82b903950fe62a38a10857319843de879f0f1a0ae42a38a1122e23f4a15cc6610f7a1e7c3c687bb0c460806672854317b5072e1ec86610f7a1e7c3c689d10a8e28448b88ad2825302a450581111d3619843e386f90f7a1cc438e812907b2412c5708aab0c2e05ce7d08a8c825342ac054410f86ba0802054ca0b022202a40b989d91d3619842dd810f0a8e070c1ef85bb142204a43d98e66825316ec815410f8386282473340a993b202a450581111d3604a474d86610f861eec3928efd0d4e0fe42bd851b1216418c0878978825319843e186a70252146c5359063021e301a094c98f20c627e4087c5c1057102a60878111141605cc0548fe8821f0444505810f02e602a474d86610f861b340e584130f7a1e7c3c68ce51a52315c022855d112e0c7c0e189a91cce10ec2208e631aea4734094813b1c15225e0888e9b0cc21ef43c68d290aba269428d8ad0815302a479c821f840e0d6474d86610f7a1e3466940a9843e3a6c33087c70df21eec3928efd0f7a1cc41fc857b0a36146405489408af73f9447b43f9a48a469a18fc54707f215ea10fce9b0cc21f1c37c87bd0e6223cc28d851901522dd20e5c547043d05ce0888e9b0cc21eec7a68173039625445e08f45176d072e08881731d3619843dd8f4d0e4a23f470c894523023d145c1417393ee146c602410f82223a6c33087bb0e4a260c0e5810f02e63dec4ef41738cc21eec39287bd0e6205cc8d341cb9d3619843dd81cb0c4626b4493851b15d1072e4fa8ad51382258a087c1111d3619843de878d0f761c944c188cd06b2081c719910f13be253c44b8bc719ca34a40228bbf021e0c7c17b81ca977f481c0d68bbea21f044474d86610f7a1e343dd87251306081c1ac910f19a734a41e18cd29c672eb44fa8e3312c5464628d8c029307260c5e6517197b633928a7c3c30b9d2eae1f2820b229d2aee2a387bd0e622aec8b28a1107ca2eaa8b2c927144145265368f9716ed44d67218616956719843dd87250f7a1cc44e88623124e3aec9228ab28c4723344be862315e10b8e10782e295872334561894f0c462eb24e8cad5124e302a3fac20b0406274207dcc5301f61fd2887c97d181649145c947c985220a6429987c8a157044474d90478cc21f1c37c87bd0e3a311c7fac9c515c1260e6078983248a2e627c3ce551c8707a48d54a118f76407c79246239caa188c7c34a0d841e46aa486c90d1f2e250a4f1c047015926b64d6892714211806300846491e727c44798dd287af278c0da8a0c842b082c72183d707d60852721c35919a5238e1fa8ed68abb39541e1855d11c523e62a08ff48fbf23e472187df17793e3e91585ee9e2318dc8c94e0d8b6e38326aac5d3208d20a61a9882885c70b8c102d1b70409)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12ee7708d9308363b3224eccc506410b5e44e82d70eee363a102c3d304090d966c98ee108323b5a1a6d1e50d0e0d4c1a683991e260d4c1b2434d86a61a1c414834c86cb091c190431597fa0c521a6d09706fa45a41d0432b8b8a3b9a18acc070a4e47f216bcf1b082a362215cc53104cb03141be42618116119a10bcf0b1dbd080e2968d3483973cc46a741b78ca23ff20cdc80b0fba34b2052cf490cc501368d58f5107ca175c88c8e3f009a004c10180a50176039489e8f3e82e71e343cf8d2920d2431a09cc63d24f103f63f683e3104e439c0eb8dcd103d02a69289253110d018607e80a900c2283403080fd0cce1ef438e91ab03d204e428b8aa120b62c0209cca9f021f416c57f406181fa01846af82c9223620442a187f11e2207a418e4061827203f403086670f7a1eec08781b702da04fc27c819b02e506de28b8fc923863c0a0cdc7310e3a066c5518a3b1606391c1a8915d04ba03dc3bf811b06ca0ae20cdca2f153d05ce58a8a2f153104e607e80610cce1ef43c6871d0f3e04e488d82170a861fc46948c57033607bc0fb83c310ba26ec27c901f0a32044c596850318ee281c34a90c70ec217e42258479036d04e609c86670f8e1be43de871d039605ca0cdc51b0272199c3e386f9033619040e584f9136d072e32084f9117e40fc59781e91831066e28b851b0272199c3e386f90f7a1c744dc817383960b5a09cc6670f7a1e7c3c68b13162a146c2a187f11a522f744d940fd81fa283409c8ae10c86198c3de871d0c2e07a48d580fd827228041648061027e04e418a826115c2395432186630f8e1be43de873102e6190c33187bd0e621eec39282f91eda395402089db1fde07bc41e8a4d06c20d3477991570d4a0cac0cd829d04ca1c44386854101fa236a228c36b1999098609c8bc104c2146c4f0426182722f24228889b04c1114609c831514b6101e7f78ae0862b311c09c840700c221842288ae105f2190c33187bd0e623db465c831488a313e432186630f763bf43f244078272190c8238139178204e42038bcf0c8619843de871d00c2140c8d68ba315c2126465d82bf1689101e09c91ad0fde407457042978112021414b43f98a8630f465f4139827213e403043f787ca3d4426691ab1abe435a1efc25918a50cb667f89a28273434c09c431f83d21fba09cc13913b10bf633087bd0e3a44d2171c5a5195d0ae63c186d0842b0afc3e542059e220c6a09cc139042a0f948d5820503d245d210ac3e5235608140f48e5520f904e632186610f7a1e7c38e878d042a2ef42a18d2919ca0f0c0f4883f0b9e04e210ac215160a38f210ac643124e330c65f81e90786145c41f8abc836306ac1eb414b815a110469b40fb8be61fb2030c0fb00c202a658c8b47243a2c1a030c061141a0bf2030c06101f606c405488df021f446c4c38fef042d018608782150296043c10380610152416407d81b10cbe0cb433387c70df2285c2ed8387057e42ec14c853309ea171488f414b8cce03ec0d880a9021e0cb4030814b03861ef43cf878d1c6e096482c85d5040e0b9414c911b142e13d46948c4f2282011c1e1844508a21802087c0a920b203ec0d881c30cce1ef43e187c70f1a1c7437c831f021e0b8c473832d2236285c2ed809b09ea34a41c38b69057e0ae414c80471ae90b8e0d880a920b203ec33387c30f7a1e3438e831f021e1f1c37c83df05c6176482c8a1709ea0e1c15f87c885c7199c3dd8efd0f861a9c13882e287bf03ec32f81b1038602a41968a1709ea1714733432da4c22c4a087c1c3021e239c2d588430fbe399a18fc1e9041633944de8aa31fee24ca171c85310aa097c58d41b181f606c4171904b0786199c7a78c5c83630c7c0d880fb0152130419683df09ea199c3e386f90f861a9c1fb8aa1243a2a5a1fbc3f707f228e482f8b0087f30fe4495903512050fe60da8d3f059e444a1fbcb571b362c221efc6670f7a1e7c5188af919c2461c58b432d8cce1f1c37c832d23e22a3c4998b4320ae28ea196d1f116290c7e8a282fd8152130407d91f118b906c65d580fb0362199c3e386f90f7a1c7467d82d796662a8a0d8c0a904e203ec429885503622c6c33387c30f761a9c77e825f997a3bfc4498d1f0bdd06c682c81b1162a199c42187c281f703ec18f82d70592097c18f80fb0c8619843e386f90f7a1cc438e80a915c20bf430b425f863e03ec32186610f7a1cc4196806105c6097c1a68e1902ae36ca196c31f01f6190c33087c70df21ef438e8ff4863f03ec5e08517176d0c5628d8b8c85fb0bf4758888f11be2e5217eca87122249a452642d791fa374a12fd04b07862e540958b9881f703ec46f80a8843f092c05641b18416239c82c810e82732afc7588a56821f0b942ea810f036103ee09c80fa8403146c4c44139a1a602a409c82011e7104e63218c470cc21ef4398878d20960f0c6948a5881f703ec05481390c8619843e386f90f7a1cc410f890d04be2e245828f5c84bf44541b08f5d1505087e32186610f7a1cc44938f9d144a3e5c55741398c8619843de87310402296207dc0a90c8619843e386f90f7a1c7407d8139043e080412f89ab123e06ac691425f8bb6130482c865f0c2e07a404d8e2f00f6070c3ef80ad1cce0e1c12f82bf0cae0b5c28f82908403190c10086608573105c20d8e5f1cc6101c259425f8362) (ReplayFast.packedGroup 6 0x211e570919f150e2934538924d147d210e0c48353821613320ccc19906a6381a0ccc199033a388a41ec0eb1ee5206e312867a9023426c8b347959ec61eec39287bd0e6218f41b5918b19ba34ac3bf427b80c228043ca83551ec61f0c2ed827b0b1e3d8c500879506aa176c3e182e922111ff61af90248ff33d8c3de878d19ca150c3e186a70f3e293c50d8cbd0b9607bc85285ee8fd33d8c3de87310f1a3fbc570854319ca04e48938aa48f2b04f43ca87f90ffa1f7a3cac7950fd21f7a3fecf630f7a1cc47f7851b15c247a455047f98ff2146c52547f99fde42d23f4cf630f7a1cc47f78ae123d226723efc7df0a2e14644c947df94ee146c4c8479593123fbc4cf477d8a4a27ba3bdc5ab0c011d163de87c70e3a1cc437c80a88e1b241466e890e8daf0bbc2d58de0821b357c08646d1827a1dea2ffc0410bfd197606d8f148c973da409d463b847a495a0b8c19102e118d626680531a99073e67981ce896f12dc46d460f818a0de22aed085249e09bc015874489d3006462544d9a25204da263c5a51bc10f060b3814d06790c6e0748298859346943d742c78636349c1fa84e8840f0ed40fe41d18d46405c0e841fd9e5621ca0dbc1b7166a192c5aa41b78c9a193c609413d827a13dc164413d83fa081c0db86771ed204f2103c1fd040e0b1c09e83010cb208c42ae8e29026246cc827837909b2111c06282bb07821652163c2c7098d07f6164813d0caa3ae47b486790cee46c466d81fc8b1f3b0428d85171405130e28b8a8285930b24263420f8476163c03d420d816a01ea0fec3011ed231bc33981fd041e083426144c7898e3f5a01bc03723c118366d78de48b1f1a6419f42bd857a18322b2d02310360892263c207027a326c4ec8eaf234d130e261801322fa3d1c42144af8c8218fc605449d8bde3df462a43c18b6221aa1adc5ef06b3124c0b94321a01a23fa18ec90b0a3623a218bd1c11b450c1684f8bb0860746e42f842afa10a131a144c0c5046d07966cf81431a01076e2ed883682bf012c266413d827a140c0af4155999245b4307413d82be1414182815f027a081c1ad8155063a0d648058d5f09f204fc1bb8061161620443ca80f302a614b45ff8e011cd636d46e7415586ee1f7c4cc413d840e0c1418b815f0c6a357c27c835b0ce6079432e813d098626640ed413d827a483c0aa41e5860a19e40af81e51abe13e418b820706ee0d641ad86730cee16ac3688061161620442618999063a445c2ee858f04aa0abc144870883cb450c2b2415f8c760f6418b863b093a081c182837706b619dc33c8d5f064216fc7b386530e1a12bc0e1883d03ca0c0c144879502be0f041bb81c301e6380c6e88db51cd90f060e1925b2216486466a87fd06ca114c6c3415f82be349c274877d0636442c6b241db8c720c740ed85588643081c18283170c6a18ec1f38d5f078612741bb835b0cee19e40e183c10e1a079418187e903d21b5c28483210ce6496c42990eb08a6476c63343c18c760f9c6af83c10302092405a87e906390f061038305093a0c5c31a863b07862d8c1ad81c307ce357c1bb86730cee19e40f287e9063a14240f4824707820c863fc83211fad0f0692d885321d63a1c1e04635841e211c31a831c86070c74181812890a7496c88592191b0d210e411831c907b18449178e0e8c770c5c31d882b9ece200631484cc8c77081c31d83048fbf01840438085016a2c2c41581c519a91e4e025807a8e1b012c1758f1f00f51276182820706b619dc0db849c8c770184585837706b620442b243178c760f6418b463b862e1404103830506b2159403080bd017e1c322b2c4c309990c5e103830506b619cc33b8679107a07a40fe820f041a0c5c66d8793036e0ddc6af80130a3a15641e186390dae141431d81c30fbe1594683878a8f270c14103835b09391b5e6938b0509d2200464884f70a0a1e4c18d81c30de21b5c1fa841f0276377a420c67908da11ac0758850907b0c1418e867919b62662414d0671a9d2096729846a8e1b179c386437b818a0dea386c08906ee239442088891616325a295d0e10a551ade26786b6860b0c14386904b0609207e05c80bb0bd120065828b0b064318f4660431b961e0dac57e8b5a855f165c15782548253095c0948252860b081c1bb832106360c144008505161620446af91fe9023483c66b4801840e01823fcc6f106ee070c3efc7df1cb50c86190831a893b01847eb43218642081c6ae918d086e07961bb81e48643081c19080b5236612740f2c13d017e070c29787f91b3a376442b81e510fd1fe640085170ff11df63be86f086430c841068d5f22e5202e06290e88ffb070c65088f11cd50d4e0d08e4e840f4484103820506a60c6c4128637231a13323f2c5c31e191f2e1348eee8f932ffc771478384ba328a3becd931cce051471247778a2e30aa3b0c7ad02cd14f624c853c869b19c41d9846c840b0d3427b82048eab021404580b5017e3be2102c82906a6344c1028fb68e2302d40e044df89be1662386d1b70409180e3128602869b0b241a646d18efa404c30746018c021d5232bc6571afd188e2d385bf0c450d36414834d0a111a962c982d68caf3a3420c8e908c473c340ea460199e23c3a069c0cb01a636c22f9cec31c460c9c749457b85460a9c756455d8cb20cfa299c0350066366228fcfe30731)) (q (ReplayFast.packedGroup 6 0xd960518677031a448c1c4433b846214240298d5f04a6195411483d10676082442f851d079d0cee118840d06ca070c1148e6704ae4284938833b0a3a132c92f433b881a0d9429681c3099a223c22f80f3067637fc0a38d9287a3070c2968e671bc636446fd814712a9014e11e824304520f4442b805287a308c46af85090caa08a41f042178a5a070c6a38f81042e2b6c4ae89471fb5085e10b8d90862b0c541e843e993ae39d21e8c3e9008e142432a866d0cea08a41e8801308da01cc41243d1846214246af83e90caa08a402583d08677257419d43e98a12195433686751abe094c11483e90d5a014471f43e98caa08c4116822904ae0bd4071805307c30f9c1e8c4cb079e00c219dcdfb1b9236d47324315862a094c118833b08c90f3e1848f4a87130de48fa4315845208c42e286551abe156431c8e2f0fb9094e00082530b760f4467e82a584d23b9a04bd10d012d094e129800084c70b84562405380a6004a129d2230a110006248800100ee08e4114810d1dd908e621b8012800312440008659046221942d887e905c2094c1f08218800308e40008491021a0b841318357062a21ec1c685a284c70b841bf826307120e3415285310bcd0a9643d825284c70b8419e813710f61334015805104a508e6000849106fe08e41c4838d1a8a0c542f3423980020b840ee823904820bbc24887e50826098c23782a4862b0624085916e854b0afc296832f1d8a364c7718ea91d0237f40d1831501020a9402091cd0bc50006248800104aa21ec086c629103100063848491021a35141e783570312042c43d8431099a10942968000879f0dfc2f3432f84d214b45ff8ee4821b1c241c58337065e08a41b98491021a0fa43fc851d002618e41e7855887d308a422183e904ad110e114887310f5043679881c10e8241dc077810d0c76095c22184cb079e07f2086c10d04ae0144221410d9a8a08f48fc8fa70a3a0432384c491240604dc083916e8bd33a3423d8e928b470cf412985318ebe04da19dc33b1139124628486551ff61a1c3848373092221ac2989241018e227432a834306121fa444745319d723fec13488a90caa1c247fd889d1f4e3c341bf8531071a092c2d14531892217a429846df830213322f4cccb1e1a3cd47fd8eb904d23e9c2968ee51076131a298c8e50499124638483730caa1fa475c8ffb0d0e0cbc2989241018e09a41ab8cb306be14b443986391d56124424988891dc914c63848f0d048635141bf85311e62179e7d385a38a5a3a944ae8d911cca393c3ab8dfa8a633fec3848f0d048635141b98eb90bd214c42d18ee51d4a25722d1ceb90e1219547fd87e91f4e226a2cfc5a10cd9131e8e385230ef9085610a84c688cb498c42344398cb6227a1a0cbe307ea30ca0b5c16b22da4324232421184220d02202ccfd08090f4632c83d10b4608c42a78671231110162cf8438842316dc74c8211080910e62db82ef0d121a0c77584830bd6350c87c822d05ba0f048624405846210143ee913f21850d062db82ef0d1210e43418eeb09064364108865b21861f7409990f90681167e32c8fb10b3e08c480c44c79ec61f1436f87cf0ffa14f216dc5a50a9e4084118912b091a131c16d85e6898f08c42a786590b4a408492490f32256123426390c3076215bc8a8920480eb01d465245678ace3ee2474c6550b4219b433a8d411eb619bc2a782311aa643cc1d890c2830f061c26648e58caa13dc3f4886b09d3014426643e984321ab427443d587aa0fa43ee455d8fb64172253cd1523da34ea16cc355014613ec3f6827f031e0b647dd855c8747129c1d184668f2336646d782791bd913862708790919b08c42d7833d21be35e42758136918317048af48a99a7213ea44fc3092271227600a8f47026d226e6af826906e63cc46a787411a7244f4233889b07ce132c3ee810c913747747a380148e1313dc44d86871e1a3ae43f2870902ce090444b4709a2d23cc46a782630e821c241cc489b8d0e0d5c78691f3112d226633a8679074104962e08124912f437c821488f9abe38bc7964873898a132c4394889992648c418a48738026027c625436f86da0dbc7c8486b8caa206631986371c690f86118865900320f8445090fa88d7149440c43cd8b260f3423548658b6246ea430c2f51e2e465a42ec089010a0a5242bc0a10025208e42f88c11045027604e84e890ab43fc842833e90a7092c12487ec908f0de48fb48438112499a3fcc09d041201dc8fc47e980560c1c11490fa8f470a44842824c8f2b430485646a58e622042256c09f09591a3e352846488fb41e48bc444580c20b9e09e82e6875b1a242e983d91f450d6633f8da106b21f4a187c0a306ae1a2417487a31f5a099a173c6670f7a0eb417383c30f1a34a413d830f0bb6028c1ab863d031a055c34783930fda07a466042e784f60c3c33387bd0f3e1c742ed8bfb104e450c222847d05ce0f8c3f6825903d2313c8bb8ae0875b09ec395830f84f60d5c42181bd037e0c3c2e986890f463c2471784cd07b2214a187c7950cce1eec77e87bd06fe3ecc26684b50c7a1e341d688470a863394858830f15b604721d6c8470fd21fe467483ad143120f641e807a9087210c3cac66707861ef43c68d2915c2467c5268795147d214e03d80ac90873ecc13d83570cce1ef43dd878d1dfa211c69483c31085) (ReplayFast.packedGroup 6 0x3b601e90911d2637ac00880e91d16010c720816f19f233140238e731b72033437d8e8f1d2a092c74287431d1204d409b84e123b63a5a074c181086e012c458824521890396008803d00f5038e08284eb23b903867478083032903266bf81431bd5013e0a08dea806f11c47474011806e004201ec4411d2900de7e88e96803f133c8ea401180223a4c05c80bb01ca3a4429c8e590e8236e40768e85007a02e405d80e51d2214e472c87411b72039c6bf801f08fa1af2008ce93108e3a340088db9006e396407382d4806f01f402e80e51d2211d400f80c9006e3a5c0728e9108ea013c6bf80e91d0a0a7474185890ed6409c349923d1ce5013e0728e9108ea007c06491e3003e40f443240378f6a44ea008c8471d1a3a4c2c08e9701be35fc0728e911d26007c01b80111d1500de23a91d880233a3c04180e11cb2065c0718e8501be35fc02e80e51d22007c01b8e83053a00443d0865c806f013c74780e301be35fc0728e9107fa00dc142877103ad00de6bf80371ce50ff60728e9108ea007c06486af0d721a6c36283fd094a1e862bc85ed103d16063d086b90d8a007c0728e9108ea16023d0c0df1afe03943d08e90908f211c74947a188b21e8242bd03d22f1211e0728e9108ea16243b6876b207a409c00f88471b7245e46bf80e710ae3962423c0df1afe3a5474b80e51d22472c3d0c0391d15162600f80e51d221606064849e85ab35fc01980e51d2211d400f8778807b09c413c82751ce63164741401f9d2a00f420980e51d2202ec74b83d10b1213ac2718847190e384c74980e901be039c00f80591d0a36e472c85810d761ed414e82d51d0500f60728e910cae3a3420a8e8b1d2a00f474b46c39c82384c0a8921a807b00f47e88e928ccb17b479045e582a2384a01ec0e91d0a037c6dc80e51d22039c72c85810d861b1423980c90a72065c25185ed0079160634982491ce500f606f8db900fa039c72c80e91d0a0394748847300ba032405d80b919f20924739803d0d2609e435d80ab032a0a747448e830bca1994265858081cb03940758db91afe1e843d780ef1cb203946dc919d1bd51e8607580ef0f41219630d8fc490af1d646f548479afe3a4432b841b0f723a2a3d0ce591afe186e0a38dea894f150c05187a10926129a1a5c25d0696328c375861b0fb619fa411c1bd00f5206645288928ee719342a1836b1f5e3d8433f8da10f1a1f543eb855f0e1e1a9c7c7877290273fec237851c8bc7063412c8dc089af178c29d84d686c30d843af480d8fa60694352461d8a8621a430e8ca28ffb1fb491e83e28ff30d9c3af47cf8c920dac5f541b18362254a1a2c7dd06891e464738e0d0a39087e10f82988efb24ec89d475f81460d743af477786ce028c3afc75f0e7a1cc46dd91668ebf3e1483881a5057e220c3f6815710250c0e33f87d70d4e21a484a83031b4116d62da8fbc880b1ddc61d42118422101239bc647200d1c2609e8ae08df70e9c65a90a301211ba624080c68c1b2afc57682c5144907960f287910c191ab601887dd21950b7e16f81bf018d165624e8ae085b307a491242738d5a27b416c8bf304e62e94102859504e62e941028acd05b22fcc7b187bd0e3a46ac0f486e884e70b645f98f630f7a1c7409e8acd04e61ba682d8b7084e70dfc16c8bf31ec61f1c37c86ad13da07a45b8927520e20964139827f14cd1ab628c8bde89e713cc63445a386be1c0a16cc2d90a0a256a2cfc6510b3d0b662d182d916e10ca6324832921c63d7a16ccbe905f60b6427b8b2709221a061b588a285b30b6453382fb17d218ec5d2922317da42045f842d997d20b6493d86870d010b6664182fb17d204fc16c8681974a18ee0da85bb0bcf13dc24842d997da2fc468b81e905b116ee446839c8b4704f4566459597da2b347f78a670b2a07a46738b708b2b028c2ed865f04fe096463192748a630dac651451d84d234e2248cbd30a2e2f521b7c11d0bde3bfc1b78cbc891b07cc82d87210d92324223dc5bf18ca054c0ea446f8b7e1802032d19f00c91196282805288872a6c0f98a32841b005c10644318df21ba437580a887af44c455c43bf8a6601aa1d9c5250d010de614f8f9a83630f5c0d681b11785058e222865902c508d660c88ba82c711142ad81630c6613341e1855b088a058c29f8c7c82c7174c2d583bf046208d40b1912b0b2a0f641f383d3091a44cc43784f9086220341bc83b2886304f42e980b52202338c03d90a104a10efe3448d371e0d058e2d58231099a18bc31b886f015e0efc0b143e19b1a36442898d7283af075c09e821886670f3c85b833287a3162466443cf88e21cda1c4c6fb06650d967e1869b09aa11ec8e285288687207c0e3433b92620da44a54315a35e063a15dd0e11a9d08b6207840d0176475a10bd1c9081906ce02b805d1b15014e02985090366233490986750b5e19543f4886b04a6133445988e5104600b483a8255218a011c17580bb209906ce0d9805304a6142443584cd009601ec34c88968367094c02985090366195410b835d115e0d0c8919030842f23941269075112d06ce12980530a1221ac10b86550fd23ae42968d5f1c5e00c486f869906f2031415d84b30365085e20780c506f2225a0d9c2171bc63b92029c0531d721422029c3150a12195411682530bb6014c336867706ca0cec11f823b0365))) (q (q (ReplayFast.packedGroup 6 0x3242c9406f800a003c745806f1afe1ca481e80d700ae02340658e1300f2390403f80e3033a0242071c47301160044802829b018e122474b40cb811a032c002800f1d1601bc6bf87290d5e3f0c2948090819737ac07980f503ad02360078e8b000a01f435787291afe01be0a9806e80fb133c0078e8b0d363f0c8ea8e8d09c600cc749406f807200f46dc4039801e3ecc01c406b9a3a04b201cc08d001e37ac00880391c8205d400f802300d6104c2c98d1c80d70044007808d1bd600e47208175003e008c6bf8e8b008601aa011cf2702a610f400c85090046070201cc07d1bd6001403c8e1301ea3ffc74981a100721fcc14d91d11d1a17a426a8ca90196033c02ccd7f1d0a092c74a403980f2384c7ff8e93034237ac07a805900fa003c7458043000a004474880d1007211d474684850b26219c209842f05363efc0374039882a11cc29484d50dc642343ce400f9bd6001422c8db9001e00e474684531d22007c068817702ea3964720858b1afe195c1df86af00f2384c1b280919ffe3a4a03cc10323b900ee24583b92279007e01d801f04923a5200fcdeb012203d470980f71c82007c01d80e301d201e471c40e982a222ca071c03b1bd6024407a8e13003e00440a88180807735fc6f58e9101a200ec002878081233a440688deb00760014658401f9d2237ac01d80051d161d743b28d7f0d7e400c36a811b1bd603d407b8e131c8205443918aeb003e3a32035c005025900e62128592806737ac00284cf09d6158c709400f801e10d474a400f899e37ac002800f0122463c2758e931c26068488286db0b1a409c35a8fc51afe162c071400f84c2003c08f8d7e801f03a4019800f1cb100ce6f581770065003e2678e8d01d203440028deb007601ac23986af0d360fec00782d51c26053c01c42d5800a1dd42c6808b1bd600448cc85291d123a4c0c6c62b1d2d047e22c8db901d23a3423984cf0022012c03d8deb000a162c0a88e591c261d640c9811f0d7503a624984cf1bd6004432b84590b1603a46dc8e5902a21d6470986bf1fb21d32048c413231e104c2c980111d260634048804b1b6d06362098593099e121422984591d2236e40688475031a13ac709418d80fa37ac002801101ea0684654829b10cd038e3ac8e58812335fc2098593099e37ac01a80051c82114c22c8e91031a36e40688e1302ea038c04841719bd605dc01d80051c2603d43a88170856b1a142d58d0a82e337ac35f8758819b37ac229845505623a2c6dc86bf0d82409c03e80cd1fb21acc0b88e41056a1c8c2e38e13099e1d320b8cdeb000a03dc6c0851702e10ad66f582b51e46133c273874d1c250ad6746805d00223a4c2f4819721120a6c42842b19bd611543ac8db8853b133c26a828515d6384a070cdeb000a1bbc1c08db90376116407086f4850b13542f241a782da069a13ac72921820f3a130c4531d2100de22c8037093d06362758656825b3f14065874880df35fc002806e823f1a6c7e183fb001e04b2019c0db000a00cc3d8410581b600143ca40e3988a4352027cd7f000a1d6a003c0050a5a25747494005809e396409f80110382013c72c80051d22038c6bf8deb0286384c7f6835701c635fc6f581431c26001c7ca818c81cb04f4129813a81c7001c0028e91009e396409f801105d610f4793801903823edc011c82b05760d5c6254007800a3a440278e590046027c0038f271afd001e0028e9108aa3a3c230804f1cb2008c0bf8e411bd603dc0b68cf90286384c7f6811f020a0e441c98e931d123a1423c8513054203540034005800a008e0278e59027e00440e0400580463a3423980050926013c72c813f002233e40bf8deb1c82038c6bf8657028600d470981c7023e039474583a504c1043608684cc84c300d40c286b7010a04fc09d864b04a5047e0ce8e93020b139c29640e59afe01fc67c846307220e4c7448e8505424732071c005027e00f601e804680db0174008818104923a2c73983a5008647543a786a11f3e1a441e581ef023d008e002813f004610bc02340239bd635fc0118e8b027e050c70984eb00da03262168e9480db2bac720841b0b261e6c2488e8f09163a4c28985250665008e0278e59027e33e46f581431c2613ac07184250276043486485831d2900160028e130192008c0368e8a800b008c745806d1afe00142498657009e39646dc813f007101b6027858b1cb100e60088038800b01b46f58db9027e2bac7208175026e03cc0118e8b084a13c42c98e93000a3a3a036ce951b72008c7458493009e396409f8011030235fc2758657007300cc03686b1204e03441cb8090804704fc00880230826105420d8e8d1afe3a5403d801d05623a5a011cdb90786124c01180e504c235fc01f804f1cb2041401c87790d62409c28d876481cb008c6bf8e851b72215c35f86bd0d2609c413a8e731d2e0ad474140239b72039400e80491ce6008c74a41d7a3ba384a011c03f0882092c74286930d7e1d2c74b82b100463a32072c13f01c9041623a8e97091e3a4a027c105009e384a082c61b1afe04fc0828e9503ae3a4400881811d162bac2678723088209241258e8d008e39cc7428db904f226c20ebce95020a021c30d8d7f027e004421f8249008e092c7398deb1b723a140bb87431d12113474b41058c3635fc09f80ed81da041c00880e90999) (ReplayFast.packedGroup 6 0x248c0198079123d00d600189230a022494019806f123d000e01a80910a02025448c891f00fa104c68c809115c2025448f8037191618bc2968e2f000632940239102812b16cc7de4091924a4514019891e811b085c0e187b31cbd01f601984f7124900ce32f80330cbe1114046892115c2150c03e89230fe207a436b407d80fa24041aa8ae10bb60aa2019c033124902364928033124a3dc43e186a70f7a1e7c57085430c7e3c140f4837f0fd61f9c04682710b9609641cf892306de2452046c925120201f67b187bd0f3e2b84656891480f3199c3e186a70bae461c1f28595124101be80889210c7e19843e186a707b6175c2ca406d840a2b82035c0bd017e17aa02cca5106ce297202ac5db094d013e5708ce1155d010e09e8aa4807b126479e403b95da145c5714037806a19cc33b80368073097430e403786ae452c48b8901122a09741b3861c806b49ac4754033922e3abc48a402386ba028c2f1827e803f18fc052857c803b00bc00e8218802307a42b8400f8a8e001a004c4272191001e12e82ff0a61001600280c9000d00160078d7f000e004400f8e8b000a106c74a8e9108fe0234259400580463a4c0048deb001e35fc01a8007000a164401940238012138c0034009800e002420483bb003e1332004c01f1d16003c6bf800700123a3c002847f09163a44749841b0e5209d424886af0a420e2200fc0071d2a472c74b400f803e001c0078e59001210bc0a9858b008e119a00fc007001e3964008842b02a6162c0238fb30045001e003800f00763962003c0070072003c72c816d003e36e40c2817f0826195c7e68ca4800f3a4400380d701ba0162003c00f1cb200dc0028deb00123a3c0038e8d201e423435c90f51afe053401c816d003e36e40bf8e4101ee3a44041806d1d2900e60078e59006e00440a781c0800f133c0078e59006e053c0034037801e396400880370072133c0a981c102da00f40078e590b1600446dc8023003d00e674680091d1e384c02180390db631cc2fc900f006e3a541248e73009e1444720404f80ba002474780831bd603d41d580410d22003c72c84130022013c0e28deb00823e7c813800f1cb200140b6817f023236e40f58094809f3de47d38019104500e67468e131bd603d4002852921aa46647498e411d12004401c40439bd603d400280110ea6163429490d523323a4c7208e890073021c0c640379c263a340048e8f1bd600146bf80350072010c01b900e8087003c72c865700773a548e78e968073384c74684cf09aa3a4c8368e96806f1d4c846858d0d72029c882400f80863a2c01b804f1c26003c01c80551d2d00e601b803900fa36e4746803b0cae0544023403b80123a3c1d5903d200600e474880db1bd60014455803b21ea35fa02ac3b109d6404a007c039001e3a4429c80db032e37ac00286f7037205b40b78d511c81013e01c800f1d2214e406d81971bd6001474b804f1fb21bdc02a404f9bd603d40218e8b006e003c002874d0a52133c7d28e8c808700dc01c807d1b72003c748853901b600247478479032e020c6f5800504ea35fc0238043082a3a5474681511c2603d474b83d1099e00cc65486e305361b143328a9c80870f0c06d849f0ede1acc0d381b8806f003c01c8e910a72036c0048e8f08f237ac20980371d16010c1d38182806f104c01c807d1b72003c748853901b610dc027876d006d00e66f580391d16010c00780091d1e00140378e4101ee05bc289806b023501be01c835280d73f04684403b801e0a7426a828500f100e6037858700723e5472040399afe37ac0048e8f1af6003e74980091d1e003c746805d08ee00e401d8e9100fa195c20a8db900d63a2c74a824b04923a1473980911d12166c74b409181b60024747808301c2126439681950e2500ee7498481007600442598e95011b17dc74b403980723a4a03ecdeb02ee007a037c45f02e236e2035c19103261b0a01cc52d001e3a340048e8f007237aa01dc00f1d1a00247478deb082614b401cc4cf09ce403c0488e12801f0324271848b08120eec30584cc801337ac01c8e59001236e40bb801f001e10a401d918f1d25003e0048db9007239646f58177003e003c7458043000a03340358d7e807700e472c80091b7237ac0bb801f23a200cc36d90270561002601c8e5900763a4c0cb84551d2200e472c803b1d2614e423a808d01b6116c0078e8b000a33e4065816d03760dfc004807d0d5e1da4394849f094635fc20985ed2016011c82c84ff0865002622a8e910072396401d8e930a7211d40048e8d01b601bc2c9849f085e04146bf403b801200ec74640cb8072396406d80051d26023429c81b88013038c06584551d22003c745841508e600e472c80db0116001400880c705363ffc26784e71c26064c00440e388aa3a440078e8b082a11cc01c8e5901b637ac0028e93011a065c29c81b9093e05bc3b681051c82400c6bf829d23a9032e22a8e91001e3a2c20a84730072396406d8deb000a121c749808d032e14e40dc849f02da05bc3b48e4106ca354470940919e5e1d32046c00f1d16001437b86f5207a01f43948d7f011a3a342178592811b1bd403e806f000a003c74586f7207a1ca46bf90031d2600e472c91d5053a0a141b2807981da384a037c00f1d16104c20a85931d1900e601c8db908aa3a44046806f1d1a)) (q (ReplayFast.packedGroup 6 0x176c46f8d5f0fba336c8da885c84eb13047174263808e0c6c03d426185ca1a2a044c0850112021c1a48d0f1059096e05c9092839f073c758423380b642ba107c0b9017612c41798b6683af049c4aa41c58b7230020ddc40d081e00bc14441b9827a2b520afc0e702be01ea0dbc13d0075069e3f482188343221c074419d827a03ca0cbd05b01d106566728ae080df467c39e87a91de900f60ca80e8806731fc3cf803d0f1a18f401983f9007a3d8c3dd8c7f0f1a150c2af83c3027a18f400188d100dd00ce63f878d007a33940f485430abe0f0c7b187bb00660c7431e890511a220fc001403d8a2e25a432f803c8067145c01a8271006604720cac517127d00ce2918909127e3d8c3de87c30f761cc43538efd23d22064497859d228a25a48cf8032832304f427b850100a506364098e2a830b04ac66641058a9e04120bcd21f0a1e1dca07cc3691b7a0be432487d30fb61c743cf90b10df23d4c2e483af01f20e140bc825a807b0f9401e8fb6830706d42dd410982120c2a04ec35d013903062db80c082ff155c119417d9d3606da0b9c049041d05c64518621216505be337879081c70bb40a9807181c616e4282927b0cea3ed491191451ad213dc248827304da05bc0748b59148a24f47aa82c5242201c20b7c17102de2984529863b120d05c65f389590c762e8a0b7c25d1d51059682d88db03d214fc63440e397c201348a280e3228a09cc7b187c30f761a9c77e9187023a17bc29a8be501b6436c5cf40e384c6461c7b187c30d4e1ef43cf8273023a17bc29a80e317ca2f9c6708a6082a70bb47de85b70b7209cc5948f63023a1f0c35385ef0a6a2c820a6cd3500a503ce0a48aef011a032c5768689009e3834573877b01e5052604680cb15da11bc02740cb95c2013c0a6804f11ce2ba4065808d009e39e4911825918a62bba065c08d009e052457380cb15de239c73c83df15d1032e02781490195053e1708e79041645aa0a4caa102922b44327804f0bb603a41b58358829302341738148811b2b840968aed009e023457488e7029b2b9c02a8fca829313dc577412d825a2bbc0468ae91f96013c3fa816315cd04b604682b515d102360468aef1ec61eec77e812c81973524573408d8af22afc02780cb15ce140456487f509ee2b441fa808c819714040658aed159204ac096d0bf199904ae2a087d30faa1f5c3c6870f0d4e0ffc3c384150bdd032e28085bf09ee2b2456883f50af2032a046c5050119047e32690828197032c282891c820b19442d090190ae5013e0278aa1023e2b9c5128ae10f9e03a2027c04f15de0414095811f054a170c13484f715de34e442684648257013c5778501009e2bbc08f8505242619bc42680d6823f013c577884d023e04ac4748aa0825704140278aef023e3fec3068ee9157d047e0278aef0b720a94082c10515d2013c15a8aee820b03a4570804f15de289475c800f1541013e0828ae90c7e289433187bd0f3e013a08cc0f3020b461c57381191f9503ee1b5834a81e72ba47b187bd0f861a9c3cf8fcf1e6607a432f80f30786041405180fb07ba2bb208ccf630f7a1e7c7048105944a03a4081ccad15c103ce0958aee81db19dc43040e981c62e4428080da81c73d8c3dd8efd01b613d45ba901b16f9036e01b9187006e2e2c06d9145171d036e06d8b91006e18fc33087c30d4e175c1f2849d1719036e01b80c98b723ef201bcb89006e2e4409e80db12822abc06489cd0a322df2064c0e316be3fbc3338a4b0f7a1f1c3c686f9117e07a406440e3837a1cac07440db827a2e2401b8b9116d62abc06d8b5f1fde199c52587bd0f8e1e3437c8c19140e07a40fb81ef117e199c3e386f90f8a1aa43de871d0de621e443e89cd24ba0454089920b070e052434a819f0a321afc376869302ca05f206dc0db027a2e2401b8b91155e038c074cfef1495038e01b841d1721036e01b8b91027e04f45c48445155e3fbc52585db05c230640f48d6718c608c4023912c806f04f45578b89006e14144a080db149607cc7fd8b8b19020bdc86e80e18caa159206dc3550bb61a1c09f80db03d2318c646809b0146070206dcb7d01921e2c77e873701b503266728b8c806f141409e80c9006e21fc909866f01ad00de5c4813d155e2d7c5b580c91d722e3c5c58065149600dc06dc4f716e900de2ed88f9006e1e6424981731719035e27b80528193141427b80c8819b0ffc3c687a90f163bf466684d3199e3e341b885f0819303244a040cb827e3b5c11690c922da12ea064c52d16ea2c04093813f16ea2df4293813b1c45029e1b38bd0814b140c01e8501012325c44bd407d8bae3e4a01ec503012200f403e851712dd02462da80910a063bdc1d68503012213d44b0807d0cce1eec77e894d073a250a048c07d0a06024425583d90cce1ef42818163104e01e48cf870c8123145c01a407d8a0600f44bc809112e6453403e89748123140c27a895f0c8219843de8977007a25e42e984ab02e501f64bb84f512be190433087bd0f3e00f44bc8f6b1a4900f6281803d09ea257c77d87bb1dfa19043ff87fb08263ea44498cbd0cfe11d415080dd0ef901e609e800280df146c477403d8c7a19843dd8efd0f861a9c40c40358a3623d2019cc9b0007000c491803512322474019891b1a32191c01e403389ee00ca01bc8f90d8e17ba019c9250006) (q (ReplayFast.packedGroup 6 0x1ac367419980d61a720c7c06b2071060603584bc826b02ec636834c80e701cc3bf41258a46149c596412394aa41bc53b41199fce2b7a087c1f319ea185a077c0ef035a06ac5d840ef929206bc4b340e78a3627ba06acae314fe3fbc61140cf8c2e043a066ceb721423b82063cd0d112a09dc73b40778a1201dc11c40c18c921e92058c06b0199025e3bb803c8113369c01e4083901a0c4a040c67908c6063a035c0810cce01aa040c13d0f7a020457087bd0e621a5c44240818f3e173203fc1b5016101ce375855c80d701ac09e8517109201fc04088750d2e323c39981e90da646ac4678c57119101ae46e813d118a13dc45a807f0106052407486970e6a1b7428a40518a0a094a00ec13d00a200747b187bd0f3e3fbc5708cad133d014602882e71fde326c08c8f630f7a1e7c28b8103155901460288fef027a41f40464051827a3fbc0798517243a2ab2010c13d1fde03ca00ecfef0a36067200dc01b00d6007409f81230042006c02885c100e61c442db85ab015a13248b484c10cb63cc40e0874101de174c7178d5f08d20e441a282810d5901ce09f8508803b04fc039805122d23cc40918021003602b42d585c10b6e0bbc1bf85ed0a12130404483550716133413583190f7206cc00e824d046e00ac01781c909da077c0b4806303ca13940cc913d1ac6030415082cd0e2a1c4c80a9027012e360c39c8d72812f035435e8cd11b89007609f8f31098213343dc916904d602b411e801d09d215a4002802b0392076426e816921d6066489e8da90bd6018c2bd8097018337c470b81431b09025e0d98097019e03546b5409785a61c5c38990490dfa08847164089815a456a039c01b00d702b434484fc80a3006c01085ab0b6e0bbc3448c8d02ce02b409f8ea500a20cd41988339049a227400e84c103f9014609a802b0032351424d401b8042170409182ef027e006c02881671f6e1eb40c040518042170409f812301ce06047db401b8b82011c10685ab05de0144025801b018a0e8a00dc2490b82011c1ee82ef0b56014400d826d00e60834121806b01120dcc0634089857a0cf2035c2ef0b8216ac028804b008e17dc2fa846c80a30834145807b0176039c0b390f90c29008630f813f00a20224060860100d61b5c02480210bba177c04b40c181820bac7d84097809208c432c801d0432069c3ee8557068a3b740638c6d09de18e2010d02100420862035c05101120bbc344813f012e1844309920500d643c421590a6812f014417780890d1204fc2ef806b0c3203ac04b8cfd2189025e044813f0c02025c177837f047610f402381a081130144177868904aa46ec117861f00d631e430c80891006059a044cd4510b63a92035c37d2409014630082ef03b6095c0ea82550452014400b806b0d060862028c2ef03b609540ea82dd01120cd419b813f00a202b412b86010d12094c09286830c22184c00e889901de1ba43e89242824b076c0ea82ef05ba1a242f584832075022630082ef1e32059c0448fdd0fee3eaa028c689041e075416e860105de014463c806b0249014612a822905ba095c2e8821900a2005c06388c1095242a20edccfd05de04fc0ed8cc5017202ec0758b6683b704fc0238601012e0bbc1bf81a19d6e372c75482cb0e2a409c3498e8082470bbc09f8eb90b4e3d9c2df846f0ca607540d0813b03b6325409f8047012e048c6878a6e8247124409f813b008e08b404b81dd148e0dac0918ed9220e3afa091c8330bda0fcc75b8dcb1d5238940918b6483bb011c68741db808e08b404b81dd03b6343c51a41dd808e343c51e41db808e025c68788e3146506862d38eb90b7e075430f82ef0d12083c21e86190b7a48141328814812f077404b40c3834203ca042d059010a030a0dfc0a3104a209a042cd5f0109066e2c5807b01be063a042c19b05c2066c39584c11c5e028c2ed8087001a41641f18085189a00c413384f520b2028c2ed808507c606fc1378dcd018a12cc873419b89f241642ed80a30e560c54892876307c504ce2c59200810b423c14c400d89ea13e40068133010a196c260819b03b6078c3378c8d234602b20edc1db033613e40068133010a196c26081731a5a3cac1038eab17f5076e0cd84f9001a04cc042865b0982076c0f081e3840e13320f0c65b02e705cc05641db833613e40ed866f191a332c05641db801a04cc042865b0982081c7d9419b801a08241188439033641642ed808510b2440442e860519b5066e00684f909823dbc0cd81db005200b405682490476201a0edc1db0176331405641db8c5a196c87e852f24860cd405682490b31066e00680850cb613ac87680ac801b13e427a800c82df0b84126400d89821334006816f046222ca006d0590982066c33884cd043e076c22c904f0019076e33882e113c60a620cdc5db02de416414b80851a5a161432d84c11f6638bc21c845682df4164042813309ee05bc2e285d505ca0a4414c8047015a196c2608d2d03c615641da84cc82df04cc27b80850cb6416426085db1abe05bc6968f010ab2078c0f0829104c20e3c8f3416fa0b213043388403099a012c1314133898204cc1f584cc826702140b78d2d0aa241642ec820b052e066c0998c7b08723bc40ed824122b1076e105855321fe40ca042cfb304ea0c1c18481db010a2c720edc30704ea0c0482c84f503b6) (ReplayFast.packedGroup 6 0xda032c065010603861b584510faa1c1401b84f70922355c04d408380a2291403280510105026e2828954810731ac041827310da011404d87f505d9026e1ae82f9190202c40f483c3013606fa041c0370a0a11bc4aa8b59242242e2032c03700ca09cc2aa805100ca09cc04180370c8a3ae4282846f12aa2c346938313199a05840d287d3136a0d7435240838b5a00da032c05114be17b42bc804500ca020c1ae851d0cf5020e4f28bd880cb00dc343806518ee00342488c6b13aa1914041831313ce14ec7f84065806e1a1c33b87f505da01545d1877716dd015e2a08ccd076e41fc91887d50fae03640d5853b0e1e1c1c3c386c5233501460288057006e038c8e981f305ee0bec0708afa80a304f403282730c8a00dc55480c109ee1244028906501e501463e9879f19c20142060c2c51ab101d6064803680cb015c01b813d1d722a6c03282fb15f5019601b8eb9027a14144aa801b161a09c404a82ed08862a6c188871b1dfa13dc2488b2121ee417202bc05705da150409e8645006e41ec42281db155213dc666902305fe030424887d303ea07b4858810109721e340ec83fe80af191401b809504e6420c02b86ab0fb611440328b5880af00dc02b806500da25542f382f90646349c3db406d8a0a00da032c0370b72011483086271efd015e01b813d008a2ae4343906110360d5c196405180da2e8a022c5db00ca0bb40228051027a2ae45548a1f06ce015c13982c507061cf43cf810280cb19e401b8671190a09cc02280510cea04f455c8aa9143e2b8412e82c50e5e49ec54d405180a201d202bc6790ce2322c01b40518bb601140288a531746420417d8b5880a319c401b867900a2322c13940518bb601944178a650a86015c51982f900a1015e2ed80650cea00dc9098a6300ae2632041d0db08621f6a02bc64500ca176c33c8a4506ce020c86d40519b7a0da47ab80510fa61f6c0fb81ef0e3a1be459e80f880a336f48718c70808b176c022820515c2014401b8ffb008a175c1768b2514ca41ec5f7404580a219e402b804500eb175c1764045808a01441028153153601d462f8a3280eb014401b80751ff62c8a0a9c5db02a501d601b80510cf219d438182e1191a34843d6826506fa07a43c782b7051e093403a804682a7011417f8543040a19e433a818102a6193407d8d211f5e030450f81f702f106067fd803682a70bfc07d8a62808b014433c804500af09cc10280371ff6006c23d8954808b17b401b804505da3fec2dc82a4808b0144022820506fe00dc7fd8b231596192417c90810606168c53140458a8617b4028820506fe19e433a80370af21914134815306be1c0c69082a51f5e0e64221878d0f3e0afc12582411a52349484385f11b2a001402281cd0f561e9c02b83250e1e1b9c77e8787030219f42688d0482a71914181408f81ba023a028c5db006e081433884f702a620c40284153806e3c342d784f717ae195483082ed02a6081433c867503fa34840f98ae1155248847d741fd806e195483082ed1e1a16bc1028bef16da317c5654153806e3ae41394037806e054c19180e282a700dc1768be100c208140a986430cc61f0c3dd86a71dfa45141398f8703f32064065403797c2199c3e386f90f861a9c3de813d006e09cc0fc85db06b608d45f381e90a3627ac05188bf18c62e8a0fcc6670f763bf43e186a7003a2064530403797c2007452f8be1088a199c3dd87bd027a00342488641046a07a401b8be70a361fbc4f540378f3e1e342ad83f91a52150c19683c311a200dc28d89c683cb0d9c40841e3813241140c541b9895a08620ccc0f30efe03a2063c54b0a9207e40cc400b9a1a031c0058dbe832f146c07941459b2e38c40a28e6e82fb065c079417380fe05cc5d58c0a82e705cc20286670f7a1c7409e8ad500fe05f417281e503c61fb20becc11180604f456a814f175a05cc2028c1903d201fc26b851b057e1fb44fa41738a0a05f432a814f027a156c03f88bd0a021fa402986710c6219cc0b980ad1a6e3cd441b417d98062cc40a78bad06d204f456a817d0e32451c2d4417d829e2eb403f87d30fb61c7437c89c51eea27d203fc1b900fe087c605407f82fa07f44b18a6f0442053c5d6813d15aa300c107807f1661088609e8ad5029e2eb475c8c03041e2cc20fec50502fb10140fe81b8829f300c828817d0d0e0d5c0a78c0b20c21894224414f827a2b540a7821f94de303c62f8b78829f303c0be846f1822053c6058c0300aa41420becc03080a087c6058221166205f417e81b88443087c605840503fa2b5428d8c9b13e9087e20281b9003a29bc1aa82e116f2199c3de8731003a29bc67381e905a21fb412c89f518b6056c5fc420f85f2083c1888eb103d246ac605420f836a1c7439e8d2280ff0c3445e807f175a14141348d3904a501fe6088c03058a1414280896300fe12420fec6670f7a1c748d581e383d2078a0f2d19113e9078e82d8b78835719142a086c90d9a32441bc857c803f15041918667003e047465e8f331dfe1f0c1bc86cd0d4e41243c385ef08e603740d541e18a9e0b6c2d280292265077e318817319d507762eb911c83b70dac5544093834e024a035c06b046503e603580f883b301ac3a341c980d6097a0e0c06b0bfd06be035839a835b01ac7c841ab80d61d9a0d3c06b0d210686035868c833b))))) (q (q (q (ReplayFast.packedGroup 6 0x199c3de879f0f1a18f40678c2d07f2308a067c0070cce00d404d87c30d4e32f42f782bf092603f205dd05b03d2008a04dc0bb019e026c06a8a7d000e199c3de878d14f234a41e185430f76407c524863d11b5035600380831fde48545d9409b9c8602ec0038cbd000e199c3de871d019e416c18680bb14920b1404d40cf8176001c041813d157a485451140bb817604f457140bb800e0c3406a8e43000e199c3de871d20b62e1204dc083157a416c5ae4083827a020c04d8add16fe02ec00380351ec6339c3de81e90e62008a05dc083013629e460a8083027a026c56e8b7f05f6001c01a835718423d8c3de87c30f761cc43538efd222220641af8f191845026e003801d013629dc33387c30d4e00d405d86090a0613e453f801102b2085205dc8350cce1eec77e87c30d4e04f41bf89090036072453f409b806a0b8404d8809027a22ec003409b800e199c3de878d013607a46738ce51705026e17087ed0069020e04d800701063d8c3de871d235607a467380cf10ee08445c2409b810604f48a28ae28107001c7b187bb1dfa1f0c353813d235607a403e8ce703f101f640c80e880db19241b5867e800f01f46188007228a3092003cb87006a026c5a08007177601b45408361010501b60368b86800f2e1c04d8b4106d601f46188035185e150c05d8007150102ee34485d306ae19ec05183dd05d23eb43fe844f0492454a04dc07d1862174c01a809b06ae1a2433d80bb1502028c1748fad18a102ee04d8c2f170e317c8f28ae481372e1c5dd8367006a026c540875f0105026e0418b87177607cc6d38c2e80fb026c61283e51f7200d404d8c2520aa30bc3fa8a810bae17b446a85750ade03840628c59170e097403e8249094202ec1028ae505f603ec5a082e303fe2284431832e81772e1c05d80c5150217b45dd860f05ea0b141b38e9e81c32e1c03e8035013630943fa8a81185e09742eb8575221a07a409e8ae501c2323c1ab815703c600442f68c1d09661264753407d813601f461240e195ca2eec1628c98813700d404d8b87150201b609e8ae505f601b204dc055185d020e09e8ae480e30d7c19f40519672025459f4035827a3f2c038809b1d72039c0708071006a27ec4dc88f505f20da44518050806b020c073803501de03840388d4b1bb613dc4ae40e78a0a01c2070c03513b101c601a89d900e230744fd813d01e6199c3a280e880e346a409e89a700e207a46738fd680e33f5c8d5851b00e2199c3dd8efd13fa00744c8800d073a27ba04dc58f006a276404d851b01c228144e58367006a039c4f784c70a5a16ec0da88f50a0e3b0c008860f0d3212646b040e78136146c07084f71409038604d851b243a272a04dc13d01e600d40748bb113f60d9c3a281610cce259c2828c1c80a313dc4f74035806a3f5c33387bd0f7618f438e80510136038453b8fef182a0f9480f816501d1038e53e8fef1841038609e805101e5026e04d827100a200d47eb86670f861a9c1bf88c301c2306c77f81a301d20db42f781ad0be1038601a841d1fad026e01a811d1fad014601a8fd7023a014428d84c680a304f47e580351fae014400687df009a3fbc11140358a0a00d202bcb7f012a2e1201ac0510fca004427b80570d0e484c93d80350a5a038440b84c70135038609e81150a362fd40618c17182a1c8436688f8813734d40c84035806a259a028c05100e204f404d8f871f95026e4dc80838a362cda038c27b1f8e3052036d081185d01460288fd680af04f47e540518a0a13dc02880e717e9014609e805700a22a7c001812724762ab2028c0570a5a01440368115137248fc4e5406d8a0214940088ffb12d60fd410b8ed480a300d429286470a02004428d89b9024e3d4c38d8f4d09b60fd402840578a0204f40a489fb166e259c17c8cef0e361c9491380da80a33fec4ff404598660074542403781d6120c68140118106124402b8011027a00dc55c806d12aa06d42dd8aa8806f04f4028801103022b2a008c051006e011427b80111926080a008c051008a004401b8071174213dc28288ad00eb04f41294045802200dc022807501363c34056824919d5026e0388b9c80eb01c403a8011006e026c78685051116064204dc5af006d01c6028809b16da026c1bf8045006e004432a850500e2077c4388190808b0044022803703d215c407c409b80220c8c01b809b03d2038c2ad80e101f3141490985af046219bc45880170321038604d80110646038c0f9805700a2298c1b3851b0ebe27a204dd05b0e3a1cf4008803706fe015c32a850500e225540ef8f5d237e064202bc03700a22f94022805720020bb202bc8a700a22f9400880370ab61414909866f0321004601b80571ff62e7401b8b1f01c200444f3813d0292352c04d4011963e00dc070813d0292015c02281010e3a03e430b801105d904063e98dbc81f32c7c01b80e1027a052407c81a50e3a1cc47588a6106ba079407440f981c22c7c1b48057006e0e1439e873f0e3a1c1409e814905f2185c6388f3b03d2086c07c84f7020a0bb207cc0371d622984042850503ae1242070cb1f00da25540da8ddb0a4a020c2484065836a376a02bc05117ca2c8c01b8083092214144aa923f16d90146070806500a2011401b813d143e2a6c75c807504e60bb40c68ab907ae015a070c0e100ca04f4554408389ee) (ReplayFast.packedGroup 6 0x2441ec807f228613d4003852d17fe020c04f8d5f1e82133400984b50c5218bc319828d012a09a463085b1085205fa04ace051ce2145c0a087d91811020e28084f517fe14b403f83d923f638fc200843b0f9501fe09e85db0a0201fc2eb8c39000e145c61f8a8b01e6317c074407f8a0601fc11884f50ce20f64086407f8106176c33a85d30bae19e4338813d07b213d400e807f012a3a8c6214095803a199c3dd8efd0f7a1e7c09e80950a8e172c12e85031102000204ac095029d026e5488a93003e2a32041c4f50bae176c2e986670f763bf40418173012b3d5402240838cce1eec77e84f5010629b48328a828107003c00f8a8880ff199c3dd801d095e01fc5e38ac11792151c4688b6080ff007425786670f8e1be43e186a70f7601fc04180451dea3102041c54720c600ec4688b9680ff007433387c70df21f0c353806d98863bd461a4061808e331407581dc80af0184026805680cb0f3423f902e80c3015c09e83e51f721fd4007804f09e603a202fcf6f0da1015e03082e71f92001c7b187bd0a2e1cc407487891f05014640c8b96801f145c003c0070a0a033c02b8051001e2c444a48ba7027a2af417c805700a2003c5888bb10d022d7201ac2d70021003e00380350a0a1a1c0648ffb248201b403f84fb000e13dc282805700be019459f8b85185a30a40078a7e80cb03e40088269040a015c0328083012a2cec53d8c2717020be407d40958256333a041c03506ae015c003850509ee04ec3438c931a42389c0f9808280ff03e43178e2f04d201ec07f406d8c06426202fc05f1829019602b807f153d017e02b8b7f167225a491f8bf680af001c02b813d1ff6488c02f8c1f15be2e0417d80650232345c613406580ae001c343806d0069017e00380570caa3d9c9118687027a00d402f8c2315c62e14032806d9026452a032c48d14fd017e00384f700ae001c911868701f204f4008805f159e2dcc5fb82fb030a474c1af8c5114d1017e02b800724463fec07c813d00220fd47f98505118e014c338816b1a5d015e02880cf174e001c32a8f671772015c5da80f900223fcc5d8405780a22244003805711d22eca02bc0070ab604f402f803480a304f402b800700a2019456e809515c6032c02880cf01362a7c0368002813701940288007013604f404a8adc813704f4032805115ba212c00385b911d20a92032c13d00c902260c5834f052901960288065153e001c2ad837f006a022456f805f8a0a017a044c05100ca2a7c0038eb915c602241628a23057e00d404d821b1012089204dc05100ca2a7c0038eb915c6022415f809b030a408c00881e90821026e0288367155902260288065153e001c75c8ae301122b7c2f887a71dfa436c5564089800e3ae457180cb0b5e03e40088499019a3b9a032c06500a204f403fca2315c22ab403cc2ff01f501960328051006a04f4571805515c101b61b48051159e2b6c0b8406580da04fc003805106fe04f409684f700c901b6028805700f10196028813d00062b6c032405180a2015e282800680a3014403f8057011201b40da800705f219241b480e71eb2228c0f4821b09ee2fdc280810480a3014403fc08900da06d404d81f301ce44dc03f809d00de2cfa04ec55b061a00d4003837f00ae017e90985010cde379c06b40578136022402b806d036a07cc89b805f01ce2e1403fc0071d722bfa02fc06d013601bc02bc08900da06d404d8271000e014417c83691a46228c39d84f71dfa333403f40518112015c03681b50136001c02f805080db01b402b8b37013601b40038c15012a42f460d406d813607cc0368c1b058a3264074406d813607cc186800701d205f438d8efd1d7201b459b409b81aa00d4042837f006a03541ae8cd90136001c070809d01de022407181b5226e2dca077c08901c2015c07181b50a4a16ec07c80ef002103e6280800681df001c0778eb9170903be29e85610f09038604480e3036a03840f480e7165616ec57f40e785f20da438f40e1806a03541ae837f01c1038e06a808906fe00d45fa80e3166e0c1417c87b70e4e1c1438e873f1389038e04d837f006a03541ae8cd9000e038c04ec1e906ba14040c88671015a027413140e3800e19541bf803501aa0d7466c809b0a02077c0c840e181460c543f640d586fe29dc09180cf14d216ec52440cf89ee001a04dc0890ab6015c00380cf146e29dc17c8369114613dc5344089813624244b680d503e6022206ac09b1212001c02b8969125e025485e896e813700d404bc35d012d020e51b8909024e29a202bc0070106015c75c8c2280af00d40418057000e02543fa8a7e8107020c02b8a79182a001c01a809b010a140460f8bf701833fcc008405780ae020c06a8c1f0c8a03045bf40d58106026e00392130cde14144658191000d020e7de85b9000d015e0418c2311a6001c4748c2900ae0d9c17d8c2d0a8e1e0a041ceb9000f001c06a801d0136451406a80e101c609740038083176604f46cd8adc81c7026c8a28b7e81ab00d407180e701aa1fd45bf40d5806a038c00386670f7a1c7404d80d5027a001c0418abd243a0232073c03501c6038467d800681c729240418a551d5e001a070c0e701c2001c071870881cf451404d40e1810604f45db803506ba2e0c3bb8ae081ab0c7c82d40cf8fea00d204dc03501361fd401a809b000e)) (q (ReplayFast.packedGroup 6 0x1c019801f03d213e41fb80130042015c118801900560f4c1f386670f8e1be42d590ef227a026403d8251057e145c8ca9071177900ce01983f7002601fa022c019027a01f2019c3f70026133c71d811c80630fdc195402f87ee004c261402b9f66008e010800707ee004c00c86670f763bf43de87310046145c06d80cf1779008e1fb86670f763bf400c813d00262b045698f651561007e33387bd0e3a04f4011401d8032199c3e386f90f861a9c0098a8d00da2f2200cc01d004e007c09e80130036182400c401d803a009c02b86670f7a1e7c015802f0462001400786670f7a1cc438e8323027a004c0be804f018630dc5418c3502720bec020835122221534047402f8026003c5418c3519c20112015c6670f763bf43e186a70026014407440278cce1ef438e813d235607a4011c00f02f9007e003837f12ad007602b835505c204f433387bd0e62007401381e90046176c16887a304b242141e0835f0efe007c0cc4023803a2eac00682e1027a004c569802301e5009e00e8bab0cce1ef438e800d05c204f4009817d003e416c56980238f7e0d7c8aa9052803f00745d5800d05c2004c5bb87bf06be45544e7401d9756003409e8013003a07a4104801f1102339c427401f801a04f4000809d0cde02b46528c8c803b0d54170813d1086000433886250c620a443f48854803325cc019897e8027007c22286670f7a1c7400c905b03d21cc400e80bb0026008c33387bd0f1a157c1e1801f0f7618f44684023800e146433387bb1dfa1ef4398801d0a86150450a823102de033c4f04019803a199c3de801f0046001c3c68019003e357c00e84450cce1ef401187bb0bb613348a18e3f0c5218dc26280a1006200340038519139208a409040238bb60d740518d5f189638fc01583c3106e07a424a4019878634a440e40138046006401580210cce1ef43c6801d0bb6004c1e18ca51a521cac500402380ce001c0108011003e111433387c30d961ef43c6801d00920f0c0258d29092a0234006841f005e009c00f81f700420044222801d00462dec1fa8b99088e44cc429881c804708a418381e90cce1ef4398871d0f76008c443809303ce14fc31380af13ee056c0389166812708a4191825918b61dfc07b815b13ee0fbc0d78004811b0084008801d0cce1f0c36585db1abe00c421084932201012600e85db011a01240fd8012811b007404680a302d2007422283230cce1ef438e801f00420044023809b000e024c84281510bc1024e2228021008e007405086670f7a004400f871d0f1a0c8c2ed8271014a090c002805b03a602a47508def1d3a39141e283c7053e03dc04940a980b6074415186a31a521bfc50383c7202a069c839888702ba03d40a88e06814b093c114801281370a0c11f824b000a3a047668dfd1ca23aa402d81d303ee0f1407b82a30125023600e85db1abe38fa009d1430025007e22286670f7a1e3409e819503d21e7c570801d0a8634a41e185cf003e001c33387bb1dfa146400680a9134101f628b808c803f007433387c306aa176c170813d22122b8200ec07d003e007404d813d003624445438609097d026e09e8407003b01f417386670f7a1e3467281e90f82007c00d801d0fbe1824019890a803f029433387bd0f1a1eec09e801f007618f404d85431a520f0c4688a4e81370294549801f8cce1f0c35385ef01aa007c03e82e70cce1ef438e905b03ee029444387310f1a1eec191855b0c7a032406b80cd0135035e33387bd0f3e0474863850b000d035603e80a50cce1ef43cf878d06fe29346729087237232f2066c231000a074462d877f011f03dc0d7401f80fa0b9c09e80a5003e28a4118800514362b8417386670f861a9c3de879f06460dfc2f79087011e32f2052c6670f7a467c0db807d027a199c3e186a70be217bc06e87bd233e1e7c3c6837f15c20654656916280fb04f4066807d014a3fbc90a803a819f49443f0850d000d033606686670f7a1e7c03e813d02062a9a066cfef00fb01f40078a5681970b0c1b140c98a8a0a4c46d40af8c8212da03ec0a50cce1eec77e80af0f861a9c757807c815f2a2490e8a4e814b02bc05280c9003a032c90e898a819702bc28d80a4819302bc052801d040102be00e813d02c6032450d80af143903262ad80070a2e03a466e8044813302646aa40afa43a013a054c99f1eca2692052c6670f7a1c7400e899314ae03a43e386f90e6204f405480f2813f0f24337867106ae02b4122823b10ba0e649208d3904920ab440a40838042142203fc517180101de4f989b720f6263a026c0070a2e2ea2010c5010222029401084f5000e013428b80e916961b64604404d888a3d8c3dd8f4d0a2e30047a18b428043140c1ec84cd098a18dc319862f013e357c03f8e3f000e13d48a18083013a013405786670f7a1c74280868b0cf6145c010807710be0a1c89740af87b201fc8a184f5095602bc0648f370d3d032626680130c521fa204fc4f507b201fc04186670f7a1cc438e800f228604f4079817d01d207a42668d5f004618a431986371c7e027c009822903ce3e6426c8346813b04f40a5825280ef04f41ec84f502fa07a40098077014247e2010c0070a2e088c01087de8107140c04185011fad020e28083d909ea01fc8a180950106170429687c8812b04f4129852d17fe34d2041c5010d16) (ReplayFast.packedGroup 6 0x14140088001049600243438ccb074100060098011001214041028505001a001c2df85b90066072c266875509b218bc0008ea5002600347918505004e004c28280090a0216fc0e5803124e21d8425940318026141401e8501040a000c2df86870012072c64685b904ca059c15f82410be600c2019c013002216bc280800d042e00d2008c033002500260098011001200ce34388010cd90046009868706ae1404282924100221b7c03d810b1f9900460098687248219a47b380111e0e00241ab8501006600e401d84b308c2452c062826504d60e6412082470c6900ee0098033001a140400485af0cd200441028035077a103201cc013001214043aa4033802619a47b3801100121404282800d0eaa01d2018c933126e240c01c80b68023002431784cc8013004c1ab85010a0a1a1c00488d924821e4c0564009802614040048d1b0a0a1a1c920879308ba0034864802a8013004c3349099002615ac2d7800d001219a4338835719da132c1e18501040a1414343924100ea1e4c09d8d710022000c018803b05c20904040838d006600e40208973130225f40608960808307cc48980b1121d00e648181f3126500ce00986871cf624cc49c8d21126900c6009867106ae15ac33484cb0d0e3c0402f40118026003428283570d0e19c4676807502761404920879308ba15ac2d780090cd2132c10280331d4a00c49008463007235ac6b68d8b01a211cc00880a700be07ec08482068023004c07a866903d200ec1c682411a2200140e0819f054e0c9c008818e8077004c34388b70a3d00e60098687015a43347834033802614040068d6f0066387406b80cf1c3e388471285af018500ce6b78e250063004c280800d0b5e0024050845d240100be00986510b42167c80c857e804f149c013402b809e3b5a013c52312bd007e2d78012803b16fc00940198196149c0a2401387ee01c40098019027a0074015800d0092019c02280f3011a0e7429287d30faa1cc43858cf721c900668d6808e802700ac013830d0026006400f809900aa014200fc0130136001c8de80a4803b01c400e801f0bb60c3404480278056015a00fc09b003e007400981f305f6021200fc02b00e200740b6800d00b200bc013801f006601742dd83b3073a01cc0c181a901b21f4c38e873120b6221c8b3804101ee008408d80df0daa49ca00ec031027a023c00e4031827a0114015804906ce0034033801300ba03cc28b85bb0766417401080d903520b043e980df002206743cf80b308960382015c09b001a001c03e80310072145c015924b0a321f4c0258731013e3e0c8bf815704b248241f18395229500e6018809b000e145c015803300f20062018c03b0bb600e400680310122004c09e800f01d202bc00c4091a0220782041c52d1dbd00ee01c802119b600c41188659001a01c41ab8095037a04c47bc8188807300c491680130ba600ec30f85ab18f200642ee85df00e2003c16f80e906be00e201dc09d007500c60188091003600c604182690a0600c2041c00d01050246048860900e103861098018815f03cc62f8032814f35f470881431bd1028606a8f1c8127024c03fc3e101aa3b5472585131da1013e0708d92801b13dc027813d02f6237c27b8013001a003c03f40859a2e006203fc0f3014e00ca027c08500e1008e6e38e4d02ea37e2006c8df027a003427b84c1099a0f0c007801301e62384074400d89ee003402780230066130426683c309f2024400980190a8602bc050802f1eba34c439e404f89ee01c2011c00d004600ee0078032804704f4006804f002607cc8cf87a90026008c27a84c1099a0f0c7c480e9019a17ba011c00d00261304266813d078600ec03f8f890045024e0778eda80a3008c049813d00a21d7c01d40f99c42050473140ef9dbe144c72640e782e630cc578897d178e149417c812719bd038e867837b0965038606a8ee080230fbc00840df87e2004206ec4150021036e24b801081af105c00840d588320042067c41b0021033624c801081970fd4008406d838a01b2064c02102bd00de21f8036818711fc3e640bb81be04d200dc13d003502a63478010811f023c01d8271015201c2047c019011e004c02a8070811f1fd4038404f80760064046804f0042004424c85ef0f521e7c84390410026461c04740a18c120282057c35f00b20d5c78c40a981320072053c1cf0055029628b80328143006c048409d861e01c204cc5d501320226044809b801e03a2044c0a3010a0d743fc80f300ce0d9c1d985bb073a0afc0d287d30e62022204cc30f00af003c02b4013802630e204ac0130129024600980908127004c053405980260162047c013080902360098af480ff004c54a407d80263f7a038c0131fad01b60098c0880cf004c56c405780262f12028c01317a1012e0098a0e8093004c563404580262ada019c013151500be0098a5c8057004c5a5402780262942011c0131735007e0098a74803b004c51640198026003c61f40138026009c11183f70026001c00c8517186900661fb8013000e007400c86670f7a1cc409e801f0a2e01f48ca8c3305f60d442878dac803f008c042802f000d007600c83f70026008433387c70df21f0c35387bd0e621c0400880070066021400f802b008a145c8ca801d177a235c61b8a8324ee032c0f8835104ba0b3c097827c8057))) (q (q (ReplayFast.packedGroup 6 0x14b402380371b4a37547118177030e002201bc0351d4a001401081411bfa007401b80c700023b1a002c0051c4a399c0a08dfc800b00b40068045006a0084752822d008e0074121824b0492001475a803f00ca016c72e8793103e39a2032c035004238743c9881f1c4d016e0a08df5006a00843c980c7103e1eb4763403f80b6037470f8e5f1b863acc73e8193007e0a7c13c8c9f01b602aa008c069003a1754008405f801a0132022c0210089012617c83692116356c16c8328808b01b400f80490cee19d4022800d006a017c05183cd016e0abc05383e280bf00d4006806d003e012433b8675013e04f402f825b00ca026c03c80b7213a086412b819b1079017e01a800d00da007c02486770cde19d404f8fd5012601ec04080a9007a017c03a82ab1892165a049c06d003e012433a8fd5006a19dc04f80b91ee6066c04e808180da007c0248675027a095412b822b037101e6078805e808b011400f809f010200b4052800d006a3c8c73380791dc50206066803500ba02047334045806a007c6fe801f004204f4079806d009201144988115137638940a18d93008e024a022c01f008a0254033c0671d89011600f8045027a03cc0068115000e14b406781270a4e388a067c13d01e6013460089f106d2181c7628a6b01821caa022c00d013e2d244bc8c07008a049c0338e1a818f011c6cc82490496090c6f48df123060012035c0dd1c3e370c76a8ed7033e03443b2847504861aec035800480fb3af406e8ebe804f001c03e80271d85011602283691691031613283a881873b243c98d8a81831eb401c40b780da007c7f040018002038a059c00101cd004e8c280128163000416340af80024492053c001062902960008828813f0ad4009409d800203b204dc001057502660008342812b000419d409380020fa2048c0010fc5023e2cf8012811b23a4009408980020c5a042cf670025020e0009074810300040d8407d80021bc203cc001128d01de00090e080eb00042fe407389fe004a038c655002501b6328801280d31a14009404d80020132033c00106ed017e00082f480bb00040e140598002253202bc00112950156000894e80a300045e3404b8b42004a024c66d002501160008bc2808719ac00940418a46300201ec001101500ee000852a807300040e3402d802614140068007005a009c041402d807248040068001002600ec7318039004234cc09f81370276009401681070612195431c90e1081200ac2b38190807700e46c781471bf100e601c803b01f237e201dc01309ee004c09f8d330a02083409d81910b723b8201cc001027e275a01ac505002500ce1b480cb1f1a047c11387d30faa3d5c02d871d0e1e3d4c0898787022e150406340319d72004a011c6450c8e05ca00dc5b90025004600982b502aa3b5a005c671015a34cc02382eb01d62092004c5270a4627c2000c013000200242808505001a0044864800b008e117c00d821d08b240dc7d38093000d006e00986870035002e00986870016006e1aa8f011026004a008cffb0025002e00980010a0a002c175800d084606cc05684cb00121404102837f002211741f281cb08a6336c0728ea50006006c334805f004635d46ee8e0b1cbe395c6d88e610a6603d43d782c907561abc0f581a080473a940118d6d1ad649646b740238a66034c03486b1204e008c6cc87971f4e375a011c7570eb23e9c6d5401b9bfa331c6c98e671c4a1b841ba40118c46004a005c0130012140410285050022008c0058eb90076244c51581151335002e0098ffb00021404282801b122616fc17786130016350c3c9401b802600242808205001a006c5208a73151228ac372899a8047004c00880011ff6008c1f280130012141418e80130002002428082050a0a00340188a83144e28ec4ca86e514d900c61e1803110722a140588a388063033409d80388047004c0088ffb00020f0c00485010a0a0dfc911803b063a008c08a83ed132a265c06684d28023004c00083c3001214041028505001a004432a8f0d24461fa475c856d007600c40198003007a238477b4031806a00c4190403b8026003428080011ff643242828df9191237dc03a80d5041a35b201aca13135e23844e940338026488c786800d0a0200047fd90c907860024102837f004600d401980cd07d900ce0099223001214140068d331bf239fc03a811503e62082011c0130002002428082050a0a003407980cd1a6600e403a8aeb0046203a008c00107ca004c008801b0a02081400680011ff643241e180090a0a00cc01d804100862bcc56b80cb024e04ec70f404180822d4450986e5181901060e78f8b022a270a01dc0f31692073c61b40399bf204cc07c40338026004401986690a02081400680011ff6432426583c300120dfc01a83ed019a34cc769805f1cfe40240658077134900d60cb81151bf237dc7c580cd068201b2019c013003614041028001078600241bf8dfd006600e408a803501e500e61f68035819a3b82019c0311426270c0e789ae806304540cb4011802600041f280090a0a140410280031ff60f0c77b801111f641ec47640118a36073c498400b80263fec2df81d48003001c009801100621414280800106aa00241258249008e133426281690016059c8b488408017011c665883b0066002c15988408067145c4c940318026) (ReplayFast.packedGroup 4 0x3c0088fb50aee04a401a8005116500462eb8000801f48cc000400980f2383a001c05f0002461c006800f0005001611b80b90f25000e000801b228a2cb41b48ec5018a3b9a000c045027a003401080350002000c00280090086004400e80b302e6261402a89752472033403788fb0016452c487401d802200744c0897301220334918401d8046009c2a0810f003a25e44af890b0066025c47b401d86d200744b280cd1b4100464968037126500260008035004200340228009004e00444968037926a00744984027809a015402b801d819611aa008c36900cd002609e80350002000c0068008800b04f401a80010006003400e800500132584499805912e614940244005803a001409e80350002000c010800d008a00244ba895f12621504065810f0022242a004c021001a002473385371dc5002664e82b91dae02c47624005801a00d400080c10076009a000c035008a00040608005005a0034010803500ee103c02e816d007602bc050800901323654023858b00fa01ac7674009801a00842078035003a02145b3862905e213341e18793009e030a002c0350182003401d80210136021431480070192018c6b1852301110006010800d000a001c29680091cca149c0928e67009a0da400e80011cb50026006803500423a9400282eb000e)) (q (ReplayFast.packedGroup 3 0xc2ad800100e204f43f4852d00a6001c0438017004a00a4045820d081601fa004c0010c5e19bc05680bb0dbe004a002c0030ab6000409e84930016001422e8cdb00a5001600084930016000c2ad813d0eaa014a001c3f70042000c4b0880512e61494000813d0a5a0532001c003000201c409e87e90a5a001c00280531a6a149c0204005802e009401480b5017a02fc10688b9081634f401c8018800705cc619805112fa060c5c94001801a00d409d80210002461c01a8001000a082c00d9145001e000c015825b0011000e00080050416000c267801b228a06ec207803d04a9003e002806100010016000801b246a) (q (ReplayFast.packedGroup 2 0x148dd80ad01060004038833d067e479c2fd8014800b0084001809f000e001424980eb096602fc000813d001a00d40058052800b000c01a800d0009001e0008071011e153c02592350cea19bc2b7823b005e01cc26f820d07a90016000813d041a002404680528007003401a8021000200c40028009005a) (ReplayFast.packedGroup 0 0x6a00040018231003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31205 : (runProg 6 (evenMask 217) (s31205,get4 s31205 0) p31205).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4217 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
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
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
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
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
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
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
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
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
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
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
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
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h55 h63 h64 h74 h79 h84 h92 h93 h102 h106 h108 h109 h112 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s31205 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4024 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z895,(R (R Z5032 u109 109) u117 117),Z895,Z895⟩,⟨Z1794,(R Z5796 u112 112),Z1794,Z1794⟩,⟨Z2916,(R Z7142 u74 74),Z2916,Z2916⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4400 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,(R Z5290 u109 109),Z1103,Z1103⟩,⟨(R u71 Z2012 71),(R Z6116 u74 74),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R (R Z7529 u28 28) u52 52) u92 92),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z405 1),Z4768,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1265 121),(R (R Z5424 u93 93) u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 (R u106 Z2282 106) 108),Z6432,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,Z3501⟩,⟨⟨Z681,Z4891,Z681,Z681⟩,⟨Z1614,(R (R Z5561 u93 93) u109 109),Z1614,Z1614⟩,⟨Z2640,Z6818,Z2640,Z2640⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4100,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z938 u20 20),Z5199,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z5824 u109 109) u117 117),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u57 Z2947 57),(R (R Z7252 u28 28) u92 92),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u102 Z292 102),Z4478,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u7 Z1137 7),(R Z5320 u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2053 u38 38),Z6192,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z3327,(R (R Z7644 u28 28) u92 92),Z3327,Z3327⟩⟩,⟨⟨Z493,Z4794,Z493,Z493⟩,⟨(R (R (R Z1340 u74 74) u92 92) u122 122),(R Z5447 u112 112),(R (R (R Z1340 u74 74) u92 92) u122 122),(R (R (R Z1340 u74 74) u92 92) u122 122)⟩,⟨Z2402,Z6508,Z2402,Z2402⟩,Z3568⟩,⟨⟨(R u7 Z723 7),Z4939,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1658 u92 92),Z5593,(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨Z2694,Z6905,Z2694,Z2694⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4248,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1003 84),Z5219,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u108 Z1864 108),Z5854,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u57 Z3021 57),(R (R Z7322 u28 28) u92 92),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4614,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1184,Z5346,Z1184,Z1184⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6268,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3376,(R (R Z7735 u28 28) u92 92),Z3376,Z3376⟩⟩,⟨⟨Z547,(R (R Z4819 u93 93) u112 112),Z547,Z547⟩,⟨(R Z1390 u92 92),(R Z5486 u109 109),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u57 Z2509 57),Z6592,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3617⟩,⟨⟨(R (R Z806 u79 79) u112 112),(R Z4962 u117 117),(R (R Z806 u79 79) u112 112),(R (R Z806 u79 79) u112 112)⟩,⟨(R u65 Z1704 65),(R (R Z5634 u112 112) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u84 Z2711 84),Z6985,(R u84 Z2711 84),(R u84 Z2711 84)⟩,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4344 u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1041,(R Z5251 u112 112),Z1041,Z1041⟩,⟨(R u102 Z1966 102),Z6020,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R Z7447 u28 28) u92 92),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),Z4686,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1219 84),(R (R Z5393 u109 109) u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 Z2219 108),(R Z6344 u52 52),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3428,(R (R (R Z7761 u28 28) u52 52) u92 92),Z3428,Z3428⟩⟩,⟨⟨Z621,Z4870,Z621,Z621⟩,⟨Z1554,(R Z5515 u93 93),Z1554,Z1554⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6708 u55 55),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3665⟩,⟨⟨(R u65 Z853 65),(R Z4987 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u106 Z1753 106),(R Z5685 u109 109),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7075 u74 74),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4034 u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z902 84),(R Z5037 u112 112),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1813,(R Z5800 u112 112),Z1813,Z1813⟩,⟨Z2922,Z7181,Z2922,Z2922⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4416 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1114,(R Z5295 u112 112),Z1114,Z1114⟩,⟨(R u71 Z2019 71),(R (R (R Z6132 u28 28) u74 74) u92 92),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3305 126),(R (R Z7588 u28 28) u92 92),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4776 u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1277 121),(R Z5428 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R u108 Z2293 108) u112 112),Z6452,(R (R u108 Z2293 108) u112 112),(R (R u108 Z2293 108) u112 112)⟩,Z3517⟩,⟨⟨(R (R Z701 u74 74) u110 110),(R Z4923 u93 93),(R (R Z701 u74 74) u110 110),(R (R Z701 u74 74) u110 110)⟩,⟨Z1634,(R (R Z5566 u93 93) u112 112),Z1634,Z1634⟩,⟨Z2645,(R (R Z6840 u28 28) u92 92),Z2645,Z2645⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4114,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z945 84),Z5203,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u108 Z1849 108),(R Z5829 u109 109),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u121 Z2956 121),(R Z7263 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4490,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1158 71),(R Z5328 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2062,Z6212,Z2062,Z2062⟩,⟨Z3337,(R (R (R Z7650 u28 28) u52 52) u92 92),Z3337,Z3337⟩⟩,⟨⟨Z512,Z4800,Z512,Z512⟩,⟨(R Z1363 u28 28),Z5452,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2423,(R Z6528 u52 52),Z2423,Z2423⟩,Z3575⟩,⟨⟨Z768,(R Z4945 u112 112),Z768,Z768⟩,⟨(R u1 Z1668 1),(R Z5618 u112 112),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2698,Z6920,Z2698,Z2698⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4283 u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1012 84),(R (R Z5227 u93 93) u109 109),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1888,Z5964,Z1888,Z1888⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z7353 u28 28) u92 92),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z334,(R Z4627 u109 109),Z334,Z334⟩,⟨Z1202,(R Z5356 u112 112),Z1202,Z1202⟩,⟨(R u121 Z2125 121),(R Z6288 u52 52),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3385,(R (R Z7741 u28 28) u92 92),Z3385,Z3385⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4830 u109 109),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1461,(R Z5491 u112 112),Z1461,Z1461⟩,⟨(R u57 Z2521 57),Z6636,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3633⟩,⟨⟨Z811,(R Z4970 u93 93),Z811,Z811⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5639 u117 117),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R Z6998 u28 28) u92 92),(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩,Z3866⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4358,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1072 u117 117),(R Z5277 u109 109),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R u102 Z1974 102) u110 110),Z6048,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u108 Z3105 108),(R (R (R Z7452 u28 28) u55 55) u92 92),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u71 Z366 71),Z4734,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1223,(R Z5398 u112 112),Z1223,Z1223⟩,⟨(R u108 Z2223 108),Z6360,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3441,(R Z7821 u52 52),Z3441,Z3441⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4877 u109 109),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u63 Z1560 63),(R (R Z5524 u93 93) u109 109),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2596,Z6720,Z2596,Z2596⟩,Z3689⟩,⟨⟨Z864,Z4997,Z864,Z864⟩,⟨(R u102 Z1757 102),(R Z5690 u112 112),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2876 u127 127),(R (R (R Z7085 u28 28) u74 74) u92 92),(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4064,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z906 84),Z5042,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1817,Z5808,Z1817,Z1817⟩,⟨Z2926,(R (R Z7205 u28 28) u92 92),Z2926,Z2926⟩⟩,⟨⟨(R Z269 u38 38),(R Z4440 u109 109),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1124,(R Z5303 u117 117),Z1124,Z1124⟩,⟨Z2024,(R Z6152 u74 74),Z2024,Z2024⟩,⟨Z3319,(R (R Z7592 u28 28) u92 92),Z3319,Z3319⟩⟩,⟨⟨Z443,(R Z4780 u117 117),Z443,Z443⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5435 u109 109),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2304 46),Z6468,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3534⟩,⟨⟨(R u7 Z707 7),(R Z4929 u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1642,(R (R Z5570 u93 93) u112 112),Z1642,Z1642⟩,⟨Z2657,(R (R Z6845 u28 28) u92 92),Z2657,Z2657⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4208,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z952 84),Z5209,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u108 Z1855 108),(R Z5835 u109 109),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u121 Z2960 121),Z7275,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4506,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1167 71),(R Z5334 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2075,(R Z6232 u55 55),Z2075,Z2075⟩,⟨Z3352,(R (R Z7689 u28 28) u92 92),Z3352,Z3352⟩⟩,⟨⟨Z522,(R Z4806 u112 112),Z522,Z522⟩,⟨Z1379,Z5476,Z1379,Z1379⟩,⟨(R (R (R Z2452 u79 79) u112 112) u127 127),(R (R Z6548 u28 28) u92 92),(R (R (R Z2452 u79 79) u112 112) u127 127),(R (R (R Z2452 u79 79) u112 112) u127 127)⟩,Z3591⟩,⟨⟨Z775,(R Z4952 u93 93),Z775,Z775⟩,⟨(R u65 Z1689 65),(R (R Z5625 u109 109) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u84 Z2702 84),(R (R Z6936 u28 28) u92 92),(R u84 Z2702 84),(R u84 Z2702 84)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4306,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1019 84),(R Z5233 u93 93),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z1923 u109 109) u117 117),Z5980,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z3046 121),(R (R (R Z7360 u28 28) u52 52) u92 92),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4636 u109 109) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1206,(R Z5383 u112 112),Z1206,Z1206⟩,⟨Z2200,Z6304,Z2200,Z2200⟩,⟨Z3412,(R (R Z7748 u28 28) u92 92),Z3412,Z3412⟩⟩,⟨⟨(R u108 Z581 108),(R Z4834 u117 117),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5496,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2541 121),Z6656,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3645⟩,⟨⟨(R u1 Z823 1),(R (R Z4975 u93 93) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1741,Z5650,Z1741,Z1741⟩,⟨(R u126 Z2809 126),(R Z7007 u52 52),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3881⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4376 u93 93),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1076,(R Z5281 u117 117),Z1076,Z1076⟩,⟨(R u7 Z1981 7),Z6068,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3197 126),(R Z7487 u55 55),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4739,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1227 84),Z5403,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2233,Z6392,Z2233,Z2233⟩,Z3449⟩,⟨⟨Z654,(R Z4881 u109 109),Z654,Z654⟩,⟨(R u63 Z1571 63),(R Z5529 u93 93),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R Z2608 u122 122),Z6757,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3694⟩,⟨⟨Z881,(R Z5022 u112 112),Z881,Z881⟩,⟨Z1770,(R Z5702 u117 117),Z1770,Z1770⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),(R (R (R Z7118 u28 28) u74 74) u92 92),(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64)⟩,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4093 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z915,Z5193,Z915,Z915⟩,⟨Z1825,(R (R (R Z5819 u109 109) u112 112) u117 117),Z1825,Z1825⟩,⟨Z2930,Z7241,Z2930,Z2930⟩⟩,⟨⟨(R u102 Z288 102),(R Z4455 u117 117),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1128,Z5314,Z1128,Z1128⟩,⟨Z2047,Z6176,Z2047,Z2047⟩,⟨Z3323,(R Z7616 u52 52),Z3323,Z3323⟩⟩,⟨⟨Z461,Z4787,Z461,Z461⟩,⟨(R (R Z1336 u92 92) u122 122),(R Z5439 u117 117),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z6488 u52 52),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3550⟩,⟨⟨(R u7 Z716 7),(R Z4933 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1654 u92 92),(R (R Z5577 u93 93) u117 117),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2663,(R (R (R Z6891 u28 28) u74 74) u92 92),Z2663,Z2663⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4225 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z997 84),(R Z5215 u112 112),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1860,(R Z5841 u112 112),Z1860,Z1860⟩,⟨(R (R u121 Z2964 121) u122 122),Z7298,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 Z321 71),Z4600,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1174 71),Z5340,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2097 57),Z6252,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3359,Z7705,Z3359,Z3359⟩⟩,⟨⟨Z543,Z4810,Z543,Z543⟩,⟨Z1386,(R Z5482 u109 109),Z1386,Z1386⟩,⟨Z2463,(R (R (R Z6568 u28 28) u55 55) u92 92),Z2463,Z2463⟩,Z3613⟩,⟨⟨Z780,(R Z4958 u109 109),Z780,Z780⟩,⟨(R u65 Z1698 65),(R Z5629 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u84 Z2707 84),(R (R Z6961 u28 28) u92 92),(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4322,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,Z5241,Z1023,Z1023⟩,⟨(R u102 Z1957 102),Z5996,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z3059 121),(R (R Z7413 u28 28) u92 92),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4655 u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1210,Z5388,Z1210,Z1210⟩,⟨(R Z2212 u44 44),Z6324,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3422,(R (R (R Z7753 u28 28) u55 55) u92 92),Z3422,Z3422⟩⟩,⟨⟨Z602,(R Z4845 u117 117),Z602,Z602⟩,⟨(R u126 Z1544 126),(R Z5509 u93 93),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2556 u117 117),Z6680,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3656⟩,⟨⟨(R u65 Z845 65),(R Z4983 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R (R Z5680 u109 109) u112 112),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u126 Z2816 126),(R Z7059 u74 74),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3885⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z4393 u93 93) u112 112),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1088,(R Z5286 u109 109),Z1088,Z1088⟩,⟨(R u7 Z1992 7),(R Z6096 u52 52),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3208 126),Z7515,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u1 Z396 1),Z4745,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1239 57),(R Z5418 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R (R Z6412 u28 28) u92 92),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,Z3472⟩,⟨⟨(R u46 Z665 46),(R Z4886 u112 112),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5554 u93 93),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨Z2613,Z6794,Z2613,Z2613⟩,Z3722⟩,⟨⟨(R Z887 u20 20),Z5026,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1782,(R Z5791 u109 109),Z1782,Z1782⟩,⟨Z2911,(R (R (R Z7132 u28 28) u74 74) u92 92),Z2911,Z2911⟩,(R Z4020 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4026,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z897,(R Z5033 u109 109),Z897,Z897⟩,⟨Z1799,(R Z5797 u112 112),Z1799,Z1799⟩,⟨Z2917,(R (R Z7143 u52 52) u74 74),Z2917,Z2917⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4406 u93 93) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,(R Z5292 u112 112),Z1105,Z1105⟩,⟨(R u71 Z2013 71),(R Z6120 u74 74),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u63 (R (R Z3237 u55 55) u61 61) 63),(R (R Z7568 u28 28) u92 92),(R u63 (R (R Z3237 u55 55) u61 61) 63),(R u63 (R (R Z3237 u55 55) u61 61) 63)⟩⟩,⟨⟨(R u65 Z424 65),Z4769,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1270 121),(R Z5425 u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 (R u106 Z2283 106) 108),Z6440,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,Z3503⟩,⟨⟨Z686,(R Z4894 u117 117),Z686,Z686⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5562 u93 93) u109 109) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2642,(R (R Z6819 u28 28) u92 92),Z2642,Z2642⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4102,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z940 u20 20),(R Z5200 u109 109),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1845,(R Z5825 u109 109),Z1845,Z1845⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7254 u28 28) u92 92),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4482 u109 109),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u7 Z1141 7),Z5321,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2054 u38 38),(R (R Z6196 u28 28) u92 92),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z3328,(R (R Z7645 u28 28) u92 92),Z3328,Z3328⟩⟩,⟨⟨Z499,Z4796,Z499,Z499⟩,⟨Z1341,Z5449,Z1341,Z1341⟩,⟨(R u63 Z2404 63),Z6512,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3570⟩,⟨⟨(R u7 Z725 7),Z4940,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1659,(R Z5594 u117 117),Z1659,Z1659⟩,⟨Z2695,Z6906,Z2695,Z2695⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4261,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1006 84),(R Z5222 u93 93),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1867,(R Z5857 u117 117),Z1867,Z1867⟩,⟨(R u57 Z3022 57),Z7325,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4621 u109 109) u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1191,Z5347,Z1191,Z1191⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6272,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3380,(R (R Z7738 u28 28) u92 92),Z3380,Z3380⟩⟩,⟨⟨Z548,(R Z4820 u93 93),Z548,Z548⟩,⟨(R Z1391 u92 92),(R Z5488 u112 112),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u57 Z2512 57),(R Z6596 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3619⟩,⟨⟨(R (R Z807 u79 79) u112 112),Z4963,(R (R Z807 u79 79) u112 112),(R (R Z807 u79 79) u112 112)⟩,⟨Z1712,(R Z5635 u112 112),Z1712,Z1712⟩,⟨(R u84 Z2712 84),(R (R Z6994 u28 28) u92 92),(R u84 Z2712 84),(R u84 Z2712 84)⟩,Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4346,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1044,Z5253,Z1044,Z1044⟩,⟨(R u102 Z1969 102),(R Z6024 u52 52),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7448 u28 28) u92 92),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4702,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1220 84),(R Z5394 u109 109),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 Z2220 108),(R Z6348 u55 55),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3430,(R (R (R Z7766 u28 28) u52 52) u92 92),Z3430,Z3430⟩⟩,⟨⟨Z623,Z4871,Z623,Z623⟩,⟨Z1555,(R Z5516 u93 93),Z1555,Z1555⟩,⟨(R (R Z2584 u52 52) u58 58),(R (R Z6712 u52 52) u55 55),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3666⟩,⟨⟨(R u65 Z854 65),Z4988,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1754,(R Z5687 u112 112),Z1754,Z1754⟩,⟨(R (R Z2873 u117 117) u127 127),(R (R Z7080 u52 52) u74 74),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4038,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z903 84),(R (R Z5038 u112 112) u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1814,Z5802,Z1814,Z1814⟩,⟨Z2923,(R (R Z7192 u28 28) u92 92),Z2923,Z2923⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4424,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1116,(R Z5296 u112 112),Z1116,Z1116⟩,⟨(R u71 Z2021 71),(R Z6136 u74 74),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3315 u112 112) u127 127),(R (R Z7589 u28 28) u92 92),(R (R Z3315 u112 112) u127 127),(R (R Z3315 u112 112) u127 127)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4777 u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1282 u93 93),(R Z5429 u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u46 Z2297 46),(R (R Z6456 u28 28) u92 92),(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3519⟩,⟨⟨(R Z702 u110 110),Z4924,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1635,(R (R Z5567 u93 93) u112 112),Z1635,Z1635⟩,⟨Z2646,(R (R Z6841 u28 28) u92 92),Z2646,Z2646⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4116,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z947 84),Z5205,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1851,(R Z5830 u109 109),Z1851,Z1851⟩,⟨(R u121 Z2957 121),Z7265,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4494,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1161 71),(R Z5331 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u102 Z2068 102),Z6216,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z3339,Z7653,Z3339,Z3339⟩⟩,⟨⟨Z514,Z4801,Z514,Z514⟩,⟨(R Z1364 u28 28),(R Z5473 u109 109),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2449 u79 79) u109 109) u112 112),(R Z6532 u55 55),(R (R (R Z2449 u79 79) u109 109) u112 112),(R (R (R Z2449 u79 79) u109 109) u112 112)⟩,Z3578⟩,⟨⟨Z770,Z4946,Z770,Z770⟩,⟨(R u1 Z1672 1),Z5619,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u84 Z2699 84),(R (R Z6922 u28 28) u92 92),(R u84 Z2699 84),(R u84 Z2699 84)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4284 u109 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1015 84),(R (R Z5228 u93 93) u112 112),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z1893 u38 38),Z5968,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z3032 57),(R (R Z7355 u28 28) u92 92),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4628 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1203 u20 20),Z5358,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z6292 u55 55),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3386,(R (R Z7743 u28 28) u92 92),Z3386,Z3386⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4831 u112 112),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5492 u112 112),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 Z2522 57),Z6644,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3635⟩,⟨⟨(R u1 Z814 1),(R (R Z4971 u93 93) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1736 u42 42),Z5640,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z6999 u28 28) u52 52) u92 92),(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩,Z3868⟩⟩,⟨⟨⟨Z163,Z4362,Z163,Z163⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5278 u112 112),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R (R u102 Z1975 102) u110 110),Z6052,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u108 Z3114 108),Z7458,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u71 Z367 71),Z4735,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1224,(R (R Z5399 u112 112) u117 117),Z1224,Z1224⟩,⟨(R u108 Z2224 108),(R (R Z6364 u28 28) u92 92),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3443,(R (R Z7832 u52 52) u55 55),Z3443,Z3443⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R Z4878 u109 109),(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨(R u63 Z1566 63),(R (R Z5525 u93 93) u112 112),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2598,(R (R Z6721 u28 28) u92 92),Z2598,Z2598⟩,Z3690⟩,⟨⟨Z869,(R Z4998 u117 117),Z869,Z869⟩,⟨(R u106 Z1758 106),(R Z5691 u112 112),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R (R Z7097 u28 28) u74 74) u92 92),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4074,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z907,Z5044,Z907,Z907⟩,⟨Z1818,Z5809,Z1818,Z1818⟩,⟨Z2927,(R (R Z7217 u28 28) u92 92),Z2927,Z2927⟩⟩,⟨⟨(R Z270 u38 38),(R Z4442 u112 112),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1125,(R Z5307 u117 117),Z1125,Z1125⟩,⟨Z2030,(R Z6160 u74 74),Z2030,Z2030⟩,⟨Z3320,(R (R Z7594 u28 28) u92 92),Z3320,Z3320⟩⟩,⟨⟨Z446,Z4781,Z446,Z446⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5436 u112 112),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2310,Z6472,Z2310,Z2310⟩,Z3545⟩,⟨⟨(R u7 Z710 7),(R Z4930 u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1646,(R Z5572 u93 93),Z1646,Z1646⟩,⟨Z2658,(R (R (R Z6846 u28 28) u52 52) u92 92),Z2658,Z2658⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4217,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z958,Z5210,Z958,Z958⟩,⟨Z1857,(R Z5838 u112 112),Z1857,Z1857⟩,⟨(R u121 Z2961 121),(R Z7276 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4590 u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1169 71),(R Z5335 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2081 u112 112),Z6236,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z3353,(R (R Z7690 u28 28) u92 92),Z3353,Z3353⟩⟩,⟨⟨Z535,Z4807,Z535,Z535⟩,⟨Z1381,(R Z5477 u117 117),Z1381,Z1381⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R Z6552 u28 28) u92 92),(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,Z3594⟩,⟨⟨Z776,Z4953,Z776,Z776⟩,⟨(R u65 Z1692 65),(R Z5626 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2703,Z6937,Z2703,Z2703⟩,Z3833⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4317,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R (R u84 Z1020 84) u92 92),Z5235,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u102 Z1951 102),Z5984,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u121 Z3047 121),Z7370,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4640 u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1207 u20 20),Z5384,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2202,Z6308,Z2202,Z2202⟩,⟨Z3413,(R (R Z7749 u28 28) u92 92),Z3413,Z3413⟩⟩,⟨⟨(R u108 Z590 108),Z4835,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u126 Z1539 126),(R Z5499 u117 117),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u121 Z2542 121),Z6664,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3647⟩,⟨⟨(R u1 Z825 1),(R Z4976 u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u106 (R u102 Z1743 102) 106),(R Z5672 u109 109),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z7020 u52 52),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,Z3882⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4390 u93 93) u109 109),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1077,Z5282,Z1077,Z1077⟩,⟨(R u7 Z1984 7),Z6076,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3199 126),(R (R Z7491 u28 28) u92 92),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z387,Z4742,Z387,Z387⟩,⟨Z1228,Z5409,Z1228,Z1228⟩,⟨Z2241,(R Z6400 u55 55),Z2241,Z2241⟩,Z3452⟩,⟨⟨(R u46 Z656 46),(R Z4883 u112 112),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1584,(R (R Z5551 u93 93) u109 109),Z1584,Z1584⟩,⟨(R Z2610 u122 122),(R (R Z6769 u28 28) u92 92),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3696⟩,⟨⟨Z882,Z5023,Z882,Z882⟩,⟨Z1771,Z5705,Z1771,Z1771⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z7128 u28 28) u74 74) u92 92),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4095 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z917,(R Z5194 u93 93),Z917,Z917⟩,⟨Z1831,(R (R Z5820 u109 109) u112 112),Z1831,Z1831⟩,⟨(R u57 Z2939 57),(R (R Z7248 u28 28) u92 92),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4456 u117 117),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1129,Z5315,Z1129,Z1129⟩,⟨Z2048,Z6180,Z2048,Z2048⟩,⟨Z3324,(R Z7617 u55 55),Z3324,Z3324⟩⟩,⟨⟨(R Z462 u42 42),Z4790,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R (R (R Z1337 u74 74) u92 92) u122 122),Z5440,(R (R (R Z1337 u74 74) u92 92) u122 122),(R (R (R Z1337 u74 74) u92 92) u122 122)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z6492 u55 55),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3563⟩,⟨⟨(R u7 Z719 7),Z4934,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1655 u92 92),(R Z5584 u93 93),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2664,(R Z6892 u74 74),Z2664,Z2664⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4228 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z999 84),Z5216,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u108 Z1861 108),(R Z5845 u112 112),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z3018,Z7300,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z322 71),Z4602,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1175 71),Z5343,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2099 57),(R (R Z6256 u28 28) u92 92),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3372,Z7712,Z3372,Z3372⟩⟩,⟨⟨(R Z544 u79 79),(R Z4813 u93 93),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1387,(R Z5483 u109 109),Z1387,Z1387⟩,⟨(R u46 Z2469 46),Z6576,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3614⟩,⟨⟨Z783,(R Z4959 u112 112),Z783,Z783⟩,⟨(R u65 Z1700 65),(R Z5630 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u84 Z2708 84),Z6965,(R u84 Z2708 84),(R u84 Z2708 84)⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4334,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1027,(R Z5243 u117 117),Z1027,Z1027⟩,⟨(R u102 Z1960 102),Z6004,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u121 Z3060 121),(R (R Z7444 u28 28) u92 92),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4666 u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1213 84),(R (R Z5390 u109 109) u112 112),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2214 u44 44),Z6328,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3424,(R (R Z7754 u28 28) u92 92),Z3424,Z3424⟩⟩,⟨⟨Z609,Z4846,Z609,Z609⟩,⟨(R u126 Z1545 126),(R Z5512 u93 93),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2560,(R Z6684 u52 52),Z2560,Z2560⟩,Z3658⟩,⟨⟨(R u65 Z847 65),(R Z4984 u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1750 102),(R Z5681 u109 109),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z7061 u74 74),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,Z3886⟩⟩,⟨⟨⟨Z189,(R (R Z4394 u93 93) u112 112),Z189,Z189⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5287 u109 109),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),(R Z6100 u55 55),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R (R Z7522 u28 28) u92 92),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4746,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1242 57),(R Z5419 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2276 108),Z6416,(R u108 Z2276 108),(R u108 Z2276 108)⟩,Z3495⟩,⟨⟨(R u46 Z667 46),(R Z4887 u112 112),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R (R Z1604 u79 79) u127 127),(R (R Z5555 u93 93) u117 117),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R (R Z2634 u52 52) u55 55),Z6795,(R (R Z2634 u52 52) u55 55),(R (R Z2634 u52 52) u55 55)⟩,Z3739⟩,⟨⟨(R u84 Z891 84),(R (R Z5029 u109 109) u112 112),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1787,(R (R Z5792 u109 109) u117 117),Z1787,Z1787⟩,⟨Z2912,(R (R (R Z7134 u28 28) u74 74) u92 92),Z2912,Z2912⟩,(R Z4021 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4028,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z899,(R Z5034 u109 109),Z899,Z899⟩,⟨Z1805,(R (R Z5798 u112 112) u117 117),Z1805,Z1805⟩,⟨Z2920,(R (R Z7171 u55 55) u74 74),Z2920,Z2920⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4407 u93 93) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1108,(R Z5293 u112 112),Z1108,Z1108⟩,⟨(R u71 Z2016 71),(R Z6124 u74 74),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3301 126),(R (R Z7578 u28 28) u92 92),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4770 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1271 121),(R Z5426 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z6444 u52 52),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,Z3505⟩,⟨⟨Z692,Z4895,Z692,Z692⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5563 u93 93) u109 109),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2643,(R (R Z6829 u28 28) u92 92),Z2643,Z2643⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4108 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z942 u20 20),(R Z5201 u112 112),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u108 Z1846 108),(R Z5826 u109 109),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u121 Z2954 121),(R (R (R Z7255 u28 28) u52 52) u92 92),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z294,(R Z4486 u112 112),Z294,Z294⟩,⟨(R u7 Z1143 7),Z5324,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2055,Z6200,Z2055,Z2055⟩,⟨Z3333,(R (R Z7646 u28 28) u92 92),Z3333,Z3333⟩⟩,⟨⟨Z500,Z4797,Z500,Z500⟩,⟨Z1352,(R Z5450 u117 117),Z1352,Z1352⟩,⟨(R u63 Z2407 63),Z6516,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3572⟩,⟨⟨Z758,Z4943,Z758,Z758⟩,⟨(R u1 Z1663 1),Z5595,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u84 Z2696 84),(R (R Z6907 u28 28) u92 92),(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4265,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1008 84),(R Z5223 u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1871,Z5956,Z1871,Z1871⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7333 u28 28) u92 92),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4623 u109 109) u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1197,Z5349,Z1197,Z1197⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6276,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3382,(R (R (R Z7739 u28 28) u52 52) u92 92),Z3382,Z3382⟩⟩,⟨⟨Z551,(R (R Z4822 u93 93) u117 117),Z551,Z551⟩,⟨(R Z1392 u92 92),(R Z5489 u112 112),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u57 Z2515 57),(R Z6600 u55 55),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3620⟩,⟨⟨(R (R Z808 u79 79) u112 112),(R Z4966 u93 93),(R (R Z808 u79 79) u112 112),(R (R Z808 u79 79) u112 112)⟩,⟨Z1715,(R Z5636 u112 112),Z1715,Z1715⟩,⟨Z2713,(R (R Z6995 u28 28) u92 92),Z2713,Z2713⟩,Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4347,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1046,(R Z5254 u117 117),Z1046,Z1046⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z6028 u55 55),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z7450 u28 28) u92 92),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4716 u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1221 84),(R Z5395 u109 109),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u108 Z2221 108),Z6352,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3433,(R (R (R Z7767 u28 28) u55 55) u92 92),Z3433,Z3433⟩⟩,⟨⟨Z625,Z4873,Z625,Z625⟩,⟨Z1556,(R (R Z5517 u93 93) u117 117),Z1556,Z1556⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6717,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3668⟩,⟨⟨(R u65 Z856 65),(R Z4994 u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5688 u112 112),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R Z2874 u117 117),(R Z7083 u74 74),(R Z2874 u117 117),(R Z2874 u117 117)⟩,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4042,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z904 84),(R Z5039 u112 112),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1815,Z5804,Z1815,Z1815⟩,⟨Z2924,Z7203,Z2924,Z2924⟩⟩,⟨⟨Z247,Z4434,Z247,Z247⟩,⟨Z1119,(R Z5299 u117 117),Z1119,Z1119⟩,⟨(R u71 Z2022 71),(R Z6144 u74 74),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3317,(R (R Z7590 u28 28) u92 92),Z3317,Z3317⟩⟩,⟨⟨(R Z436 u74 74),Z4778,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1288,Z5431,Z1288,Z1288⟩,⟨(R u46 Z2299 46),Z6460,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3521⟩,⟨⟨(R (R Z703 u74 74) u110 110),Z4925,(R (R Z703 u74 74) u110 110),(R (R Z703 u74 74) u110 110)⟩,⟨Z1640,(R (R (R Z5568 u93 93) u112 112) u117 117),Z1640,Z1640⟩,⟨Z2647,(R (R Z6842 u28 28) u92 92),Z2647,Z2647⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4200 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z948 84),Z5206,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u108 Z1852 108),(R (R Z5832 u109 109) u117 117),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u121 Z2958 121),Z7272,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z311 7),Z4496,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u71 Z1163 71),(R (R Z5332 u93 93) u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u102 Z2069 102),Z6224,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨Z3341,(R Z7659 u55 55),Z3341,Z3341⟩⟩,⟨⟨Z515,Z4804,Z515,Z515⟩,⟨(R Z1365 u28 28),(R Z5474 u112 112),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R (R Z2450 u79 79) u109 109) u112 112) u127 127),(R (R Z6536 u28 28) u92 92),(R (R (R (R Z2450 u79 79) u109 109) u112 112) u127 127),(R (R (R (R Z2450 u79 79) u109 109) u112 112) u127 127)⟩,Z3579⟩,⟨⟨Z771,Z4947,Z771,Z771⟩,⟨(R u1 Z1675 1),Z5620,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2700,Z6923,Z2700,Z2700⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4288 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z5231 u93 93) u117 117),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R Z1895 u38 38),Z5972,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u57 Z3033 57),(R (R Z7357 u28 28) u92 92),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4631 u109 109),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1204 u20 20),Z5360,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122),Z6296,(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122)⟩,⟨Z3388,(R (R (R Z7746 u28 28) u52 52) u92 92),Z3388,Z3388⟩⟩,⟨⟨Z577,Z4832,Z577,Z577⟩,⟨(R (R Z1470 u30 30) u61 61),Z5494,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2524 57),(R Z6648 u52 52),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3642⟩,⟨⟨(R u1 Z817 1),(R (R Z4972 u93 93) u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u102 Z1739 102),(R Z5643 u117 117),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),Z7002,(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩,Z3875⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4373 u93 93),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5279,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R (R u102 Z1976 102) u110 110),Z6056,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R (R Z3119 u92 92) u122 122),(R Z7459 u52 52),(R (R Z3119 u92 92) u122 122),(R (R Z3119 u92 92) u122 122)⟩⟩,⟨⟨(R u71 Z368 71),Z4736,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1225 84),(R Z5400 u112 112),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 Z2225 108),Z6368,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3445,(R Z7847 u55 55),Z3445,Z3445⟩⟩,⟨⟨Z652,(R (R Z4879 u109 109) u117 117),Z652,Z652⟩,⟨(R u63 Z1568 63),(R Z5527 u93 93),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2602,(R (R (R Z6738 u28 28) u74 74) u92 92),Z2602,Z2602⟩,Z3691⟩,⟨⟨Z871,Z4999,Z871,Z871⟩,⟨Z1765,Z5695,Z1765,Z1765⟩,⟨Z2878,(R Z7107 u74 74),Z2878,Z2878⟩,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4086,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z908,(R Z5047 u117 117),Z908,Z908⟩,⟨Z1819,(R (R Z5817 u109 109) u112 112),Z1819,Z1819⟩,⟨Z2928,Z7227,Z2928,Z2928⟩⟩,⟨⟨(R Z272 u38 38),Z4447,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1126,Z5310,Z1126,Z1126⟩,⟨Z2035,(R (R Z6168 u55 55) u74 74),Z2035,Z2035⟩,⟨Z3321,(R (R (R Z7595 u28 28) u52 52) u92 92),Z3321,Z3321⟩⟩,⟨⟨Z452,(R Z4785 u93 93),Z452,Z452⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5437,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2321 u61 61),Z6476,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3546⟩,⟨⟨(R u7 Z713 7),Z4931,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1652,(R (R Z5573 u93 93) u117 117),Z1652,Z1652⟩,⟨Z2661,(R (R (R Z6847 u28 28) u55 55) u92 92),Z2661,Z2661⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4221 u109 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z961,Z5213,Z961,Z961⟩,⟨(R u108 Z1858 108),(R (R Z5839 u112 112) u117 117),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u121 Z2962 121),Z7280,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4595 u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),(R Z5337 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,Z6244,Z2083,Z2083⟩,⟨Z3355,(R (R Z7692 u28 28) u92 92),Z3355,Z3355⟩⟩,⟨⟨(R Z540 u79 79),Z4808,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1384,Z5479,Z1384,Z1384⟩,⟨(R u46 Z2456 46),(R (R Z6560 u28 28) u92 92),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3595⟩,⟨⟨Z777,Z4954,Z777,Z777⟩,⟨(R u65 Z1694 65),(R Z5627 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2704,Z6939,Z2704,Z2704⟩,Z3835⟩⟩,⟨⟨⟨Z88,Z4319,Z88,Z88⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z5239 u109 109),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u102 Z1954 102),Z5988,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u121 Z3048 121),Z7377,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4644 u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1208 u20 20),Z5385,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2207,(R (R Z6312 u28 28) u92 92),Z2207,Z2207⟩,⟨Z3415,(R (R Z7751 u28 28) u92 92),Z3415,Z3415⟩⟩,⟨⟨(R (R Z593 u74 74) u92 92),(R Z4841 u109 109),(R (R Z593 u74 74) u92 92),(R (R Z593 u74 74) u92 92)⟩,⟨(R u126 Z1541 126),Z5501,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2547 121),(R Z6668 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3649⟩,⟨⟨(R u65 Z840 65),Z4979,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1744 102),(R Z5673 u112 112),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u126 Z2813 126),(R (R (R Z7043 u28 28) u74 74) u92 92),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3883⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4391 u93 93) u109 109),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1079,Z5283,Z1079,Z1079⟩,⟨(R u7 Z1986 7),Z6084,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3201 126),(R (R Z7502 u28 28) u92 92),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4743 u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1232,(R Z5413 u117 117),Z1232,Z1232⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6404,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,Z3469⟩,⟨⟨Z657,(R Z4884 u112 112),Z657,Z657⟩,⟨(R (R Z1600 u79 79) u93 93),(R (R Z5552 u93 93) u112 112),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R Z2611 u122 122),(R (R Z6783 u28 28) u92 92),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3716⟩,⟨⟨Z883,Z5024,Z883,Z883⟩,⟨Z1773,(R (R Z5789 u109 109) u112 112),Z1773,Z1773⟩,⟨Z2905,(R (R (R Z7129 u28 28) u74 74) u92 92),Z2905,Z2905⟩,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4096 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z928,Z5195,Z928,Z928⟩,⟨(R Z1840 u44 44),(R (R Z5821 u109 109) u112 112),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u57 Z2941 57),(R (R Z7249 u28 28) u92 92),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z290,Z4458,Z290,Z290⟩,⟨(R u7 Z1132 7),Z5318,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2050,Z6184,Z2050,Z2050⟩,⟨Z3325,(R (R Z7633 u28 28) u92 92),Z3325,Z3325⟩⟩,⟨⟨(R Z464 u42 42),(R Z4792 u112 112),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R (R (R Z1338 u74 74) u92 92) u122 122),Z5441,(R (R (R Z1338 u74 74) u92 92) u122 122),(R (R (R Z1338 u74 74) u92 92) u122 122)⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),(R (R Z6496 u28 28) u92 92),(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,Z3564⟩,⟨⟨(R u7 Z720 7),Z4937,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1656,(R Z5590 u109 109),Z1656,Z1656⟩,⟨Z2665,(R Z6894 u74 74),Z2665,Z2665⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4239 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1000 84),Z5217,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u108 Z1862 108),(R (R Z5847 u112 112) u117 117),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7305 u52 52),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z325 71),Z4604,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1177,(R Z5344 u109 109),Z1177,Z1177⟩,⟨(R u57 Z2100 57),Z6260,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3373,(R (R Z7733 u28 28) u92 92),Z3373,Z3373⟩⟩,⟨⟨(R Z545 u79 79),(R Z4814 u93 93),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1388 u92 92),(R (R Z5484 u109 109) u117 117),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6580,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3615⟩,⟨⟨Z796,Z4960,Z796,Z796⟩,⟨(R u65 Z1701 65),(R Z5632 u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2709,(R (R Z6972 u28 28) u92 92),Z2709,Z2709⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4341 u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1032,Z5245,Z1032,Z1032⟩,⟨(R u102 Z1962 102),Z6008,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R Z3069 u127 127),(R (R Z7445 u28 28) u92 92),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4667 u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1215 84),(R Z5391 u109 109),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u108 Z2216 108),Z6332,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3425,(R (R (R Z7757 u28 28) u52 52) u92 92),Z3425,Z3425⟩⟩,⟨⟨Z618,(R Z4868 u109 109),Z618,Z618⟩,⟨(R u126 Z1546 126),(R (R Z5513 u93 93) u109 109),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2570,(R Z6688 u55 55),Z2570,Z2570⟩,Z3661⟩,⟨⟨(R u65 Z849 65),Z4985,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1751 102),(R (R Z5683 u109 109) u117 117),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2857,(R (R (R Z7072 u28 28) u74 74) u92 92),Z2857,Z2857⟩,Z3895⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4395 u93 93) u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5288 u109 109) u117 117),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2007 71),(R Z6104 u74 74),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R Z7524 u28 28) u92 92),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4747 u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1245 57),(R Z5422 u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 Z2277 108),Z6424,(R u108 Z2277 108),(R u108 Z2277 108)⟩,Z3498⟩,⟨⟨(R Z673 u30 30),Z4889,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z5559 u93 93) u109 109) u112 112),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2635 u52 52) u55 55),(R (R Z6796 u28 28) u92 92),(R (R Z2635 u52 52) u55 55),(R (R Z2635 u52 52) u55 55)⟩,Z3742⟩,⟨⟨(R u84 Z892 84),(R Z5030 u109 109),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1788,(R Z5793 u109 109),Z1788,Z1788⟩,⟨Z2913,(R (R (R (R Z7135 u28 28) u52 52) u74 74) u92 92),Z2913,Z2913⟩,(R Z4022 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4030,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z901 84),(R Z5036 u112 112),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1808,(R Z5799 u112 112),Z1808,Z1808⟩,⟨Z2921,(R (R Z7178 u28 28) u92 92),Z2921,Z2921⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4408 u93 93) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1110,(R (R Z5294 u112 112) u117 117),Z1110,Z1110⟩,⟨(R u71 Z2018 71),(R Z6128 u74 74),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3303 126),Z7581,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4772,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1276 121),(R (R Z5427 u93 93) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2288 108),(R Z6448 u55 55),(R u108 Z2288 108),(R u108 Z2288 108)⟩,Z3506⟩,⟨⟨(R (R Z700 u74 74) u110 110),Z4922,(R (R Z700 u74 74) u110 110),(R (R Z700 u74 74) u110 110)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5564 u93 93) u109 109),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2644,(R (R Z6839 u28 28) u92 92),Z2644,Z2644⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4110,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z943,Z5202,Z943,Z943⟩,⟨Z1847,(R (R Z5828 u109 109) u117 117),Z1847,Z1847⟩,⟨(R u121 Z2955 121),(R (R (R Z7256 u28 28) u55 55) u92 92),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4488 u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1146 7),(R Z5327 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u102 Z2059 102),Z6208,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z3335,(R (R Z7647 u28 28) u92 92),Z3335,Z3335⟩⟩,⟨⟨Z503,(R Z4799 u93 93),Z503,Z503⟩,⟨Z1358,Z5451,Z1358,Z1358⟩,⟨(R u63 Z2413 63),Z6524,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3574⟩,⟨⟨Z765,(R Z4944 u109 109),Z765,Z765⟩,⟨(R u1 Z1666 1),(R Z5617 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2697,Z6910,Z2697,Z2697⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4266,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1009 84),(R Z5226 u93 93),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1885,(R Z5960 u74 74),Z1885,Z1885⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7336,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z4624 u109 109) u112 112),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1198,Z5350,Z1198,Z1198⟩,⟨(R u121 Z2123 121),Z6284,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3384,(R (R (R Z7740 u28 28) u55 55) u92 92),Z3384,Z3384⟩⟩,⟨⟨Z557,Z4829,Z557,Z557⟩,⟨Z1393,(R (R Z5490 u112 112) u117 117),Z1393,Z1393⟩,⟨(R u57 Z2518 57),Z6632,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3632⟩,⟨⟨(R (R Z809 u79 79) u112 112),(R Z4967 u93 93),(R (R Z809 u79 79) u112 112),(R (R Z809 u79 79) u112 112)⟩,⟨Z1728,Z5638,Z1728,Z1728⟩,⟨Z2738,(R (R Z6996 u28 28) u92 92),Z2738,Z2738⟩,Z3864⟩⟩,⟨⟨⟨Z141,Z4350,Z141,Z141⟩,⟨Z1049,Z5255,Z1049,Z1049⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z6032 u74 74),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R Z7451 u28 28) u52 52) u92 92),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),Z4722,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1222,(R Z5397 u112 112),Z1222,Z1222⟩,⟨(R u108 Z2222 108),Z6356,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3437,(R (R (R (R Z7768 u28 28) u52 52) u55 55) u92 92),Z3437,Z3437⟩⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),(R (R Z4876 u109 109) u112 112),(R (R (R Z649 u79 79) u93 93) u109 109),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨(R u63 Z1557 63),(R Z5519 u93 93),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2589,Z6719,Z2589,Z2589⟩,Z3670⟩,⟨⟨Z859,(R Z4995 u112 112),Z859,Z859⟩,⟨(R u106 (R u102 Z1756 102) 106),(R (R Z5689 u112 112) u117 117),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z7084 u74 74),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4060,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z905 84),(R Z5040 u112 112),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1816,(R Z5807 u117 117),Z1816,Z1816⟩,⟨Z2925,Z7204,Z2925,Z2925⟩⟩,⟨⟨Z268,(R Z4438 u109 109),Z268,Z268⟩,⟨Z1123,Z5300,Z1123,Z1123⟩,⟨(R u71 Z2023 71),(R Z6148 u74 74),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3318,(R (R Z7591 u28 28) u92 92),Z3318,Z3318⟩⟩,⟨⟨Z441,Z4779,Z441,Z441⟩,⟨Z1296,Z5434,Z1296,Z1296⟩,⟨(R u46 Z2302 46),Z6464,(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3528⟩,⟨⟨(R (R Z704 u74 74) u110 110),Z4928,(R (R Z704 u74 74) u110 110),(R (R Z704 u74 74) u110 110)⟩,⟨Z1641,(R (R Z5569 u93 93) u112 112),Z1641,Z1641⟩,⟨Z2652,(R (R Z6843 u28 28) u92 92),Z2652,Z2652⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4205,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z950 84),(R Z5208 u93 93),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u108 Z1853 108),(R (R Z5833 u109 109) u117 117),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u121 Z2959 121),Z7273,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4502,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1165 71),(R (R Z5333 u93 93) u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u102 Z2072 102),(R Z6228 u52 52),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z3351,(R Z7671 u52 52),Z3351,Z3351⟩⟩,⟨⟨Z519,(R Z4805 u109 109),Z519,Z519⟩,⟨Z1378,Z5475,Z1378,Z1378⟩,⟨(R (R (R (R Z2451 u79 79) u109 109) u112 112) u127 127),(R (R Z6544 u28 28) u92 92),(R (R (R (R Z2451 u79 79) u109 109) u112 112) u127 127),(R (R (R (R Z2451 u79 79) u109 109) u112 112) u127 127)⟩,Z3589⟩,⟨⟨Z774,Z4949,Z774,Z774⟩,⟨(R u1 Z1677 1),(R Z5621 u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u84 Z2701 84),Z6925,(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4292,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z5232 u93 93),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z1897,Z5976,Z1897,Z1897⟩,⟨(R u57 Z3034 57),(R (R Z7359 u28 28) u92 92),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4635 u109 109) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1205 u20 20),(R Z5382 u109 109),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2189,Z6300,Z2189,Z2189⟩,⟨Z3390,(R (R (R Z7747 u28 28) u55 55) u92 92),Z3390,Z3390⟩⟩,⟨⟨(R u108 Z579 108),Z4833,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5495 u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z2535 121),(R Z6652 u55 55),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3644⟩,⟨⟨(R u1 Z821 1),(R Z4973 u93 93),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u106 Z1740 106),(R Z5647 u117 117),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7006,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3880⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4374 u93 93),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5280,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1977,Z6060,Z1977,Z1977⟩,⟨(R u126 Z3195 126),Z7471,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4737 u93 93),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1226 84),(R Z5401 u112 112),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2230,Z6380,Z2230,Z2230⟩,⟨Z3446,(R (R Z7852 u52 52) u55 55),Z3446,Z3446⟩⟩,⟨⟨Z653,(R Z4880 u109 109),Z653,Z653⟩,⟨(R u63 Z1569 63),(R (R Z5528 u93 93) u117 117),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R Z2607 u122 122),(R (R Z6754 u28 28) u92 92),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3692⟩,⟨⟨Z873,(R Z5021 u109 109),Z873,Z873⟩,⟨Z1767,(R Z5698 u117 117),Z1767,Z1767⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R (R (R Z7108 u28 28) u74 74) u92 92),(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64)⟩,(R Z3994 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4092 u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z910,(R Z5051 u117 117),Z910,Z910⟩,⟨Z1822,(R (R Z5818 u109 109) u112 112),Z1822,Z1822⟩,⟨Z2929,(R (R Z7238 u28 28) u92 92),Z2929,Z2929⟩⟩,⟨⟨(R u102 Z286 102),Z4449,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1127,(R Z5313 u93 93),Z1127,Z1127⟩,⟨Z2036,Z6172,Z2036,Z2036⟩,⟨Z3322,(R (R (R Z7596 u28 28) u55 55) u92 92),Z3322,Z3322⟩⟩,⟨⟨Z457,Z4786,Z457,Z457⟩,⟨Z1319,Z5438,Z1319,Z1319⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6484,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3547⟩,⟨⟨(R u7 Z714 7),Z4932,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1653 u92 92),(R Z5574 u93 93),(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨Z2662,Z6866,Z2662,Z2662⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4224 u109 109),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z969,(R Z5214 u109 109),Z969,Z969⟩,⟨(R u108 Z1859 108),(R Z5840 u112 112),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z2963 121),(R (R Z7297 u28 28) u92 92),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4598,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1172 71),(R Z5338 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2095 57),Z6248,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3357,(R (R (R Z7695 u28 28) u52 52) u92 92),Z3357,Z3357⟩⟩,⟨⟨(R Z541 u79 79),(R Z4809 u117 117),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1385,(R (R Z5481 u109 109) u112 112),Z1385,Z1385⟩,⟨(R u46 Z2458 46),(R (R (R Z6564 u28 28) u52 52) u92 92),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3596⟩,⟨⟨Z779,Z4957,Z779,Z779⟩,⟨(R u65 Z1695 65),(R (R Z5628 u109 109) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u84 Z2705 84),(R (R Z6949 u28 28) u92 92),(R u84 Z2705 84),(R u84 Z2705 84)⟩,Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4320,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z5240 u112 112),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R u102 Z1956 102),(R (R Z5992 u28 28) u92 92),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u121 Z3058 121),(R (R Z7401 u28 28) u92 92),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4649 u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1209 84),Z5387,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2210 u44 44),Z6316,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3417,(R (R (R Z7752 u28 28) u52 52) u92 92),Z3417,Z3417⟩⟩,⟨⟨Z599,(R Z4842 u112 112),Z599,Z599⟩,⟨(R u126 Z1542 126),(R Z5503 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2548 121),(R Z6672 u55 55),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3651⟩,⟨⟨(R u65 Z843 65),Z4982,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u106 Z1746 106),Z5675,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R (R (R Z7058 u28 28) u74 74) u92 92),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,Z3884⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4392 u93 93) u109 109),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1082,(R (R Z5285 u109 109) u112 112),Z1082,Z1082⟩,⟨(R u7 Z1990 7),Z6092,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3203 126),(R (R Z7512 u28 28) u92 92),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4744 u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1235,Z5415,Z1235,Z1235⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6408,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,Z3471⟩,⟨⟨Z663,(R (R Z4885 u112 112) u117 117),Z663,Z663⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5553 u93 93),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R Z2612 u122 122),Z6788,(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3719⟩,⟨⟨Z884,(R Z5025 u117 117),Z884,Z884⟩,⟨Z1779,(R Z5790 u109 109),Z1779,Z1779⟩,⟨Z2910,(R (R (R Z7130 u28 28) u74 74) u92 92),Z2910,Z2910⟩,(R Z4018 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4098,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z935,Z5196,Z935,Z935⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5823 u109 109),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u57 Z2946 57),(R (R Z7250 u28 28) u92 92),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u102 Z291 102),Z4462,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u7 Z1135 7),(R Z5319 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2052 u38 38),Z6188,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3326,Z7634,Z3326,Z3326⟩⟩,⟨⟨(R Z465 u42 42),Z4793,(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R (R Z1339 u74 74) u122 122),(R Z5446 u109 109),(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨Z2401,Z6500,Z2401,Z2401⟩,Z3566⟩,⟨⟨(R u7 Z722 7),(R Z4938 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1657 u92 92),(R Z5591 u112 112),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨Z2693,Z6903,Z2693,Z2693⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4244,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1002 84),(R Z5218 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1863,(R (R Z5848 u112 112) u117 117),Z1863,Z1863⟩,⟨(R u57 Z3020 57),Z7313,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4610,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1182,(R Z5345 u112 112),Z1182,Z1182⟩,⟨(R u57 Z2102 57),Z6264,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3375,(R (R Z7734 u28 28) u92 92),Z3375,Z3375⟩⟩,⟨⟨Z546,(R (R Z4818 u93 93) u109 109),Z546,Z546⟩,⟨(R Z1389 u92 92),(R Z5485 u109 109),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2507,Z6584,Z2507,Z2507⟩,Z3616⟩,⟨⟨Z798,Z4961,Z798,Z798⟩,⟨(R u65 Z1703 65),(R Z5633 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u84 Z2710 84),(R (R Z6982 u28 28) u92 92),(R u84 Z2710 84),(R u84 Z2710 84)⟩,Z3860⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4342 u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1038,(R Z5250 u109 109),Z1038,Z1038⟩,⟨(R u102 Z1963 102),Z6012,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z3071,(R (R Z7446 u28 28) u92 92),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z361 71),Z4682,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1217,(R Z5392 u109 109),Z1217,Z1217⟩,⟨(R u108 Z2217 108),Z6340,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3427,(R (R Z7760 u28 28) u92 92),Z3427,Z3427⟩⟩,⟨⟨Z620,(R Z4869 u112 112),Z620,Z620⟩,⟨Z1553,(R (R Z5514 u93 93) u112 112),Z1553,Z1553⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6704 u52 52),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3663⟩,⟨⟨(R u65 Z851 65),Z4986,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u106 Z1752 106),(R Z5684 u109 109),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2858,(R Z7073 u74 74),Z2858,Z2858⟩,Z3915⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4396 u93 93) u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5289 u109 109),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2010 71),(R Z6112 u74 74),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R Z7526 u28 28) u92 92),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z404 1),Z4748,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u57 Z1248 57),(R (R Z5423 u93 93) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2278 108),Z6428,(R u108 Z2278 108),(R u108 Z2278 108)⟩,Z3500⟩,⟨⟨Z680,(R Z4890 u117 117),Z680,Z680⟩,⟨Z1606,(R (R Z5560 u93 93) u109 109),Z1606,Z1606⟩,⟨(R Z2639 u55 55),(R (R Z6808 u28 28) u92 92),(R Z2639 u55 55),(R Z2639 u55 55)⟩,Z3752⟩,⟨⟨(R u84 Z894 84),(R Z5031 u109 109),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1791,(R Z5794 u109 109),Z1791,Z1791⟩,⟨Z2914,(R (R (R (R Z7136 u28 28) u55 55) u74 74) u92 92),Z2914,Z2914⟩,(R Z4023 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31205 ok31205)
